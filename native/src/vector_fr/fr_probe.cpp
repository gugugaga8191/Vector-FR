#include "vector_fr/fr_probe.h"

#include <android/log.h>
#include <elf.h>
#include <fcntl.h>
#include <link.h>
#include <unistd.h>

#include <atomic>
#include <chrono>
#include <cinttypes>
#include <cstdint>
#include <cstring>
#include <thread>

// 0 = Sub-test 1A (ZERO hook-uri, doar scanare + adrese + simboluri versiune/hash)
// 1 = Sub-test 1B (activeaza primele hook-uri read-only prin HookInline)
#ifndef VECTOR_FR_ENABLE_HOOKS
#define VECTOR_FR_ENABLE_HOOKS 0
#endif

#if VECTOR_FR_ENABLE_HOOKS
#include "core/native_api.h"
#endif

#ifndef DT_GNU_HASH
#define DT_GNU_HASH 0x6ffffef5
#endif

#define VFR_TAG "VectorFR"
#define VFR_LOGI(...) __android_log_print(ANDROID_LOG_INFO, VFR_TAG, __VA_ARGS__)
#define VFR_LOGW(...) __android_log_print(ANDROID_LOG_WARN, VFR_TAG, __VA_ARGS__)

namespace vector::native::vector_fr {

#if defined(__aarch64__)

namespace {

constexpr const char *kTargetPkg = "com.mi.android.globallauncher";

bool IsTargetProcess() {
    const int fd = open("/proc/self/cmdline", O_RDONLY | O_CLOEXEC);
    if (fd < 0) return false;

    char buf[128]{};
    const ssize_t n = read(fd, buf, sizeof(buf) - 1);
    close(fd);
    if (n <= 0) return false;

    buf[n] = '\0';
    return std::strcmp(buf, kTargetPkg) == 0;
}

uint32_t GnuHash(const char *s) {
    uint32_t h = 5381;
    for (unsigned char c = static_cast<unsigned char>(*s); c != 0;
         c = static_cast<unsigned char>(*++s)) {
        h = (h << 5) + h + c;
    }
    return h;
}

uint32_t ElfHash(const char *s) {
    uint32_t h = 0;
    for (unsigned char c = static_cast<unsigned char>(*s); c != 0;
         c = static_cast<unsigned char>(*++s)) {
        h = (h << 4) + c;
        const uint32_t g = h & 0xf0000000u;
        if (g != 0) h ^= g >> 24;
        h &= ~g;
    }
    return h;
}

uintptr_t FixDynPtr(uintptr_t load_bias, Elf64_Addr val) {
    if (val == 0) return 0;
    return (val < load_bias) ? (load_bias + val) : val;
}

void *ResolveSymInPhdr(const dl_phdr_info *info, const char *target_name) {
    const uintptr_t load_bias = static_cast<uintptr_t>(info->dlpi_addr);
    const Elf64_Dyn *dyn = nullptr;

    for (Elf64_Half i = 0; i < info->dlpi_phnum; ++i) {
        if (info->dlpi_phdr[i].p_type == PT_DYNAMIC) {
            dyn = reinterpret_cast<const Elf64_Dyn *>(load_bias + info->dlpi_phdr[i].p_vaddr);
            break;
        }
    }
    if (!dyn) return nullptr;

    const Elf64_Sym *symtab = nullptr;
    const char *strtab = nullptr;
    const uint32_t *gnu_tab = nullptr;
    const uint32_t *sysv_tab = nullptr;

    for (; dyn->d_tag != DT_NULL; ++dyn) {
        switch (dyn->d_tag) {
            case DT_SYMTAB:
                symtab = reinterpret_cast<const Elf64_Sym *>(FixDynPtr(load_bias, dyn->d_un.d_ptr));
                break;
            case DT_STRTAB:
                strtab = reinterpret_cast<const char *>(FixDynPtr(load_bias, dyn->d_un.d_ptr));
                break;
            case DT_GNU_HASH:
                gnu_tab = reinterpret_cast<const uint32_t *>(FixDynPtr(load_bias, dyn->d_un.d_ptr));
                break;
            case DT_HASH:
                sysv_tab = reinterpret_cast<const uint32_t *>(FixDynPtr(load_bias, dyn->d_un.d_ptr));
                break;
            default:
                break;
        }
    }
    if (!symtab || !strtab) return nullptr;

    if (gnu_tab) {
        const uint32_t nbuckets = gnu_tab[0];
        const uint32_t symoffset = gnu_tab[1];
        const uint32_t bloom_size = gnu_tab[2];
        const uint32_t bloom_shift = gnu_tab[3];
        if (nbuckets > 0 && bloom_size > 0) {
            const auto *bloom = reinterpret_cast<const uint64_t *>(gnu_tab + 4);
            const auto *buckets = reinterpret_cast<const uint32_t *>(bloom + bloom_size);
            const uint32_t *chain = buckets + nbuckets;

            const uint32_t h = GnuHash(target_name);
            const uint64_t word = bloom[(h / 64) % bloom_size];
            const uint64_t mask = (1ULL << (h % 64)) | (1ULL << ((h >> bloom_shift) % 64));
            if ((word & mask) == mask) {
                uint32_t idx = buckets[h % nbuckets];
                if (idx >= symoffset) {
                    for (;;) {
                        const uint32_t ch = chain[idx - symoffset];
                        if ((ch | 1u) == (h | 1u)) {
                            const Elf64_Sym &sym = symtab[idx];
                            if (sym.st_shndx != SHN_UNDEF && sym.st_value != 0 &&
                                std::strcmp(strtab + sym.st_name, target_name) == 0) {
                                return reinterpret_cast<void *>(load_bias + sym.st_value);
                            }
                        }
                        if ((ch & 1u) != 0) break;
                        ++idx;
                    }
                }
            }
        }
    }

    if (sysv_tab) {
        const uint32_t nbucket = sysv_tab[0];
        if (nbucket > 0) {
            const uint32_t *bucket = sysv_tab + 2;
            const uint32_t *chain = bucket + nbucket;
            const uint32_t h = ElfHash(target_name);
            for (uint32_t idx = bucket[h % nbucket]; idx != 0; idx = chain[idx]) {
                const Elf64_Sym &sym = symtab[idx];
                if (sym.st_shndx != SHN_UNDEF && sym.st_value != 0 &&
                    std::strcmp(strtab + sym.st_name, target_name) == 0) {
                    return reinterpret_cast<void *>(load_bias + sym.st_value);
                }
            }
        }
    }

    return nullptr;
}

void *DecodeArm64Branch(void *addr) {
    if (!addr) return nullptr;
    uint32_t insn = 0;
    std::memcpy(&insn, addr, sizeof(insn));
    if ((insn & 0xFC000000u) == 0x14000000u) {
        int32_t imm26 = static_cast<int32_t>(insn & 0x03FFFFFFu);
        if ((imm26 & 0x02000000) != 0) {
            imm26 -= 0x04000000;
        }
        const intptr_t offset = static_cast<intptr_t>(imm26) * 4;
        return reinterpret_cast<uint8_t *>(addr) + offset;
    }
    return addr;
}

struct ProbeResult {
    uintptr_t app_base = 0;
    void *on_log_message = nullptr;
    void *app_frb_sync = nullptr;
    void *app_frb_primary = nullptr;
    void *app_frb_primary_real = nullptr;
    void *app_frb_hash = nullptr;
    void *app_theme_api_ver = nullptr;

    uintptr_t res_base = 0;
    void *res_dart_version = nullptr;
    void *res_frb_sync = nullptr;
    void *res_frb_hash = nullptr;
};

int PhdrCallback(dl_phdr_info *info, size_t /*size*/, void *data) {
    if (!info || !info->dlpi_name || info->dlpi_name[0] == '\0') return 0;

    const bool maybe_target =
        std::strstr(info->dlpi_name, "libapp_launcher.so") != nullptr ||
        std::strstr(info->dlpi_name, "libresources_frb.so") != nullptr ||
        std::strstr(info->dlpi_name, "MiLauncherGlobal.apk") != nullptr;
    if (!maybe_target) return 0;

    auto *out = static_cast<ProbeResult *>(data);

    if (!out->on_log_message) {
        if (void *sym = ResolveSymInPhdr(info, "on_log_message")) {
            out->app_base = static_cast<uintptr_t>(info->dlpi_addr);
            out->on_log_message = sym;
            out->app_frb_sync = ResolveSymInPhdr(info, "frb_pde_ffi_dispatcher_sync");
            out->app_frb_primary = ResolveSymInPhdr(info, "frb_pde_ffi_dispatcher_primary");
            out->app_frb_primary_real = DecodeArm64Branch(out->app_frb_primary);
            out->app_frb_hash = ResolveSymInPhdr(info, "frb_get_rust_content_hash");
            out->app_theme_api_ver = ResolveSymInPhdr(info, "HyperTheme_get_api_version");
            VFR_LOGI("[SCAN] Found libapp_launcher.so (%s) base=0x%" PRIxPTR, info->dlpi_name,
                     out->app_base);
        }
    }

    if (!out->res_frb_sync) {
        if (void *ver = ResolveSymInPhdr(info, "resources_frb_dart_version")) {
            out->res_base = static_cast<uintptr_t>(info->dlpi_addr);
            out->res_dart_version = ver;
            out->res_frb_sync = ResolveSymInPhdr(info, "frb_pde_ffi_dispatcher_sync");
            out->res_frb_hash = ResolveSymInPhdr(info, "frb_get_rust_content_hash");
            VFR_LOGI("[SCAN] Found libresources_frb.so (%s) base=0x%" PRIxPTR, info->dlpi_name,
                     out->res_base);
        }
    }

    return 0;
}

#if VECTOR_FR_ENABLE_HOOKS
using OnLogMessageFn = uint64_t (*)(int32_t level, const char *str1, const void *arg2);
OnLogMessageFn g_orig_on_log_message = nullptr;
std::atomic<uint32_t> g_log_hits{0};

uint64_t HookOnLogMessage(int32_t level, const char *str1, const void *arg2) {
    const uint32_t n = g_log_hits.fetch_add(1, std::memory_order_relaxed);
    if (n < 50 || (n % 25) == 0) {
        VFR_LOGI("[on_log_message #%u] level=%d str1=%s arg2=%p",
                 n, level, str1 ? str1 : "(null)", arg2);
    }
    return g_orig_on_log_message(level, str1, arg2);
}

struct FrbWireRet {
    uint64_t x0;
    uint64_t x1;
};

using ResFrbSyncFn = FrbWireRet (*)(int32_t func_id, const void *ptr,
                                    int32_t rust_vec_len, int32_t data_len);
ResFrbSyncFn g_orig_res_frb_sync = nullptr;
std::atomic<uint32_t> g_res_sync_hits{0};

FrbWireRet HookResFrbSync(int32_t func_id, const void *ptr,
                          int32_t rust_vec_len, int32_t data_len) {
    const uint32_t n = g_res_sync_hits.fetch_add(1, std::memory_order_relaxed);
    if (n < 50 || (n % 25) == 0) {
        VFR_LOGI("[res_frb_sync #%u] func_id=%d ptr=%p vec_len=%d data_len=%d",
                 n, func_id, ptr, rust_vec_len, data_len);
    }
    return g_orig_res_frb_sync(func_id, ptr, rust_vec_len, data_len);
}
#endif  // VECTOR_FR_ENABLE_HOOKS

void WorkerThread() {
    VFR_LOGI("Vector-FR probe pornit in %s (HOOKS=%d)", kTargetPkg, VECTOR_FR_ENABLE_HOOKS);

    ProbeResult res{};
    bool app_handled = false;
    bool res_handled = false;

    for (int attempt = 0; attempt < 200; ++attempt) {
        dl_iterate_phdr(PhdrCallback, &res);

        if (!app_handled && res.on_log_message) {
            app_handled = true;
            const uintptr_t log_off =
                reinterpret_cast<uintptr_t>(res.on_log_message) - res.app_base;
            VFR_LOGI("[APP] on_log_message=%p (off=0x%" PRIxPTR ")", res.on_log_message, log_off);
            VFR_LOGI("[APP] frb_sync=%p | primary_stub=%p -> real=%p",
                     res.app_frb_sync, res.app_frb_primary, res.app_frb_primary_real);
            VFR_LOGI("[APP] frb_hash=%p | theme_api_ver=%p",
                     res.app_frb_hash, res.app_theme_api_ver);
#if VECTOR_FR_ENABLE_HOOKS
            const int st = HookInline(
                res.on_log_message,
                reinterpret_cast<void *>(&HookOnLogMessage),
                reinterpret_cast<void **>(&g_orig_on_log_message));
            VFR_LOGI("[HOOK] on_log_message status=%d", st);
#endif
        }

        if (!res_handled && res.res_frb_sync) {
            res_handled = true;
            const uintptr_t sync_off =
                reinterpret_cast<uintptr_t>(res.res_frb_sync) - res.res_base;
            VFR_LOGI("[RES] dart_ver=%p | frb_hash=%p | frb_sync=%p (off=0x%" PRIxPTR ")",
                     res.res_dart_version, res.res_frb_hash, res.res_frb_sync, sync_off);
#if VECTOR_FR_ENABLE_HOOKS
            const int st = HookInline(
                res.res_frb_sync,
                reinterpret_cast<void *>(&HookResFrbSync),
                reinterpret_cast<void **>(&g_orig_res_frb_sync));
            VFR_LOGI("[HOOK] res_frb_sync status=%d", st);
#endif
        }

        if (app_handled && res_handled) {
            VFR_LOGI("Gata! Ambele librarii gasite.");
            return;
        }

        std::this_thread::sleep_for(std::chrono::milliseconds(300));
    }

    VFR_LOGW("Timeout la scanare: app_handled=%d res_handled=%d", app_handled, res_handled);
}

}  // namespace

#endif  // __aarch64__

void InitProbe() {
#if defined(__aarch64__)
    if (!IsTargetProcess()) return;

    static std::atomic<bool> started{false};
    if (started.exchange(true, std::memory_order_acq_rel)) return;

    std::thread(WorkerThread).detach();
#endif
}

}  // namespace vector::native::vector_fr


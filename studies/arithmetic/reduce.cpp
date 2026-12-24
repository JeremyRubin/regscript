// Standalone REDUCE kernel benchmark. See reduce.md for build commands.
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <random>
#ifdef USE_NEON
#include <arm_neon.h>
#endif

enum Mode { L1, L0, L2SQ, LINF, DOT, HAMMING };
constexpr const char* names[]{"L1", "L0", "L2SQ", "LINF", "DOT", "HAMMING"};

template<Mode M, bool Broadcast>
[[gnu::noinline]] uint32_t reduce(const uint8_t* x, const uint8_t* y, unsigned n, uint8_t pivot)
{
    unsigned i = 0;
    uint32_t result = 0;
#ifdef USE_NEON
    uint32x4_t sums = vdupq_n_u32(0);
    uint8x16_t maxima = vdupq_n_u8(0);
    for (; i + 16 <= n; i += 16) {
        auto a = vld1q_u8(x + i);
        auto b = Broadcast ? vdupq_n_u8(pivot) : vld1q_u8(y + i);
        auto d = vabdq_u8(a, b);
        if constexpr (M == LINF) maxima = vmaxq_u8(maxima, d);
        if constexpr (M == DOT || M == L2SQ) {
            if constexpr (M == L2SQ) a = b = d;
            sums = vpadalq_u16(sums, vmull_u8(vget_low_u8(a), vget_low_u8(b)));
            sums = vpadalq_u16(sums, vmull_high_u8(a, b));
        }
        if constexpr (M == L1 || M == L0 || M == HAMMING) {
            if constexpr (M == L0) d = vshrq_n_u8(vmvnq_u8(vceqq_u8(a, b)), 7);
            if constexpr (M == HAMMING) d = vcntq_u8(veorq_u8(a, b));
            sums = vpadalq_u16(sums, vpaddlq_u8(d));
        }
    }
    result = M == LINF ? vmaxvq_u8(maxima) : vaddvq_u32(sums);
#endif
    for (; i < n; ++i) {
        int a = x[i], b = Broadcast ? pivot : y[i];
        uint32_t d = std::abs(a - b);
        if constexpr (M == L1) result += d;
        if constexpr (M == L0) result += a != b;
        if constexpr (M == L2SQ) result += d * d;
        if constexpr (M == LINF) result = std::max(result, d);
        if constexpr (M == DOT) result += a * b;
        if constexpr (M == HAMMING) result += __builtin_popcount(a ^ b);
    }
    return result;
}

using Kernel = decltype(&reduce<L1, false>);
template<bool B>
constexpr Kernel kernels[]{reduce<L1,B>, reduce<L0,B>, reduce<L2SQ,B>,
                           reduce<LINF,B>, reduce<DOT,B>, reduce<HAMMING,B>};

int main()
{
    std::mt19937 rng(42);
    uint8_t x[1040], y[1040];
    for (auto& v : x) v = rng();
    for (auto& v : y) v = rng();
    std::puts("mode,rhs,bytes,median_ns");
    for (bool broadcast : {false, true}) {
        for (int m = 0; m < 6; ++m) {
            auto fn = broadcast ? kernels<true>[m] : kernels<false>[m];
            // Check every prefix against a scalar running reference.
            for (unsigned p : {0, 37, 255}) {
                uint32_t expected = 0;
                for (unsigned n = 0; n <= 520; ++n) {
                    if (fn(x, y, n, p) != expected) return 1;
                    unsigned a = x[n], b = broadcast ? p : y[n];
                    unsigned d = std::max(a,b) - std::min(a,b);
                    switch (m) {
                    case L1: expected += d; break;
                    case L0: expected += a != b; break;
                    case L2SQ: expected += d*d; break;
                    case LINF: expected = std::max(expected,d); break;
                    case DOT: expected += a*b; break;
                    case HAMMING: expected += __builtin_popcount(a^b); break;
                    }
                }
            }
            for (unsigned n : {0, 15, 16, 26, 32, 35, 47, 64, 128, 256, 511, 520}) {
                constexpr unsigned count = 50000;
                std::array<double, 9> samples;
                for (auto& ns : samples) {
                    uint32_t sum = 0;
                    auto start = std::chrono::steady_clock::now();
                    for (unsigned i = 0; i < count; ++i)
                        sum += fn(x + (i & 511), y + ((i*7) & 511), n, i);
                    asm volatile("" : : "r"(sum) : "memory");
                    ns = std::chrono::duration<double, std::nano>(
                        std::chrono::steady_clock::now() - start).count() / count;
                }
                std::sort(samples.begin(), samples.end());
                std::printf("%s,%s,%u,%.2f\n", names[m], broadcast ? "byte" : "vector", n, samples[4]);
            }
        }
    }
}

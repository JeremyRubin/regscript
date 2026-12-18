// Decode the fixtures from bench.py. No encoding or VM work is timed.
#include "z16.h"
#include <four_h.h>
#define ZSTD_STATIC_LINKING_ONLY
#include <zstd.h>

#include <algorithm>
#include <array>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <functional>
#include <iterator>
#include <string>
#include <vector>

#ifdef WITH_EDUCATIONAL
extern "C" size_t edu_decompress(void*, size_t, const void*, size_t);
#endif

using Bytes = std::vector<uint8_t>;

static void require(bool ok, const char* message)
{
    if (!ok) {
        std::fprintf(stderr, "failed: %s\n", message);
        std::exit(EXIT_FAILURE);
    }
}

static Bytes load(const std::string& path)
{
    std::ifstream file(path, std::ios::binary);
    require(bool(file), path.c_str());
    return Bytes(std::istreambuf_iterator<char>(file), {});
}

struct PageCheck {
    const Bytes& program;
    size_t next = 0;
};

static void check_page(void* arg, size_t offset, const uint8_t* data, size_t length)
{
    auto& check = *static_cast<PageCheck*>(arg);
    require(offset == check.next && offset < check.program.size() &&
            length == std::min<size_t>(2048, check.program.size() - offset) &&
            std::equal(data, data + length, check.program.data() + offset), "P2 page");
    check.next += length;
}

struct Trial {
    const char* name;
    std::function<bool()> decode;
    std::array<double, 27> times{};
};

static void bench(const std::string& dir, const char* layout)
{
    const auto base = dir + "/" + layout;
    const auto raw = load(base + ".bin"), four = load(base + ".4h");
    const auto frame = load(base + ".zst"), body = load(base + ".z16");
    const size_t n = raw.size();
    const auto* src = frame.data();
    const size_t len = frame.size();
    Bytes out(std::max<size_t>(1, n)), slots(64 * 2048);
    Z16Workspace work;
    size_t declared;
    require(z16_size(body.data(), body.size(), &declared) && declared == n, "compact length");
    const size_t bytes = ZSTD_estimateDCtxSize();
    std::vector<uint64_t> scratch((bytes + 7) / 8);
    auto* ctx = ZSTD_initStaticDCtx(scratch.data(), bytes);
    require(ctx, "ZSTD_initStaticDCtx");

    std::vector<Trial> trials{
        {"4HALF", [&] { return p2mr_4h_decode(four.data(), four.size(), 4'000'000, out.data(), n); }},
        {"libzstd", [&] { return ZSTD_decompress(out.data(), n, src, len) == n; }},
        {"libzstd-static", [&] { return ZSTD_decompressDCtx(ctx, out.data(), n, src, len) == n; }},
    };
    if (n <= slots.size()) {
        trials.push_back({"z16", [&] { return z16_decode(&work, body.data(), body.size(), out.data(), n); }});
    }
#ifdef WITH_EDUCATIONAL
    // Upstream exits on error. Run it only on the two pinned streams.
    if (std::string(layout) == "batch" || std::string(layout) == "plain") {
        trials.push_back({"educational", [&] { return edu_decompress(out.data(), n, src, len) == n; }});
    }
#endif
    for (auto& trial : trials) {
        for (size_t i = 0; i < n; ++i) out[i] = ~raw[i];
        require(trial.decode() && std::equal(raw.begin(), raw.end(), out.begin()), trial.name);
    }

    // A page can be overwritten later. Verify every byte as the page
    // completes, then time just the scheduled reads and writes.
    if (n > slots.size()) {
        PageCheck check{raw};
        require(z16_decode_p2(&work, body.data(), body.size(), slots.data(), n, check_page, &check)
                && check.next == n, "z16-P2");
        trials.push_back({"z16-P2", [&] {
            return z16_decode_p2(&work, body.data(), body.size(), slots.data(), n, nullptr, nullptr);
        }});
    }
    for (auto& trial : trials)
        for (int i = 0; i < 32; ++i) require(trial.decode(), trial.name);

    using Clock = std::chrono::steady_clock;
    constexpr int repeats = 96;
    for (size_t b = 0; b < trials.front().times.size(); ++b) {
        for (size_t j = 0; j < trials.size(); ++j) {
            auto& trial = trials[(b + j) % trials.size()];
            const auto start = Clock::now();
            for (int i = 0; i < repeats; ++i) require(trial.decode(), trial.name);
            trial.times[b] = std::chrono::duration<double, std::micro>(Clock::now() - start).count() / repeats;
        }
    }
    for (auto& [name, decode, times] : trials) {
        std::sort(times.begin(), times.end());
        std::printf("%s,%s,%.3f,%.3f,%.3f\n", layout, name, times[2], times[13], times[24]);
    }
}

int main(int argc, char** argv)
{
    require(argc >= 3, "usage: bench fixture-directory layout ...");
    std::fprintf(stderr, "libzstd %s, DCtx %zu B, Z16Workspace %zu B\n",
                 ZSTD_versionString(), ZSTD_estimateDCtxSize(), sizeof(Z16Workspace));
    std::puts("layout,decoder,p10_us,median_us,p90_us");
    for (int i = 2; i < argc; ++i) bench(argv[1], argv[i]);
}

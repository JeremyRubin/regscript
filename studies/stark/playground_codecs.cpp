// Compare projected item sizes and one-shot codec times for a whole program.
#include <four_h.h>

#include <brotli/decode.h>
#include <brotli/encode.h>
#include <libdeflate.h>
#include <lz4.h>
#include <lz4hc.h>
#include <lzma.h>
#include <zstd.h>

#include <algorithm>
#include <array>
#include <chrono>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <iterator>
#include <optional>
#include <vector>

using Bytes = std::vector<uint8_t>;

static void require(bool ok, const char* message)
{
    if (!ok) {
        std::cerr << message << '\n';
        std::exit(EXIT_FAILURE);
    }
}

static Bytes load(const char* path)
{
    std::ifstream input(path, std::ios::binary);
    require(bool(input), path);
    return Bytes(std::istreambuf_iterator<char>(input), {});
}

int main(int argc, char** argv)
{
    require(argc == 3, "usage: playground_codecs program.bin tagged.4h");
    auto program = load(argv[1]);
    const auto four = load(argv[2]);
    const size_t n = program.size();
    require(n <= 128 * 1024, "program needs a page schedule");

    // Some native APIs require non-null buffers even for zero bytes.
    if (program.empty()) program.push_back(0);
    Bytes output(program.size());

    // Each projected item has a selector. Streams without a decoded size
    // also need a three-byte length. The supplied 4HALF item is already tagged.
    auto measure_decode = [&](const char* name, size_t item_size, std::optional<long long> encode_ns,
                              auto decode) {
        for (size_t i = 0; i < n; ++i) output[i] = ~program[i];
        require(decode() && output == program, name);
        for (int i = 0; i < 8; ++i) require(decode(), name);

        constexpr int repeats = 256;
        std::array<long long, 15> times;
        for (auto& time : times) {
            const auto start = std::chrono::steady_clock::now();
            for (int i = 0; i < repeats; ++i) require(decode(), name);
            const auto elapsed = std::chrono::steady_clock::now() - start;
            time = std::chrono::duration_cast<std::chrono::nanoseconds>(elapsed).count();
            require(output == program, name);
        }
        std::sort(times.begin(), times.end());
        const auto median = times[times.size() / 2];
        std::cout << name << ',' << item_size << ',';
        if (encode_ns) std::cout << *encode_ns;
        std::cout << ',' << (median + repeats / 2) / repeats << '\n';
    };

    // The witness is absent from this codec-only measurement. Supply its
    // maximum size to disable any tighter spend-specific expansion bound.
    measure_decode("4HALF", four.size(), std::nullopt, [&] {
        return p2mr_4h_decode(four.data(), four.size(), 4'000'000, output.data(), n);
    });

    Bytes encoded(2 * n + 1024);
    auto measure_encode = [&](const char* name, auto encode) {
        const size_t size = encode();
        require(size && size <= encoded.size(), name);
        const Bytes expected(encoded.begin(), encoded.begin() + size);

        std::array<long long, 9> times;
        for (auto& time : times) {
            const auto start = std::chrono::steady_clock::now();
            const size_t written = encode();
            const auto elapsed = std::chrono::steady_clock::now() - start;
            time = std::chrono::duration_cast<std::chrono::nanoseconds>(elapsed).count();
            require(written == size && std::equal(expected.begin(), expected.end(), encoded.begin()), name);
        }
        std::sort(times.begin(), times.end());
        struct Sample { size_t size; long long ns; };
        return Sample{size, times[times.size() / 2]};
    };

    auto zstd = [&](const char* name, int window_log) {
        const auto frame = measure_encode(name, [&] {
            auto ctx = ZSTD_createCCtx();
            require(ctx && !ZSTD_isError(ZSTD_CCtx_setParameter(ctx, ZSTD_c_compressionLevel, 20))
                        && !ZSTD_isError(ZSTD_CCtx_setParameter(ctx, ZSTD_c_windowLog, window_log)), name);
            const size_t size = ZSTD_compress2(ctx, encoded.data(), encoded.size(), program.data(), n);
            ZSTD_freeCCtx(ctx);
            require(!ZSTD_isError(size), name);
            return size;
        });
        require(ZSTD_getFrameContentSize(encoded.data(), frame.size) == n, name);
        measure_decode(name, frame.size + 1, frame.ns, [&] {
            return ZSTD_decompress(output.data(), n, encoded.data(), frame.size) == n;
        });
    };
    zstd("Zstd-20", 0);
    zstd("Zstd-20-32KiB", 15);
    zstd("Zstd-20-16KiB", 14);

    auto lzma = [&](const char* name, unsigned dict_kib, unsigned lc) {
        lzma_options_lzma options{};
        lzma_filter filters[] = {{LZMA_FILTER_LZMA1, &options}, {LZMA_VLI_UNKNOWN, nullptr}};
        const auto stream = measure_encode(name, [&] {
            require(!lzma_lzma_preset(&options, 9 | LZMA_PRESET_EXTREME), name);
            options.dict_size = dict_kib * 1024;
            options.lc = lc;
            options.lp = options.pb = 0;
            size_t size = 0;
            require(lzma_raw_buffer_encode(filters, nullptr, program.data(), n,
                                           encoded.data(), &size, encoded.size()) == LZMA_OK, name);
            return size;
        });
        measure_decode(name, stream.size + 4, stream.ns, [&] {
            size_t in = 0, out = 0;
            return lzma_raw_buffer_decode(filters, nullptr, encoded.data(), &in, stream.size,
                                          output.data(), &out, n) == LZMA_OK && in == stream.size && out == n;
        });
    };
    lzma("LZMA1-192KiB", 192, 0);
    lzma("LZMA1-16KiB", 16, 1);

    const auto brotli = measure_encode("Brotli-11", [&] {
        size_t size = encoded.size();
        require(BrotliEncoderCompress(11, 18, BROTLI_MODE_GENERIC, n, program.data(),
                                      &size, encoded.data()), "Brotli encode failed");
        return size;
    });
    measure_decode("Brotli-11", brotli.size + 4, brotli.ns, [&] {
        size_t out = n;
        return BrotliDecoderDecompress(brotli.size, encoded.data(), &out, output.data())
               == BROTLI_DECODER_RESULT_SUCCESS && out == n;
    });

    const auto deflate = measure_encode("DEFLATE", [&] {
        auto compressor = libdeflate_alloc_compressor(12);
        require(compressor, "DEFLATE setup failed");
        const size_t size = libdeflate_deflate_compress(compressor, program.data(), n,
                                                        encoded.data(), encoded.size());
        libdeflate_free_compressor(compressor);
        return size;
    });
    measure_decode("DEFLATE", deflate.size + 4, deflate.ns, [&] {
        auto decoder = libdeflate_alloc_decompressor();
        if (!decoder) return false;
        // A null actual_out_nbytes_ret makes short output an error.
        const auto result = libdeflate_deflate_decompress(decoder, encoded.data(), deflate.size,
                                                          output.data(), n, nullptr);
        libdeflate_free_decompressor(decoder);
        return result == LIBDEFLATE_SUCCESS;
    });

    auto block = reinterpret_cast<char*>(encoded.data());
    const auto lz4 = measure_encode("LZ4-HC-12", [&] {
        return LZ4_compress_HC(reinterpret_cast<const char*>(program.data()), block, n, encoded.size(), 12);
    });
    measure_decode("LZ4-HC-12", lz4.size + 4, lz4.ns, [&] {
        return LZ4_decompress_safe(block, reinterpret_cast<char*>(output.data()),
                                   lz4.size, n) == static_cast<int>(n);
    });
}

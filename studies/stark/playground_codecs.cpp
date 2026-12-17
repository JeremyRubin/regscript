// Compare projected item sizes and one-shot decode times for a whole program.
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
    auto measure = [&](const char* name, size_t item_size, auto decode) {
        for (size_t i = 0; i < n; ++i) output[i] = ~program[i];
        require(decode() && output == program, name);
        for (int i = 0; i < 8; ++i) require(decode(), name);

        constexpr int repeats = 24;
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
        std::cout << name << ',' << item_size << ',' << (median + repeats / 2) / repeats << '\n';
    };

    // The witness is absent from this codec-only measurement. Supply its
    // maximum size to disable any tighter spend-specific expansion bound.
    measure("4HALF", four.size(), [&] {
        return p2mr_4h_decode(four.data(), four.size(), 4'000'000, output.data(), n);
    });

    Bytes encoded(2 * n + 1024);
    auto zstd = [&](const char* name, int window_log) {
        auto ctx = ZSTD_createCCtx();
        require(ctx && !ZSTD_isError(ZSTD_CCtx_setParameter(ctx, ZSTD_c_compressionLevel, 20))
                    && !ZSTD_isError(ZSTD_CCtx_setParameter(ctx, ZSTD_c_windowLog, window_log)), name);
        const size_t size = ZSTD_compress2(ctx, encoded.data(), encoded.size(), program.data(), n);
        ZSTD_freeCCtx(ctx);
        require(!ZSTD_isError(size) && ZSTD_getFrameContentSize(encoded.data(), size) == n, name);
        measure(name, size + 1, [&] {
            return ZSTD_decompress(output.data(), n, encoded.data(), size) == n;
        });
    };
    zstd("Zstd-20", 0);
    zstd("Zstd-20-32KiB", 15);
    zstd("Zstd-20-16KiB", 14);

    auto lzma = [&](const char* name, unsigned dict_kib, unsigned lc) {
        lzma_options_lzma options{};
        require(!lzma_lzma_preset(&options, 9 | LZMA_PRESET_EXTREME), name);
        options.dict_size = dict_kib * 1024;
        options.lc = lc;
        options.lp = options.pb = 0;
        lzma_filter filters[] = {{LZMA_FILTER_LZMA1, &options}, {LZMA_VLI_UNKNOWN, nullptr}};
        size_t size = 0;
        require(lzma_raw_buffer_encode(filters, nullptr, program.data(), n,
                                       encoded.data(), &size, encoded.size()) == LZMA_OK, name);
        measure(name, size + 4, [&] {
            size_t in = 0, out = 0;
            return lzma_raw_buffer_decode(filters, nullptr, encoded.data(), &in, size,
                                          output.data(), &out, n) == LZMA_OK && in == size && out == n;
        });
    };
    lzma("LZMA1-192KiB", 192, 0);
    lzma("LZMA1-16KiB", 16, 1);

    size_t brotli_size = encoded.size();
    require(BrotliEncoderCompress(11, 18, BROTLI_MODE_GENERIC, n, program.data(),
                                  &brotli_size, encoded.data()), "Brotli encode failed");
    measure("Brotli-11", brotli_size + 4, [&] {
        size_t out = n;
        return BrotliDecoderDecompress(brotli_size, encoded.data(), &out, output.data())
               == BROTLI_DECODER_RESULT_SUCCESS && out == n;
    });

    auto compressor = libdeflate_alloc_compressor(12);
    require(compressor, "DEFLATE setup failed");
    const size_t deflate_size = libdeflate_deflate_compress(compressor, program.data(), n,
                                                            encoded.data(), encoded.size());
    libdeflate_free_compressor(compressor);
    require(deflate_size, "DEFLATE encode failed");
    measure("DEFLATE", deflate_size + 4, [&] {
        auto decoder = libdeflate_alloc_decompressor();
        if (!decoder) return false;
        // A null actual_out_nbytes_ret makes short output an error.
        const auto result = libdeflate_deflate_decompress(decoder, encoded.data(), deflate_size,
                                                          output.data(), n, nullptr);
        libdeflate_free_decompressor(decoder);
        return result == LIBDEFLATE_SUCCESS;
    });

    auto block = reinterpret_cast<char*>(encoded.data());
    const int lz4_size = LZ4_compress_HC(reinterpret_cast<const char*>(program.data()),
                                         block, n, encoded.size(), 12);
    require(lz4_size > 0, "LZ4 encode failed");
    measure("LZ4-HC-12", lz4_size + 4, [&] {
        return LZ4_decompress_safe(block, reinterpret_cast<char*>(output.data()),
                                   lz4_size, n) == static_cast<int>(n);
    });
}

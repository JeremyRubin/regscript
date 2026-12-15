// SPDX-License-Identifier: BSD-3-Clause
// Decode ForHALF Compression (Julian Moik's stage 4H) into caller-owned storage.
#include "four_h.h"
#include <algorithm>
#include <array>
#include <cstddef>
#include <cstdint>
#include <cstring>

namespace {

class Bits {
    const uint8_t* bytes;
    size_t size;
    size_t position{0};

public:
    bool valid{true};

    Bits(const uint8_t* source, size_t length) : bytes(source), size(length) {}

    // A short final code can use the lookup table with zero extension.
    // Consuming the selected code still checks its actual bit length.
    unsigned peek(unsigned width) const
    {
        const size_t offset = position / 8;
        const size_t remaining = size - offset;
        const uint8_t* p = bytes + offset;
        uint32_t word = 0;
        if (remaining >= 4) {
            word = uint32_t(p[0]) | uint32_t(p[1]) << 8 |
                   uint32_t(p[2]) << 16 | uint32_t(p[3]) << 24;
        } else {
            for (size_t i = 0; i < remaining; ++i) word |= uint32_t(p[i]) << (8 * i);
        }
        return (word >> (position % 8)) & ((uint32_t{1} << width) - 1);
    }

    void skip(unsigned width)
    {
        if (width > size * 8 - position) valid = false;
        else position += width;
    }

    unsigned get(unsigned width)
    {
        const unsigned value = peek(width);
        skip(width);
        return value;
    }

    bool finished() const
    {
        return valid && (position + 7) / 8 == size && peek(8) == 0;
    }
};

constexpr unsigned MAX_WIDTH = 15;
constexpr unsigned LOOKUP_BITS = 9;
constexpr unsigned LITERALS = 400;
constexpr unsigned DISTANCES = 37;

// Canonical first codes and starting offsets in the packed symbol array.
bool code_layout(const std::array<unsigned, MAX_WIDTH + 1>& count,
                 std::array<unsigned, MAX_WIDTH + 1>& next,
                 std::array<unsigned, MAX_WIDTH + 1>& offsets)
{
    unsigned first = 0, total = 0;
    for (unsigned n = 1; n <= MAX_WIDTH; ++n) {
        next[n] = first;
        offsets[n] = total;
        if (first + count[n] > (1U << n)) return false;
        first = (first + count[n]) * 2;
        total += count[n];
    }
    return first == (1U << (MAX_WIDTH + 1));
}

// Nine-bit lookahead is transmitted low bit first. The table is shared
// by all decoders and occupies 1 KiB of read-only storage.
constexpr std::array<uint16_t, 1 << LOOKUP_BITS> reversed_codes()
{
    std::array<uint16_t, 1 << LOOKUP_BITS> result{};
    for (unsigned i = 1; i < result.size(); ++i)
        result[i] = uint16_t(result[i / 2] / 2 + (i % 2) * 256);
    return result;
}
constexpr auto REVERSED_CODES = reversed_codes();

class Code {
    std::array<uint16_t, 1 << LOOKUP_BITS> quick{};
    std::array<unsigned, MAX_WIDTH + 1> count{};
    std::array<uint16_t, LITERALS> symbols{};

public:
    bool build(const uint8_t* widths, size_t size)
    {
        for (size_t i = 0; i < size; ++i) {
            if (widths[i]) ++count[widths[i]];
        }
        std::array<unsigned, MAX_WIDTH + 1> first{}, offsets{};
        if (!code_layout(count, first, offsets)) return false;
        for (size_t s = 0; s < size; ++s) {
            unsigned n = widths[s];
            if (n) symbols[offsets[n]++] = uint16_t(s);
        }
        for (unsigned n = 1; n <= LOOKUP_BITS; ++n) {
            unsigned start = offsets[n] - count[n];
            for (unsigned j = 0; j < count[n]; ++j) {
                unsigned code = first[n] + j;
                unsigned reversed = REVERSED_CODES[code] >> (LOOKUP_BITS - n);
                unsigned symbol = symbols[start + j];
                for (size_t i = reversed; i < quick.size(); i += 1U << n)
                    quick[i] = uint16_t((symbol << 4) | n);
            }
        }
        return true;
    }

    unsigned read(Bits& bits) const
    {
        const unsigned entry = quick[bits.peek(LOOKUP_BITS)];
        if (entry) {
            bits.skip(entry & 15);
            return entry >> 4;
        }
        unsigned code = 0, first = 0, index = 0;
        for (unsigned n = 1; n <= MAX_WIDTH; ++n) {
            code = 2 * code + bits.get(1);
            if (code < first + count[n]) return symbols[index + code - first];
            first = 2 * (first + count[n]);
            index += count[n];
        }
        bits.valid = false;
        return 0;
    }
};

constexpr std::array<unsigned, 36> LENGTH_BITS = {
    0,0,0,0,0,0,0,0,1,1,1,1,2,2,2,2,3,3,3,3,4,4,4,4,5,5,5,5,8,9,10,11,12,13,14,15
};
constexpr std::array<unsigned, DISTANCES> DIST_BITS = {
    0,0,0,0,1,1,2,2,3,3,4,4,5,5,6,6,7,7,8,8,9,9,10,10,11,11,12,12,13,13,15,16,17,18,19,20,21
};
template<size_t N> constexpr auto bases(const std::array<unsigned, N>& widths, unsigned start)
{
    std::array<unsigned, N> result{};
    for (size_t i = 0; i < N; ++i) {
        result[i] = start;
        start += 1U << widths[i];
    }
    return result;
}
constexpr auto LENGTH_BASE = bases(LENGTH_BITS, 3);
constexpr auto DIST_BASE = bases(DIST_BITS, 1);

bool read_code_widths(Bits& bits, const Code& meta,
                      std::array<uint8_t, LITERALS + DISTANCES>& widths)
{
    size_t at = 0;
    while (at < widths.size()) {
        const unsigned s = meta.read(bits);
        if (!bits.valid) return false;
        if (s < 16) {
            widths[at++] = uint8_t(s);
        } else {
            if (s == 16 && !at) return false;
            const unsigned length = (s == 18 ? 11 : 3) + bits.get(s == 16 ? 2 : s == 17 ? 3 : 7);
            if (length > widths.size() - at || !bits.valid) return false;
            const uint8_t width = s == 16 ? widths[at - 1] : 0;
            std::fill_n(widths.begin() + at, length, width);
            at += length;
        }
    }
    return true;
}

bool read_tables(Bits& bits, Code& literals, Code& distances)
{
    constexpr unsigned order[] = {16,17,18,0,8,7,9,6,10,5,11,4,12,3,13,2,14,1,15};
    uint8_t header[19]{};
    const unsigned entries = 4 + bits.get(4);
    for (unsigned i = 0; i < entries; ++i) header[order[i]] = bits.get(3);
    Code meta;
    if (!bits.valid || !meta.build(header, 19)) return false;
    std::array<uint8_t, LITERALS + DISTANCES> widths;
    if (!read_code_widths(bits, meta, widths)) return false;
    return literals.build(widths.data(), LITERALS) &&
           distances.build(widths.data() + LITERALS, DISTANCES);
}

struct Token {
    unsigned length; // Zero for a literal.
    unsigned value;  // A literal byte or a newly encoded distance.
    unsigned kind;   // Zero for a new distance, 1..3 for the recent list.
};

Token read_token(Bits& bits, const Code& literals, const Code& distances)
{
    const unsigned symbol = literals.read(bits);
    if (symbol < 256) return {0, symbol, 0};
    const unsigned kind = (symbol - 256) / LENGTH_BITS.size();
    const unsigned slot = (symbol - 256) % LENGTH_BITS.size();
    const unsigned length = LENGTH_BASE[slot] + bits.get(LENGTH_BITS[slot]);
    if (kind) return {length, 0, kind};
    const unsigned ds = distances.read(bits);
    return {length, DIST_BASE[ds] + bits.get(DIST_BITS[ds]), 0};
}

// Both memcpy ranges are disjoint. Double the initialized prefix after
// seeding it from the bytes preceding this match.
void copy_match(uint8_t* output, size_t pos, unsigned length, unsigned distance)
{
    unsigned copied = std::min(length, distance);
    std::memcpy(output + pos, output + pos - distance, copied);
    while (copied < length) {
        const unsigned next = std::min(copied, length - copied);
        std::memcpy(output + pos + copied, output + pos, next);
        copied += next;
    }
}

} // namespace

bool p2mr_4h_size(const uint8_t* item, size_t item_size, size_t physical_size,
                  size_t* decoded_size)
{
    if (!decoded_size || !item || item_size < 4 || item_size > physical_size ||
        physical_size > 4'000'000 || item[0] != 0x04) return false;
    const size_t size = uint32_t(item[1]) | uint32_t(item[2]) << 8 |
                        uint32_t(item[3] & 0x3f) << 16;
    if (size > 4'000'000 || size > 16 * physical_size) return false;
    *decoded_size = size;
    return true;
}

bool p2mr_4h_decode(const uint8_t* item, size_t item_size, size_t physical_size,
                    uint8_t* output, size_t output_len)
{
    size_t size;
    if (!p2mr_4h_size(item, item_size, physical_size, &size) || size != output_len ||
        (size && !output)) return false;
    Bits bits(item, item_size);
    bits.skip(8 + 22);
    Code literals, distances;
    if (!read_tables(bits, literals, distances)) return false;

    unsigned recent[] = {1, 2, 3};
    size_t pos = 0;
    while (pos < output_len) {
        const Token token = read_token(bits, literals, distances);
        if (!bits.valid) return false;
        if (!token.length) {
            output[pos++] = uint8_t(token.value);
            continue;
        }
        const unsigned kind = token.kind;
        const unsigned distance = kind ? recent[kind - 1] : token.value;
        if (distance > pos || token.length > output_len - pos) return false;
        if (!kind || kind == 3) recent[2] = recent[1];
        if (kind != 1) recent[1] = recent[0];
        recent[0] = distance;
        copy_match(output, pos, token.length, distance);
        pos += token.length;
    }
    return bits.finished();
}

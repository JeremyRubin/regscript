// SPDX-License-Identifier: BSD-3-Clause
// Offline Re-Pair encoder for the experimental program transport.
#include "codec.h"

#include <algorithm>
#include <charconv>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <queue>
#include <string_view>
#include <unordered_map>
#include <utility>
#include <vector>

namespace {

using Symbol = int;
using Pair = std::pair<Symbol, Symbol>;
using Key = uint64_t;

Key pair_key(Symbol left, Symbol right)
{
    return (Key{static_cast<uint32_t>(left)} << 32) | static_cast<uint32_t>(right);
}

struct Occurrences {
    int count{0};
    std::vector<int> positions;
};

struct Node {
    Symbol symbol;
    int before, after;
};

class Bits {
public:
    std::vector<uint8_t> bytes;

    void write(uint32_t value, unsigned width)
    {
        buffer = (buffer << width) | value;
        available += width;
        while (available >= 8) {
            available -= 8;
            bytes.push_back(static_cast<uint8_t>(buffer >> available));
        }
    }

    void finish() { write(0, (8 - available) % 8); }

private:
    uint32_t buffer{0};
    unsigned available{0};
};

class Grammar {
public:
    explicit Grammar(const std::vector<uint8_t>& data)
    {
        nodes.reserve(data.size());
        for (int i = 0; i < static_cast<int>(data.size()); ++i) {
            nodes.push_back({data[i], i - 1, i + 1});
        }
        nodes.back().after = -1;
        for (int i = 0; nodes[i].after >= 0; ++i) add(i);
        publish_pairs();
    }

    void build(unsigned rule_limit)
    {
        // Counts of existing pairs can only decline. All new pairs
        // contain the fresh symbol, so only those need fresh queue entries.
        // Break frequency ties by the numeric pair for reproducible output.
        while (!queue.empty() && rules.size() < rule_limit) {
            const auto [count, key] = queue.top();
            queue.pop();
            if (count < 2) break;
            auto& occurrences = pairs.at(key);
            if (occurrences.count != count) {
                if (occurrences.count >= 2) queue.emplace(occurrences.count, key);
                continue;
            }
            const Symbol left = static_cast<Symbol>(key >> 32);
            const Symbol right = static_cast<Symbol>(static_cast<uint32_t>(key));
            const unsigned height = 1 + std::max(symbol_height(left), symbol_height(right));
            if (height > RS_TRANSPORT_MAX_HEIGHT) continue;

            auto positions = std::move(occurrences.positions);
            const Symbol symbol = 256 + static_cast<int>(rules.size());
            for (const int i : positions) {
                const int j = nodes[i].after;
                if (nodes[i].symbol != left || j < 0 || nodes[j].symbol != right) continue;
                const int p = nodes[i].before, n = nodes[j].after;
                remove(p);
                remove(i);
                remove(j);
                nodes[i] = {symbol, p, n};
                nodes[j] = {-1, -1, -1};
                if (n >= 0) nodes[n].before = i;
                add(p);
                add(i);
            }
            rules.emplace_back(left, right);
            heights.push_back(height);
            publish_pairs();
        }
    }

    std::vector<uint8_t> encode(uint32_t decoded_size) const
    {
        Bits bits;
        bits.write(2, 8);
        for (unsigned i = 0; i < 4; ++i) bits.write((decoded_size >> (8 * i)) & 255, 8);
        std::vector<int> ids(rules.size(), -1);
        unsigned count = 0, width = 0;
        const auto emit = [&](auto& self, Symbol symbol) -> void {
            if (symbol < 256) {
                bits.write(2, 2);
                bits.write(symbol, 8);
                return;
            }
            const auto rule = static_cast<size_t>(symbol - 256);
            if (ids[rule] >= 0) {
                bits.write(0, 1);
                bits.write(static_cast<uint32_t>(ids[rule]), width);
                return;
            }
            bits.write(3, 2);
            self(self, rules[rule].first);
            self(self, rules[rule].second);
            ids[rule] = static_cast<int>(count);
            if (count == (1U << width)) ++width;
            ++count;
        };
        for (int i = 0; i >= 0; i = nodes[i].after) emit(emit, nodes[i].symbol);
        bits.finish();
        return std::move(bits.bytes);
    }

private:
    std::vector<Node> nodes;
    std::vector<Pair> rules;
    std::vector<unsigned> heights;
    std::unordered_map<Key, Occurrences> pairs;
    std::vector<Key> new_pairs;
    std::priority_queue<std::pair<int, Key>> queue;

    unsigned symbol_height(Symbol symbol) const { return symbol < 256 ? 0 : heights[symbol - 256]; }

    Key key_at(int i) const { return pair_key(nodes[i].symbol, nodes[nodes[i].after].symbol); }

    void add(int i)
    {
        if (i < 0 || nodes[i].after < 0) return;
        const auto key = key_at(i);
        const auto [entry, inserted] = pairs.try_emplace(key);
        if (inserted) new_pairs.push_back(key);
        entry->second.positions.push_back(i);
        ++entry->second.count;
    }

    void remove(int i)
    {
        if (i >= 0 && nodes[i].after >= 0) --pairs.at(key_at(i)).count;
    }

    void publish_pairs()
    {
        for (const auto key : new_pairs) {
            const int count = pairs.at(key).count;
            if (count >= 2) queue.emplace(count, key);
        }
        new_pairs.clear();
    }
};

} // namespace

int main(int argc, char** argv)
{
    if (argc < 3 || argc > 4) {
        std::cerr << "usage: grammar_encode INPUT OUTPUT [MAX_RULES]\n";
        return 1;
    }
    unsigned rule_limit = RS_TRANSPORT_MAX_RULES;
    if (argc == 4) {
        const std::string_view arg(argv[3]);
        const auto end = arg.data() + arg.size();
        const auto parsed = std::from_chars(arg.data(), end, rule_limit);
        if (parsed.ec != std::errc{} || parsed.ptr != end || rule_limit > RS_TRANSPORT_MAX_RULES) {
            std::cerr << "MAX_RULES must be an integer from 0 to " << RS_TRANSPORT_MAX_RULES << '\n';
            return 1;
        }
    }
    std::ifstream in(argv[1], std::ios::binary | std::ios::ate);
    const auto size = in.tellg();
    if (size < 1 || size > RS_TRANSPORT_MAX_OUTPUT) {
        std::cerr << "could not read a program of 1 to 4000000 bytes\n";
        return 1;
    }
    in.seekg(0);
    std::vector<uint8_t> data(static_cast<size_t>(size));
    if (!in.read(reinterpret_cast<char*>(data.data()), size)) return 1;

    Grammar grammar(data);
    grammar.build(rule_limit);
    const auto wire = grammar.encode(static_cast<uint32_t>(size));
    std::vector<uint8_t> decoded(data.size());
    if (!rs_transport_decode(wire.data() + 5, wire.size() - 5, decoded.data(), decoded.size()) ||
        decoded != data) {
        std::cerr << "encoded program failed round trip\n";
        return 1;
    }
    std::ofstream out(argv[2], std::ios::binary);
    out.write(reinterpret_cast<const char*>(wire.data()), static_cast<std::streamsize>(wire.size()));
    out.close();
    return out ? 0 : 1;
}

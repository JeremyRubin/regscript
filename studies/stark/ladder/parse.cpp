// Offline LZ parser. Prices and tokens use host-endian words for the
// local Python driver. They are independent of the compressed wire format.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <limits>
#include <vector>

using Bytes = std::vector<uint8_t>;
using Recent = std::array<uint32_t, 3>;
constexpr uint32_t NONE = std::numeric_limits<uint32_t>::max();
constexpr unsigned MAX_MATCH = 65538;
constexpr unsigned LENGTH_SLOTS = 36;

struct Step {
    uint32_t cost = NONE;
    uint32_t length = 0, distance = 0;
    Recent recent{};
};

struct Token {
    uint32_t length, value; // A length of one carries the literal byte.
};
static_assert(sizeof(Token) == 2 * sizeof(uint32_t));

struct Prices {
    std::array<uint8_t, 256> literals{};
    std::array<uint32_t, LENGTH_SLOTS> base{};
    std::array<std::array<uint8_t, LENGTH_SLOTS>, 4> copy{};
    Bytes distances;
};

// Several prefix lengths allow a long distant match to survive a dense
// cluster of nearby three-byte matches. Verify every hash hit in data.
struct Chain {
    unsigned width, depth;
    uint64_t power = 1;
    std::vector<uint32_t> head, previous;

    Chain(unsigned width, unsigned depth, size_t size, size_t buckets)
        : width(width), depth(depth), head(buckets, NONE), previous(size, NONE)
    {
        for (unsigned i = 0; i < width; ++i) power *= 257;
    }

    uint32_t insert(const std::vector<uint64_t>& hashes, uint32_t offset)
    {
        uint64_t h = hashes[offset + width] - hashes[offset] * power;
        h ^= h >> 31;
        h *= UINT64_C(0x9e3779b97f4a7c15);
        const size_t bucket = (h ^ (h >> 32)) & (head.size() - 1);
        previous[offset] = head[bucket];
        head[bucket] = offset;
        return previous[offset];
    }
};

static unsigned common(const uint8_t* a, const uint8_t* b, unsigned limit)
{
    unsigned i = 0;
    while (i + 8 <= limit && std::memcmp(a + i, b + i, 8) == 0) i += 8;
    while (i < limit && a[i] == b[i]) ++i;
    return i;
}

static void relax(Step& target, uint32_t cost, unsigned length, uint32_t distance)
{
    if (cost < target.cost) {
        target.cost = cost;
        target.length = length;
        target.distance = distance;
    }
}

// A long length code has one bit price for an entire interval. Relax all
// its endpoints in a segment tree, reading the best offer at each offset.
struct Offer {
    uint32_t cost = NONE, from = 0, distance = 0;
};

class LongMatches {
    size_t leaves = 1;
    std::vector<Offer> tree;

    void offer(size_t node, const Offer& edge)
    {
        if (edge.cost < tree[node].cost) tree[node] = edge;
    }

public:
    explicit LongMatches(size_t size)
    {
        while (leaves < size) leaves *= 2;
        tree.resize(2 * leaves);
    }

    void add(size_t first, size_t last, const Offer& edge)
    {
        size_t left = first + leaves, right = last + leaves + 1;
        while (left < right) {
            if (left & 1) offer(left++, edge);
            if (right & 1) offer(--right, edge);
            left /= 2;
            right /= 2;
        }
    }

    void apply(uint32_t i, Step& step) const
    {
        for (size_t node = i + leaves; node; node /= 2) {
            const auto& edge = tree[node];
            relax(step, edge.cost, i - edge.from, edge.distance);
        }
    }
};

static std::vector<Token> parse(const Bytes& data, const Prices& prices)
{
    const uint32_t n = data.size();
    std::vector<Step> steps(n + 1);
    steps[0].cost = 0;
    steps[0].recent = {1, 2, 3};
    LongMatches long_matches(n + 1);
    std::vector<uint64_t> hashes(n + 1, 0);
    for (uint32_t i = 0; i < n; ++i) hashes[i + 1] = 257 * hashes[i] + data[i];
    size_t buckets = 1;
    while (buckets < n && buckets < (1U << 20)) buckets *= 2;
    std::array chains{Chain(3, 48, n, buckets), Chain(8, 16, n, buckets),
                      Chain(32, 8, n, buckets), Chain(128, 4, n, buckets)};
    std::vector<uint32_t> seen(n, NONE), match_end(n + 1, 0);
    for (uint32_t i = 0; i < n; ++i) {
        Step& step = steps[i];
        long_matches.apply(i, step);
        if (i) {
            step.recent = steps[i - step.length].recent;
            if (step.distance) {
                auto end = std::find(step.recent.begin(), step.recent.end(), step.distance);
                if (end == step.recent.end()) --end;
                std::move_backward(step.recent.begin(), end, end + 1);
                step.recent[0] = step.distance;
            }
        }
        relax(steps[i + 1], step.cost + prices.literals[data[i]], 1, 0);
        const unsigned limit = std::min<uint32_t>(MAX_MATCH, n - i);
        if (limit < 3) continue;

        // Each cached end proves equality from the current offset to that
        // end at this distance: offsets are visited in increasing order.
        auto match = [&](uint32_t source) -> unsigned {
            if (seen[source] == i) return 0;
            seen[source] = i;
            auto& end = match_end[i - source];
            unsigned len = end > i ? std::min(end - i, limit) : 0;
            if (len < limit) {
                len += common(data.data() + i + len, data.data() + source + len, limit - len);
                end = i + len;
            }
            return len;
        };

        auto offer = [&](unsigned first, unsigned last, unsigned mode, unsigned distance_cost, uint32_t d) {
            for (unsigned slot = 0; slot < LENGTH_SLOTS && prices.base[slot] <= last; ++slot) {
                const unsigned lo = std::max(first, prices.base[slot]);
                const unsigned next = slot + 1 < LENGTH_SLOTS ? prices.base[slot + 1] : MAX_MATCH + 1;
                const unsigned hi = std::min(last, next - 1);
                if (lo > hi) continue;
                const unsigned cost = step.cost + prices.copy[mode][slot] + distance_cost;
                if (slot < 28) {
                    for (unsigned len = lo; len <= hi; ++len) relax(steps[i + len], cost, len, d);
                } else {
                    long_matches.add(i + lo, i + hi, {cost, i, d});
                }
            }
        };
        for (unsigned k = 0; k < step.recent.size(); ++k) {
            const uint32_t d = step.recent[k];
            if (d <= i) offer(3, match(i - d), k + 1, 0, d);
        }
        // At a given new-distance price, its longest match subsumes all
        // shorter hits. More expensive distances need only extend that reach.
        struct Hit { unsigned length = 0; uint32_t distance = 0; };
        std::array<Hit, 37> hits{}; // Maximum 15 Huffman bits + 21 extra bits.
        for (auto& chain : chains) {
            if (limit < chain.width) continue;
            auto source = chain.insert(hashes, i);
            for (unsigned k = 0; source != NONE && k < chain.depth; ++k) {
                const uint32_t d = i - source;
                const unsigned len = match(source);
                Hit& hit = hits[prices.distances[d]];
                if (len > hit.length) hit = {len, d};
                source = chain.previous[source];
            }
        }
        unsigned first = 3;
        for (unsigned price = 0; price < hits.size(); ++price) {
            const auto [last, d] = hits[price];
            if (last >= first) {
                offer(first, last, 0, price, d);
                first = last + 1;
            }
        }
    }
    long_matches.apply(n, steps[n]);
    std::vector<Token> tokens;
    for (uint32_t i = n; i > 0;) {
        const Step& step = steps[i];
        i -= step.length;
        tokens.push_back({step.length, step.distance ? step.distance : data[i]});
    }
    std::reverse(tokens.begin(), tokens.end());
    return tokens;
}

int main()
{
    uint32_t size;
    if (std::fread(&size, sizeof(size), 1, stdin) != 1 || size > 4'000'000) return 1;
    Bytes data(size);
    Prices prices;
    prices.distances.resize(size + 1);
    auto read = [](auto& bytes) {
        return std::fread(bytes.data(), 1, bytes.size(), stdin) == bytes.size();
    };
    if (!read(prices.literals) ||
        std::fread(prices.base.data(), sizeof(uint32_t), LENGTH_SLOTS, stdin) != LENGTH_SLOTS) return 1;
    for (auto& mode : prices.copy) if (!read(mode)) return 1;
    if (!read(prices.distances) || !read(data) || std::fgetc(stdin) != EOF) return 1;
    if (std::any_of(prices.distances.begin(), prices.distances.end(), [](auto bits) { return bits > 36; })) return 1;

    const auto tokens = parse(data, prices);
    return std::fwrite(tokens.data(), sizeof(Token), tokens.size(), stdout) != tokens.size();
}

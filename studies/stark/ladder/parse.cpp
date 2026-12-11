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
constexpr unsigned MAX_MATCH = 258;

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
    std::array<uint8_t, MAX_MATCH + 1> lengths{};
    std::array<uint8_t, 3> recent{};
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

static std::vector<Token> parse(const Bytes& data, const Prices& prices)
{
    const uint32_t n = data.size();
    std::vector<Step> steps(n + 1);
    steps[0].cost = 0;
    std::vector<uint64_t> hashes(n + 1, 0);
    for (uint32_t i = 0; i < n; ++i) hashes[i + 1] = 257 * hashes[i] + data[i];
    size_t buckets = 1;
    while (buckets < n && buckets < (1U << 20)) buckets *= 2;
    std::array chains{Chain(3, 48, n, buckets), Chain(8, 16, n, buckets),
                      Chain(32, 8, n, buckets), Chain(128, 4, n, buckets)};
    std::vector<uint32_t> seen(n, NONE);
    for (uint32_t i = 0; i < n; ++i) {
        Step& step = steps[i];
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
        std::array<uint8_t, MAX_MATCH + 1> cost;
        cost.fill(255);
        std::array<uint32_t, MAX_MATCH + 1> distance;
        unsigned longest = 0;
        auto consider = [&](uint32_t source, uint8_t price) {
            if (seen[source] == i) return;
            seen[source] = i;
            const unsigned length = common(data.data() + i, data.data() + source, limit);
            if (length < 3) return;
            if (price < cost[length]) {
                cost[length] = price;
                distance[length] = i - source;
            }
            longest = std::max(longest, length);
        };
        for (unsigned k = 0; k < step.recent.size(); ++k) {
            const uint32_t d = step.recent[k];
            if (d) consider(i - d, prices.recent[k]);
        }
        for (auto& chain : chains) {
            if (limit < chain.width) continue;
            auto source = chain.insert(hashes, i);
            for (unsigned k = 0; source != NONE && k < chain.depth; ++k) {
                consider(source, prices.distances[i - source]);
                source = chain.previous[source];
            }
        }
        // Each match is also valid at every shorter length down to 3.
        // At each length use the cheapest distance among the eligible hits.
        unsigned cheapest = 255;
        uint32_t d = 0;
        for (unsigned len = longest; len >= 3; --len) {
            if (cost[len] < cheapest) {
                cheapest = cost[len];
                d = distance[len];
            }
            relax(steps[i + len], step.cost + prices.lengths[len] + cheapest, len, d);
        }
    }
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
    if (!read(prices.literals) || !read(prices.lengths) || !read(prices.recent) ||
        !read(prices.distances) || !read(data) || std::fgetc(stdin) != EOF) return 1;
    const auto tokens = parse(data, prices);
    return std::fwrite(tokens.data(), sizeof(Token), tokens.size(), stdout) != tokens.size();
}

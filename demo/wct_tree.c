/*
 * Offline Winternitz tree construction for the succinct and fast profiles.
 * Stdin is the 32-byte secret key followed by the 16-byte public seed.
 * fast-forest also consumes the already computed 16-byte selected forest root.
 * With a leaf index, stdout is root || authentication path (leaf first).
 * "all" writes every public node in binary heap order, including an
 * unused zero slot at index zero. The root is at byte offset 16.
 */
#define OPENSSL_API_COMPAT 0x10101000L
#include <openssl/sha.h>

#include <errno.h>
#include <pthread.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>

enum { N = 16, BASE_BYTES = 17, MAX_LANES = 33, MAX_HEIGHT = 21, MAX_THREADS = 64 };
enum { GROUP_HEIGHT = 6, GROUP_SIZE = 1 << GROUP_HEIGHT, FOREST_TREES = 5, FOREST_LEAVES = 512 };
struct chains {
    unsigned width, lanes, end;
    unsigned char address_tag, secret_tag, leaf_tag;
};
static const struct chains succinct = {3, 22, 63, 4, 9, 5};
static const struct chains succinct128 = {3, 19, 127, 4, 9, 5};
static const struct chains fast_upper = {2, 33, 15, 4, 9, 5};
static const struct chains forest = {2, 5, 31, 11, 8, 1};
typedef unsigned char node[N];

struct tree {
    node *nodes;
    size_t leaf_count;
    unsigned char base[BASE_BYTES];
    const struct chains *chains;
    unsigned char seed[N];
    uint64_t group;
    size_t selected_index;
    node selected_root;
    bool grouped_forests;
    SHA256_CTX hmac_inner, hmac_outer;
};

struct worker {
    const struct tree *tree;
    size_t first, last;
};

static void be32(unsigned char *out, uint32_t n)
{
    out[0] = (unsigned char)(n >> 24);
    out[1] = (unsigned char)(n >> 16);
    out[2] = (unsigned char)(n >> 8);
    out[3] = (unsigned char)n;
}

static void big_endian(unsigned char *out, uint64_t n, unsigned width)
{
    while (width) {
        out[--width] = (unsigned char)n;
        n >>= 8;
    }
}

static void context17(unsigned char out[BASE_BYTES], const unsigned char *input, size_t len)
{
    unsigned char digest[SHA256_DIGEST_LENGTH];
    SHA256(input, len, digest);
    memcpy(out, digest, BASE_BYTES);
}

static void hash16(SHA256_CTX prefix, const void *tail, size_t len, unsigned char *out)
{
    unsigned char digest[SHA256_DIGEST_LENGTH];
    SHA256_Update(&prefix, tail, len);
    SHA256_Final(digest, &prefix);
    memcpy(out, digest, N);
}

static void hmac_key(struct tree *tree, const unsigned char key[32])
{
    unsigned char inner[64], outer[64];
    memset(inner, 0x36, sizeof(inner));
    memset(outer, 0x5c, sizeof(outer));
    for (size_t i = 0; i < 32; ++i) {
        inner[i] ^= key[i];
        outer[i] ^= key[i];
    }
    SHA256_Init(&tree->hmac_inner);
    SHA256_Update(&tree->hmac_inner, inner, sizeof(inner));
    SHA256_Init(&tree->hmac_outer);
    SHA256_Update(&tree->hmac_outer, outer, sizeof(outer));
}

static void wots_leaves(const struct tree *tree, size_t first, size_t last)
{
    const struct chains *p = tree->chains;
    unsigned char address[1 + BASE_BYTES + 3] = {p->address_tag};
    const size_t address_size = 1 + BASE_BYTES + p->width;
    memcpy(address + 1, tree->base, BASE_BYTES);

    /* Every chain request fits one SHA-256 block, including padding. */
    unsigned char block[64] = {0};
    const size_t lane_pos = address_size, step_pos = lane_pos + 1, state_pos = step_pos + 1;
    size_t bytes = state_pos + N;
    block[bytes] = 0x80;
    be32(block + 60, 8 * (uint32_t)bytes);
    SHA256_CTX initial;
    SHA256_Init(&initial);
    for (size_t leaf = first; leaf < last; ++leaf) {
        node ends[MAX_LANES];
        big_endian(address + 1 + BASE_BYTES, leaf, p->width);
        memcpy(block, address, address_size);
        SHA256_CTX secret_prefix = tree->hmac_inner;
        SHA256_Update(&secret_prefix, &p->secret_tag, 1);
        SHA256_Update(&secret_prefix, address, address_size);
        for (unsigned lane = 0; lane < p->lanes; ++lane) {
            unsigned char inner[SHA256_DIGEST_LENGTH];
            block[lane_pos] = (unsigned char)lane;
            SHA256_CTX secret = secret_prefix;
            SHA256_Update(&secret, block + lane_pos, 1);
            SHA256_Final(inner, &secret);
            hash16(tree->hmac_outer, inner, sizeof(inner), block + state_pos);
            for (unsigned step = 0; step < p->end; ++step) {
                block[step_pos] = (unsigned char)step;
                SHA256_CTX ctx = initial;
                SHA256_Transform(&ctx, block);
                for (size_t k = 0; k < N / 4; ++k) be32(block + state_pos + k * 4, ctx.h[k]);
            }
            memcpy(ends[lane], block + state_pos, N);
        }
        SHA256_CTX ctx = initial;
        SHA256_Update(&ctx, &p->leaf_tag, 1);
        SHA256_Update(&ctx, address, address_size);
        hash16(ctx, ends, N * p->lanes, tree->nodes[tree->leaf_count + leaf]);
    }
}

static void make_parents(const struct tree *tree)
{
    unsigned width = tree->chains->width;
    SHA256_CTX prefix;
    SHA256_Init(&prefix);
    SHA256_Update(&prefix, tree->base, sizeof(tree->base));
    unsigned level = 1;
    for (size_t count = tree->leaf_count / 2; count; count /= 2, ++level) {
        for (size_t i = 0; i < count; ++i) {
            unsigned char coordinates[6];
            big_endian(coordinates, level, width);
            big_endian(coordinates + width, i, width);
            SHA256_CTX ctx = prefix;
            SHA256_Update(&ctx, coordinates, 2 * width);
            size_t parent = count + i;
            hash16(ctx, tree->nodes[2 * parent], 2 * N, tree->nodes[parent]);
        }
    }
}

static void forest_leaf(const struct tree *group, size_t index, node out)
{
    /* Each group leaf is the authenticated aggregate of five whole trees. */
    unsigned char position[1 + N + 8 + 1] = {13};
    memcpy(position + 1, group->seed, N);
    big_endian(position + 1 + N, group->group * GROUP_SIZE + index, 8);
    node nodes[2 * FOREST_LEAVES], roots[FOREST_TREES];
    struct tree subtree = *group;
    subtree.chains = &forest;
    subtree.leaf_count = FOREST_LEAVES;
    subtree.nodes = nodes;
    for (unsigned j = 0; j < FOREST_TREES; ++j) {
        position[sizeof(position) - 1] = (unsigned char)j;
        context17(subtree.base, position, sizeof(position));
        wots_leaves(&subtree, 0, FOREST_LEAVES);
        make_parents(&subtree);
        memcpy(roots[j], nodes[1], N);
    }
    position[0] = 12;
    SHA256_CTX ctx;
    SHA256_Init(&ctx);
    SHA256_Update(&ctx, position, sizeof(position) - 1);
    hash16(ctx, roots, sizeof(roots), out);
}

static void *make_leaves(void *arg)
{
    const struct worker *w = arg;
    const struct tree *tree = w->tree;
    if (tree->grouped_forests) {
        for (size_t i = w->first; i < w->last; ++i) {
            unsigned char *dest = tree->nodes[tree->leaf_count + i];
            if (i == tree->selected_index) memcpy(dest, tree->selected_root, N);
            else forest_leaf(tree, i, dest);
        }
    } else {
        wots_leaves(tree, w->first, w->last);
    }
    return NULL;
}

static bool make_tree(struct tree *tree, unsigned workers)
{
    pthread_t threads[MAX_THREADS];
    struct worker work[MAX_THREADS];
    if (workers > tree->leaf_count) workers = (unsigned)tree->leaf_count;
    for (unsigned i = 0; i < workers; ++i) {
        work[i] = (struct worker){tree, tree->leaf_count * i / workers,
                                 tree->leaf_count * (i + 1) / workers};
        if (pthread_create(&threads[i], NULL, make_leaves, &work[i]) != 0) {
            for (unsigned j = 0; j < i; ++j) pthread_join(threads[j], NULL);
            return false;
        }
    }
    for (unsigned i = 0; i < workers; ++i) {
        if (pthread_join(threads[i], NULL) != 0) abort();
    }

    make_parents(tree);
    return true;
}

static bool number(const char *arg, uint64_t limit, uint64_t *value)
{
    if (*arg < '0' || *arg > '9') return false;
    errno = 0;
    char *end;
    unsigned long long result = strtoull(arg, &end, 10);
    if (errno || *end || result > limit) return false;
    *value = (uint64_t)result;
    return true;
}

int main(int argc, char **argv)
{
    struct tree tree = {0};
    uint64_t height = GROUP_HEIGHT, layer = 0, tree_id = 0, index = 0, workers = 0;
    bool fast = argc > 1 && strcmp(argv[1], "fast-upper") == 0;
    bool radix128 = argc > 1 && strcmp(argv[1], "compact-128") == 0;
    tree.grouped_forests = argc > 1 && strcmp(argv[1], "fast-forest") == 0;
    tree.chains = &succinct;
    if (radix128) tree.chains = &succinct128;
    if (fast) tree.chains = &fast_upper;
    if (tree.grouped_forests) tree.chains = &forest;
    if (fast || tree.grouped_forests || radix128) {
        --argc;
        ++argv;
    }

    /* Strip the optional mode name. Each mode ends in LEAF [THREADS]. */
    int leaf_arg = tree.grouped_forests ? 2 : 4;
    bool valid = argc == leaf_arg + 1 || argc == leaf_arg + 2;
    bool all = valid && !fast && !tree.grouped_forests && strcmp(argv[leaf_arg], "all") == 0;
    if (valid && tree.grouped_forests) {
        valid = number(argv[1], (UINT64_C(1) << (45 - GROUP_HEIGHT)) - 1, &tree.group);
    } else if (valid) {
        valid = number(argv[1], fast ? 15 : MAX_HEIGHT, &height) && height &&
                number(argv[2], fast ? 2 : 1, &layer) && number(argv[3], UINT64_MAX, &tree_id);
    }
    if (!valid || (!all && !number(argv[leaf_arg], ((uint64_t)1 << height) - 1, &index)) ||
        (argc == leaf_arg + 2 && (!number(argv[leaf_arg + 1], MAX_THREADS, &workers) || !workers))) {
        fputs("usage: wct_tree HEIGHT LAYER TREE_ID LEAF|all [THREADS]\n"
              "       wct_tree compact-128 HEIGHT LAYER TREE_ID LEAF|all [THREADS]\n"
              "       wct_tree fast-upper HEIGHT LAYER TREE_ID LEAF [THREADS]\n"
              "       wct_tree fast-forest GROUP LEAF [THREADS]\n", stderr);
        return 2;
    }
    if (!workers) {
        workers = 1;
        long online = sysconf(_SC_NPROCESSORS_ONLN);
        if (online > 0) workers = online > MAX_THREADS ? MAX_THREADS : (unsigned)online;
    }

    unsigned char input[48];
    tree.selected_index = (size_t)index;
    if (fread(input, 1, sizeof(input), stdin) != sizeof(input) ||
        (tree.grouped_forests && fread(tree.selected_root, 1, N, stdin) != N) ||
        fgetc(stdin) != EOF || ferror(stdin)) {
        fputs("expected a key and public seed, plus the selected root for fast-forest\n", stderr);
        return 2;
    }
    tree.leaf_count = (size_t)1 << height;
    tree.nodes = calloc(2 * tree.leaf_count, sizeof(node));
    if (!tree.nodes) return 1;
    memcpy(tree.seed, input + 32, N);
    unsigned char base_input[1 + N + 1 + 8] = {14};
    memcpy(base_input + 1, tree.seed, N);
    if (tree.grouped_forests) {
        base_input[0] = 15;
        big_endian(base_input + 1 + N, tree.group, 8);
        context17(tree.base, base_input, 1 + N + 8);
    } else {
        base_input[1 + N] = (unsigned char)layer;
        big_endian(base_input + 1 + N + 1, tree_id, 8);
        context17(tree.base, base_input, sizeof(base_input));
    }
    hmac_key(&tree, input);
    bool ok = make_tree(&tree, (unsigned)workers);
    if (ok && all) {
        ok = fwrite(tree.nodes, N, 2 * tree.leaf_count, stdout) == 2 * tree.leaf_count;
    } else if (ok) {
        ok = fwrite(tree.nodes[1], 1, N, stdout) == N;
        for (size_t slot = tree.leaf_count + index; ok && slot > 1; slot /= 2) {
            ok = fwrite(tree.nodes[slot ^ 1], 1, N, stdout) == N;
        }
    }
    free(tree.nodes);
    return ok && fflush(stdout) == 0 ? 0 : 1;
}

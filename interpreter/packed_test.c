#include "packed.h"
#include <stdio.h>
#include <stdlib.h>

#define CHECK(test) do { if (!(test)) { fprintf(stderr, "%s:%d: %s\n", __FILE__, __LINE__, #test); exit(1); } } while (0)

static void check_directory(void)
{
    for (unsigned regions = 0; regions <= 64; ++regions) {
        for (unsigned routines = 0; routines <= 255; ++routines) {
            bool compact = regions < 8 && routines < 8 && regions + 8 * routines < 63;
            uint8_t bytes[] = {128 + 63 + regions, 0x80, 1, routines};
            Reader r = {{bytes, sizeof(bytes)}, 0};
            RsDirectoryHeader h;
            CHECK(rs_directory_header(&r, &h) == !compact);
            if (compact) {
                bytes[0] = 128 + regions + 8 * routines;
                r.pos = 0;
                CHECK(rs_directory_header(&r, &h));
            }
            CHECK(h.regions == regions && h.routines == routines && h.contribution == 128);
            CHECK(r.pos == (compact ? 3u : 4u));
        }
    }
    const uint8_t bodies[] = {0x11, 0x0f, 0xf2, 2, 0, 0x1f, 0x10, 0xf0, 0xb0};
    Reader r = {{bodies, sizeof(bodies)}, 0};
    DequeRoutine defs[3];
    CHECK(rs_directory_ranges(&r, defs, 3));
    CHECK(defs[0].body.data == defs[1].body.data && defs[1].body.len == 1);
    CHECK(defs[0].arity == 1 && !defs[0].return_mask);
    CHECK(defs[1].arity == 2 && defs[1].return_mask == 2);
    CHECK(defs[2].arity == 0 && defs[2].return_mask == 1);
    CHECK(defs[2].body.data == bodies + 8 && r.pos == sizeof(bodies));
    r.pos = 0;
    --r.bytes.len;
    CHECK(!rs_directory_ranges(&r, defs, 3));
    r.pos = 1;
    CHECK(!rs_directory_ranges(&r, defs, 1));

    for (unsigned mask = 0; mask <= UINT16_MAX; ++mask) {
        uint8_t raw[] = {0x1f, 0xf0, mask, mask >> 8, 0xf0};
        r = (Reader){{raw, sizeof(raw)}, 0};
        bool minimal = mask < (1u << RS_REGISTERS);
        for (unsigned n = 0; n < RS_REGISTERS; ++n)
            if (mask == (1u << n) - 1) minimal = false;
        CHECK(rs_directory_ranges(&r, defs, 1) == minimal);
        if (minimal) CHECK(defs[0].return_mask == mask);
    }
}

static void check_equality_literals(void)
{
    for (unsigned n = 0; n <= 255; ++n) {
        uint8_t raw[258] = {255, n};
        uint8_t tag;
        RsSpan literal;
        Reader r = {{raw, n + 2}, 0};
        if (n < 127) {
            CHECK(!rs_equality_field(&r, &tag, NULL));
            raw[0] = 128 + n;
        }
        const size_t header = n < 127 ? 1 : 2;
        raw[header + n] = 0xf0;
        r = (Reader){{raw, header + n + 1}, 0};
        CHECK(rs_equality_field(&r, &tag, &literal));
        CHECK(literal.data == raw + header && literal.len == n);
        CHECK(r.pos == header + n);
        r = (Reader){{raw, header + n - 1}, 0};
        CHECK(!rs_equality_field(&r, &tag, NULL));
    }
}

static void check_fields(void)
{
    for (unsigned tag = 0; tag < 256; ++tag) {
        uint8_t raw[257] = {tag, 127};
        Reader r = {{raw, sizeof(raw)}, 0};
        uint8_t t, width, count;
        RsSpan literal;
        CHECK(rs_equality_field(&r, &t, &literal));
        CHECK(t == tag && r.pos == (tag < 128 ? 1 : tag == 255 ? 129 : tag - 127));
        r.pos = 0;
        CHECK(rs_hash_fields(&r, &width, &count));
        CHECK(width == tag % 32 + 1 && count == (tag < 32 ? 127 : tag >> 5));
    }
    const uint8_t data[] = {0x8f, 0, 5, 0x90, 0, 2, 0, 0, 0x15, 4, 0, 0, 0, 1};
    Reader r = {{data, sizeof(data)}, 0};
    RsSlice field;
    CHECK(rs_slice_fields(&r, RS_SLICE_SHORT, &field) && field.program && field.length == 5);
    CHECK(!rs_slice_fields(&r, RS_SLICE_SHORT, &field));
    CHECK(rs_slice_fields(&r, RS_SLICE_INDEXED, &field) && field.indexed &&
          field.program && field.start == 5 && field.length == 260);
    CHECK(!rs_slice_fields(&r, RS_SLICE_SCALAR, &field));
    CHECK(!rs_slice_fields(&r, RS_SLICE_SHORT, &field));
}

static void check_default_slots(void)
{
    static uint8_t arena[RS_DEQUE_BYTES];
    uint16_t lengths[RS_STACK_LIMIT];
    Deques d = {.count = 1, .arena = arena, .default_lengths = lengths};
    d.banks[0] = (DequeBank){.capacity = RS_STACK_LIMIT, .width = RS_VALUE_BYTES,
                            .stride = RS_VALUE_BYTES, .first = RS_STACK_LIMIT - 1};
    Machine m = {.deques = &d};
    uint8_t bytes[RS_VALUE_BYTES] = {0x71};
    for (unsigned i = 0; i < RS_STACK_LIMIT; ++i) {
        size_t length = i % (RS_VALUE_BYTES + 1);
        CHECK(rs_write_value(&m, RS_REGISTERS, (RsSpan){bytes, length}));
    }
    CHECK(!rs_write_value(&m, RS_REGISTERS, (RsSpan){NULL, 0}));
    for (unsigned i = 0; i < RS_STACK_LIMIT; ++i) {
        RsSpan value;
        CHECK(rs_deque_peek(&d, 0, RS_STACK_LIMIT - i - 1, &value));
        CHECK(value.len == i % (RS_VALUE_BYTES + 1));
        CHECK(!value.len || !memcmp(bytes, value.data, value.len));
    }
}

int main(void)
{
    check_directory();
    check_default_slots();
    check_fields();
    check_equality_literals();
    const uint64_t max = UINT64_MAX;
    RsProduct value = rs_accumulate((RsProduct){1, max - 1}, max, max);
    CHECK(value.low == max && value.high == max);
    value = rs_accumulate((RsProduct){max, 1}, max, max);
    CHECK(value.low == max - 2 && value.high == 3);
    value = rs_accumulate((RsProduct){0, 0}, max, 1);
    CHECK(value.low == 0 && value.high == 1);

    uint8_t x[RS_VALUE_BYTES + 1], y[RS_VALUE_BYTES + 3];
    for (unsigned i = 0; i < RS_VALUE_BYTES; ++i) {
        x[i + 1] = (uint8_t)(i * 23);
        y[i + 3] = (uint8_t)(i * 51 + 7);
    }
    for (unsigned mode = 0; mode < 6; ++mode) {
        for (unsigned broadcast = 0; broadcast <= 1; ++broadcast) {
            uint32_t expected = 0;
            const uint8_t *right = broadcast ? NULL : y + 3;
            for (size_t n = 0; n <= RS_VALUE_BYTES; ++n) {
                if (n) {
                    int a = x[n], b = broadcast ? 177 : y[n + 2];
                    uint32_t d = (uint32_t)abs(a - b);
                    switch (mode) {
                    case 0: expected += d; break;
                    case 1: expected += a != b; break;
                    case 2: expected += d * d; break;
                    case 3: if (d > expected) expected = d; break;
                    case 4: expected += (uint32_t)(a * b); break;
                    case 5:
                        for (unsigned bits = (unsigned)(a ^ b); bits; bits &= bits - 1)
                            ++expected;
                        break;
                    }
                }
                CHECK(rs_reduce(mode, (RsSpan){x + 1, n}, right, 177) == expected);
            }
        }
    }
    /* A broadcast reuses its 16-byte block even with a nonempty tail. */
    for (unsigned pivot = 0; pivot <= 255; ++pivot) {
        memset(y, pivot, sizeof(y));
        RsSpan lhs = {x + 1, RS_VALUE_BYTES - 1};
        CHECK(rs_reduce(0, lhs, NULL, pivot) == rs_reduce(0, lhs, y, 0));
    }
    const uint32_t maxima[] = {132600, 520, 33813000, 255, 33813000, 4160};
    for (unsigned mode = 0; mode < 6; ++mode) {
        memset(x, mode == 4 ? 255 : 0, sizeof(x));
        memset(y, 255, sizeof(y));
        CHECK(rs_reduce(mode, (RsSpan){x + 1, RS_VALUE_BYTES}, NULL, 255) == maxima[mode]);
        CHECK(rs_reduce(mode, (RsSpan){x + 1, RS_VALUE_BYTES}, y + 3, 0) == maxima[mode]);
    }
    return 0;
}

// SPDX-License-Identifier: BSD-3-Clause
#include "codec.h"

#include <assert.h>
#include <stdio.h>

static uint8_t wire[65536], output[65536];
static size_t cursor;

static void start(void)
{
    memset(wire, 0, sizeof(wire));
    cursor = 0;
}

static void put(unsigned value, unsigned width)
{
    assert(cursor + width <= 8 * sizeof(wire));
    while (width) {
        --width;
        wire[cursor / 8] |= ((value >> width) & 1U) << (7 - cursor % 8);
        ++cursor;
    }
}

static void literal(unsigned byte)
{
    put(2, 2);
    put(byte, 8);
}

static void join(void) { put(3, 2); }

static void reference(unsigned index, unsigned count)
{
    unsigned width = 0;
    while ((1U << width) < count) ++width;
    put(0, 1);
    put(index, width);
}

static bool decode(size_t length)
{
    return rs_transport_decode(wire, (cursor + 7) / 8, output, length);
}

static void syntax(void)
{
    start();
    reference(0, 0);
    assert(!decode(1));
    start();
    join();
    literal('a');
    assert(!decode(1));
    literal('b');
    reference(0, 1);
    assert(decode(4) && !memcmp(output, "abab", 4));
    assert(!decode(0) && !decode(3) && !decode(5));
    assert(!rs_transport_decode(wire, 2, output, 4)); // truncated literal
    assert(!rs_transport_decode(wire, 4, output, 4)); // trailing zero byte
    put(1, 1);
    assert(!decode(4)); // nonzero padding

    start();
    for (unsigned i = 0; i < 3; ++i) {
        join();
        literal('a');
        literal('b');
    }
    reference(3, 3); // spare code at a non-power-of-two table size
    assert(!decode(8));
}

static void limits(void)
{
    start();
    for (unsigned i = 0; i < RS_TRANSPORT_MAX_HEIGHT; ++i) join();
    for (unsigned i = 0; i <= RS_TRANSPORT_MAX_HEIGHT; ++i) literal(0);
    assert(decode(RS_TRANSPORT_MAX_HEIGHT + 1));
    join();
    reference(RS_TRANSPORT_MAX_HEIGHT - 1, RS_TRANSPORT_MAX_HEIGHT);
    literal(0);
    assert(!decode(2 * RS_TRANSPORT_MAX_HEIGHT + 3)); // shallow syntax, tall expansion

    start();
    for (unsigned i = 0; i <= RS_TRANSPORT_MAX_HEIGHT; ++i) join();
    for (unsigned i = 0; i <= RS_TRANSPORT_MAX_HEIGHT + 1; ++i) literal(0);
    assert(!decode(RS_TRANSPORT_MAX_HEIGHT + 2));

    start();
    for (unsigned i = 0; i < RS_TRANSPORT_MAX_RULES; ++i) {
        join();
        literal('x');
        literal('y');
    }
    reference(RS_TRANSPORT_MAX_RULES - 1, RS_TRANSPORT_MAX_RULES);
    assert(decode(2 * RS_TRANSPORT_MAX_RULES + 2));
    join();
    literal(0);
    literal(0);
    assert(!decode(2 * RS_TRANSPORT_MAX_RULES + 4));
    assert(!decode(RS_TRANSPORT_MAX_OUTPUT + 1U));
}

int main(void)
{
    syntax();
    limits();
    puts("Grammar wire, copy, height and rule limits passed.");
}

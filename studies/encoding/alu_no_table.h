// SPDX-License-Identifier: BSD-3-Clause
// Arithmetic inverse of alu.py's group_table(). Inputs are five-bit indices.
#ifndef STUDIES_ALU_NO_TABLE_H
#define STUDIES_ALU_NO_TABLE_H

#include <stdint.h>

static inline unsigned smaller(unsigned a, unsigned b)
{
    return a < b ? a : b;
}

// Count earlier holes in the 32 x 32 grid, before the generator fills
// them in operation order. Only called for cells outside the local pairs.
static inline unsigned hole_index(unsigned row, unsigned col)
{
    unsigned a = row & 3;
    if (row < 4) {
        // Each word row starts with two sets of 8-a assigned cells.
        return a * (15 + a) + col - smaller(col / 8, 2) * (8 - a);
    }
    if (row < 8) {
        // 76 preceding holes. Four commutative operations, 4-a cells each.
        return 76 + a * (14 + 2 * a) + col - smaller(col / 4, 4) * (4 - a);
    }
    if (row < 11) {
        // 164 preceding holes. Boolean groups stop at 2, so column 3
        // is already outside its block of assigned cells.
        return 164 + a * (25 + a) + col - smaller((col + 1) / 4, 2) * (3 - a);
    }
    return 32 * row + col - 104;
}

static inline unsigned high_group(unsigned index, unsigned n)
{
    // Byte operations include zero selectors in groups 4 and 5.
    // All other nonlocal groups are memory selectors in groups 8..15.
    return n == 8 ? 8 + index : 4 + index + 2 * (index >= 2);
}

static inline unsigned sorted_groups(unsigned rank, unsigned n, unsigned local)
{
    if (rank < local * n) {
        return ((rank / n) << 4) | high_group(rank % n, n);
    }

    // The remaining pairs are the upper triangle, including its diagonal.
    // From the end, row lengths are 1, 2, ... n. At most ten rows.
    unsigned z = n * (n + 1) / 2 - 1 - (rank - local * n);
    // Count triangular boundaries at 1, 3, 6, ..., 45 up through z.
    unsigned k = __builtin_popcountll(UINT64_C(0x20101020844a) << (63 - z));
    unsigned a = n - 1 - k;
    unsigned b = n - 1 - (z - k * (k + 1) / 2);
    return (high_group(a, n) << 4) | high_group(b, n);
}

static unsigned remaining_group(unsigned row, unsigned col)
{
    unsigned mode, a, b;
    unsigned rank = hole_index(row, col);
    if (rank < 392) {
        // Two pairs of word operations, each with 68 sorted and 128
        // ordered nonlocal group pairs.
        mode = (rank / 196) * 2;
        rank %= 196;
        if (rank < 68) return (mode << 8) | sorted_groups(rank, 8, 4);
        rank -= 68;
        if (rank < 32) {
            a = rank / 8;
            b = 8 + rank % 8;
        } else {
            rank -= 32;
            a = 8 + rank / 12;
            b = rank % 12;
            if (b >= 4) b += 4;
        }
        return ((mode + 1) << 8) | (a << 4) | b;
    }
    if (rank < 772) {
        rank -= 392;
        return ((4 + rank / 95) << 8) | sorted_groups(rank % 95, 10, 4);
    }
    if (rank < 892) {
        rank -= 772;
        return ((8 + rank / 60) << 8) | sorted_groups(rank % 60, 8, 3);
    }
    return UINT16_MAX;
}

static inline __attribute__((always_inline)) unsigned calculated_group(unsigned row, unsigned col)
{
    unsigned a = row & 3, b = col & 3;
    unsigned mode = (row / 4) * 4 + col / 4;
    // SUB and LT allow either order. Only groups 0..2 occur in boolean
    // local pairs. Every other unused local position was filled later.
    if (col < 16 && (mode < 8 || (mode < 10 && b < 3)) &&
        (a <= b || mode == 1 || mode == 3)) {
        return (mode << 8) | (a << 4) | b;
    }

    return remaining_group(row, col);
}

#endif

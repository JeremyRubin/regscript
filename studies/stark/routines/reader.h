// SPDX-License-Identifier: BSD-3-Clause
#ifndef REGSCRIPT_STARK_ROUTINES_READER_H
#define REGSCRIPT_STARK_ROUTINES_READER_H

#include "register_script.h"

#include <stdlib.h>
#include <string.h>

enum { RS_ROUTINE_LIMIT = 255, RS_ROUTINE_ARENA_LIMIT = 4000000 };

typedef struct {
    void *user;
    bool (*debit)(void *, size_t);
    bool (*scan)(void *, RsSpan body);
    bool (*invoke)(void *, RsSpan body, unsigned iteration, const RsSpan *args, unsigned arity,
                   RsSpan *results, unsigned result_count);
} RsRoutineHost;

typedef enum { RS_ROUTINE_INVALID, RS_ROUTINE_OK, RS_ROUTINE_ALLOCATION } RsRoutineStatus;

typedef struct {
    RsSpan body;
    unsigned arity, result_count, first_predictor;
} RsRoutineDef;

// End offsets grow up from the start of the allocation. Immutable value
// bytes grow down from the end. Rewinding the two counters drops a scope.
typedef struct {
    uint8_t *arena;
    uint32_t capacity, count, used;
} RsRoutineTape;

static inline bool rs_routine_take(RsSpan *source, size_t n, RsSpan *value)
{
    if (n > source->len) return false;
    *value = (RsSpan){source->data, n};
    source->data += n;
    source->len -= n;
    return true;
}

static inline bool rs_routine_uint(RsSpan *source, uint32_t *out)
{
    uint32_t v = 0;
    for (unsigned shift = 0; shift <= 28 && source->len; shift += 7) {
        const uint32_t b = *source->data++;
        --source->len;
        if (shift == 28 && b > 15) break;
        v |= (b & 127) << shift;
        if (b < 128) {
            if (shift && !b) break;
            *out = v;
            return true;
        }
    }
    return false;
}

static inline RsSpan rs_routine_ref(const RsRoutineTape *tape, uint32_t distance)
{
    const uint32_t index = tape->count - distance;
    const uint32_t *ends = (const uint32_t *)tape->arena;
    const uint32_t end = ends[index];
    const uint32_t begin = index ? ends[index - 1] : 0;
    return (RsSpan){tape->arena + tape->capacity - end, end - begin};
}

static inline bool rs_routine_append(const RsRoutineHost *host, RsRoutineTape *tape, RsSpan value)
{
    const size_t occupied = tape->used + sizeof(uint32_t) * tape->count;
    if (value.len > RS_VALUE_BYTES || (value.len && !value.data) ||
        sizeof(uint32_t) + value.len > tape->capacity - occupied ||
        !host->debit(host->user, (value.len + 7) / 8)) return false;
    tape->used += (uint32_t)value.len;
    if (value.len) memcpy(tape->arena + tape->capacity - tape->used, value.data, value.len);
    ((uint32_t *)tape->arena)[tape->count++] = tape->used;
    return true;
}

static inline bool rs_routine_call(const RsRoutineHost *host, const RsRoutineDef *def, unsigned iteration,
                                   uint32_t *predictors, RsRoutineTape *tape, RsSpan *code)
{
    RsSpan args[RS_REGISTERS], results[RS_REGISTERS];
    for (unsigned i = 0; i < def->arity; ++i) {
        uint32_t u;
        if (!rs_routine_uint(code, &u)) return false;
        if (!u) {
            uint32_t size;
            if (!rs_routine_uint(code, &size) || size > RS_VALUE_BYTES ||
                !rs_routine_take(code, size, &args[i])) return false;
        } else {
            const uint32_t zigzag = u - 1;
            const int64_t delta = (zigzag & 1) ? -1 - (int64_t)(zigzag >> 1) : (int64_t)(zigzag >> 1);
            const int64_t distance = (int64_t)predictors[i] + delta;
            if (distance < 1 || distance > tape->count) return false;
            predictors[i] = (uint32_t)distance;
            args[i] = rs_routine_ref(tape, (uint32_t)distance);
        }
        if (!host->debit(host->user, (args[i].len + 7) / 8)) return false;
    }
    if (!host->invoke(host->user, def->body, iteration, args, def->arity, results, def->result_count)) return false;
    for (unsigned i = 0; i < def->result_count; ++i) {
        if (!rs_routine_append(host, tape, results[i])) return false;
    }
    return true;
}

static inline bool rs_routine_schedule(const RsRoutineHost *host, const RsRoutineDef *defs,
                                       uint32_t ndefs, size_t nslots, RsRoutineTape *tape, RsSpan code)
{
    uint32_t predictors[RS_ROUTINE_LIMIT * RS_REGISTERS];
    uint32_t visits = 0, ordinal = 0, prefix_count = 0, prefix_used = 0;
    RsSpan loop = {0};
    bool reset = true;
    for (;;) {
        if (reset) {
            const size_t bytes = nslots * sizeof(*predictors);
            if (!host->debit(host->user, (bytes + 7) / 8)) return false;
            memset(predictors, 0, bytes);
            reset = false;
        }
        if (!code.len) {
            if (!visits || ++ordinal == visits) return true;
            tape->count = prefix_count;
            tape->used = prefix_used;
            code = loop;
            reset = true;
            continue;
        }
        uint32_t token;
        if (!host->debit(host->user, 1) || !rs_routine_uint(&code, &token)) return false;
        if (token >= 2) {
            if (token - 2 >= ndefs) return false;
            const RsRoutineDef *def = &defs[token - 2];
            if (!rs_routine_call(host, def, visits ? ordinal : 256,
                                 predictors + def->first_predictor, tape, &code)) return false;
        } else if (token == 1) {
            if (!visits || !host->debit(host->user, visits)) return false;
            uint32_t selected = 0;
            for (uint32_t i = 0; i < visits; ++i) {
                uint32_t distance;
                if (!rs_routine_uint(&code, &distance) || !distance || distance > tape->count) return false;
                if (i == ordinal) selected = distance;
            }
            if (!rs_routine_append(host, tape, rs_routine_ref(tape, selected))) return false;
        } else {
            if (visits || !rs_routine_uint(&code, &visits) || !visits || visits > 256 || !code.len) return false;
            prefix_count = tape->count;
            prefix_used = tape->used;
            loop = code;
            reset = true;
        }
    }
}

static inline RsRoutineStatus rs_routines_run(const RsRoutineHost *host, RsSpan program,
                                            size_t arena_capacity)
{
    if (!host || !host->debit || !host->scan || !host->invoke || !program.data ||
        program.len > RS_ROUTINE_ARENA_LIMIT || arena_capacity > RS_ROUTINE_ARENA_LIMIT) return RS_ROUTINE_INVALID;
    uint32_t ndefs;
    if (!rs_routine_uint(&program, &ndefs) || !ndefs || ndefs > RS_ROUTINE_LIMIT) return RS_ROUTINE_INVALID;
    RsRoutineDef defs[RS_ROUTINE_LIMIT];
    unsigned nslots = 0;
    for (uint32_t i = 0; i < ndefs; ++i) {
        RsSpan signature;
        uint32_t size;
        if (!host->debit(host->user, 1) || !rs_routine_take(&program, 2, &signature) ||
            !rs_routine_uint(&program, &size) || !size ||
            !rs_routine_take(&program, size, &defs[i].body)) return RS_ROUTINE_INVALID;
        defs[i].arity = signature.data[0];
        defs[i].result_count = signature.data[1];
        if (defs[i].arity + defs[i].result_count > RS_REGISTERS ||
            !host->scan(host->user, defs[i].body)) return RS_ROUTINE_INVALID;
        defs[i].first_predictor = nslots;
        nslots += defs[i].arity;
    }
    RsRoutineTape tape = {.capacity = (uint32_t)arena_capacity};
    tape.arena = malloc(arena_capacity ? arena_capacity : 1);
    if (!tape.arena) return RS_ROUTINE_ALLOCATION;
    const bool valid = rs_routine_schedule(host, defs, ndefs, nslots, &tape, program);
    free(tape.arena);
    return valid ? RS_ROUTINE_OK : RS_ROUTINE_INVALID;
}

#endif

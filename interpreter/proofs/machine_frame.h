#ifndef REGSCRIPT_PROOFS_MACHINE_FRAME_H
#define REGSCRIPT_PROOFS_MACHINE_FRAME_H

#include "../internal.h"

#include <assert.h>
#include <stddef.h>

extern size_t nondet_frame_offset(void);

typedef struct {
    const Machine *machine;
    size_t offset;
    unsigned char before;
} MachineFrame;

#define FRAME_FIELD(frame, field) \
    ((frame).offset >= offsetof(Machine, field) && \
     (frame).offset < offsetof(Machine, field) + sizeof((frame).machine->field))

/* The handler checks the two counters directly. One arbitrary byte
   witnesses preservation of all remaining fields between helper calls. */
static MachineFrame observe_machine(const Machine *machine)
{
    MachineFrame frame = {.machine = machine, .offset = nondet_frame_offset()};
    __CPROVER_assume(frame.offset < sizeof(*machine));
    __CPROVER_assume(!FRAME_FIELD(frame, result.spent) && !FRAME_FIELD(frame, result.remaining));
    frame.before = ((const unsigned char *)machine)[frame.offset];
    return frame;
}

static void check_machine(MachineFrame frame)
{
    assert(((const unsigned char *)frame.machine)[frame.offset] == frame.before);
}

#endif

/* SPDX-License-Identifier: BSD-3-Clause */
#ifndef REGSCRIPT_P2_STREAM_H
#define REGSCRIPT_P2_STREAM_H

#include "register_script.h"
#include "cursor.h"

typedef bool (*Authorize)(void *user, size_t size, RsSpan control, RsSpan annex);

typedef struct { size_t start, len; } Code;
typedef struct {
    P2Cursor *cursor;
    RsSpan body, control, annex;
    Authorize authorize;
    uint8_t scratch[RS_VALUE_BYTES];
    uint8_t curve[1 + 6 * 66];
} P2Program;

/* For code, base is absolute and bytes.data is always null. Witness
 * readers keep an ordinary span and leave pages null. */
typedef struct { RsSpan bytes; size_t pos; P2Program *pages; size_t base; } Reader;

#endif

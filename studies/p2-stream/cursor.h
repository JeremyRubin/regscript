/* SPDX-License-Identifier: BSD-3-Clause */
#ifndef REGSCRIPT_P2_CURSOR_H
#define REGSCRIPT_P2_CURSOR_H

#include "z16.h"

typedef struct P2Cursor P2Cursor;

/* One consumer. Keep the encoded body (after the selector) immutable
 * through finish. The caller checks physical witness and expansion limits.
 * The optional visitor runs on the decoder thread and must not reenter
 * this cursor. Each page pointer is borrowed only for that callback. */
P2Cursor *p2_open(const uint8_t *body, size_t body_size, size_t size,
                  Z16Page visit, void *arg);

/* Copy in increasing byte order. A zero-length read touches no pages.
 * An overwritten source or invalid range poisons the whole pass. Treat
 * all bytes as provisional until finish, including after a partial read. */
bool p2_read(P2Cursor *cursor, size_t off, uint8_t *dest, size_t n);

/* Always call once after a successful open. Decode the unread tail, join
 * the worker and release the cursor. Success covers all reads and matches. */
bool p2_finish(P2Cursor *cursor);

#endif

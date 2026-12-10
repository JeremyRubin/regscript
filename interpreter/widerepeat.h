#ifndef REGISTER_SCRIPT_WIDEREPEAT_H
#define REGISTER_SCRIPT_WIDEREPEAT_H

#include "internal.h"

static inline uint32_t rs_widerepeat_length(uint8_t low, uint8_t middle, uint8_t high)
{
    return (uint32_t)low + 256u * (uint32_t)middle + 65536u * (uint32_t)high;
}

static inline bool rs_widerepeat_fits(uint32_t length, uint64_t remaining)
{
    return length >= 256u && length <= remaining;
}

static inline bool rs_read_widerepeat(Reader *reader, uint32_t *length)
{
    RsSpan bytes;
    if (!rs_take(reader, 3, &bytes)) return false;
    *length = rs_widerepeat_length(bytes.data[0], bytes.data[1], bytes.data[2]);
    return rs_widerepeat_fits(*length, reader->bytes.len - reader->pos);
}

#endif

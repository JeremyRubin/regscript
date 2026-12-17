#include <lean/lean.h>
#include "../../p2mr-program-compression/z16.h"

/* Lean has checked the tagged length, witness expansion and resident
 * cutoff. Empty output reports rejection, since D must be positive. */
lean_obj_res regscript_zstd_block(b_lean_obj_arg item, size_t size)
{
    size_t length = lean_sarray_size(item);
    if (length > 1 && size && size <= 131072) {
        Z16Workspace work;
        lean_object *out = lean_alloc_sarray(1, size, size);
        if (z16_decode(&work, lean_sarray_cptr(item) + 1, length - 1,
                       lean_sarray_cptr(out), size))
            return out;
        lean_dec(out);
    }
    return lean_alloc_sarray(1, 0, 0);
}

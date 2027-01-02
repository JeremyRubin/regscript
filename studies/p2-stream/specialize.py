"""Adapt a private copy of the release reader to a fallible page cursor."""

from pathlib import Path
import sys

SOURCE = Path(__file__).resolve().parents[2] / "interpreter"


def replace(text, old, new):
    if text.count(old) != 1:
        raise ValueError(f"expected exactly one integration point for {old!r}")
    return text.replace(old, new)


def specialize(name):
    c = (SOURCE / name).read_text()
    if name == "internal.h":
        c = replace(c, "typedef struct { RsSpan bytes; size_t pos; } Reader;",
                    '#include "stream.h"')
        c = replace(c, "RsSpan body;", "Code body;")
        c = replace(c, "const uint8_t *program_start;", "P2Program *pages;")
        start = c.index("/* Resident program reader.")
        end = c.index("typedef enum { INVALID,", start)
        return c[:start] + '#include "reader.h"\n' + c[end:]
    if name == "memory.c":
        start = c.index("/* BEGIN Lean: rs_take */")
        end = c.index("/* BEGIN Lean: rs_uleb32 */")
        return c[:start] + c[end:]
    if name == "packed.h":
        return replace(c, "rs_take(r, defs[i].body.len,", "rs_take_code(r, defs[i].body.len,")
    if name == "values.c":
        return replace(c, "return rs_write_value(m, dst, rs_program_range(m, spec.start, spec.length));",
                       """return spec.length <= RS_VALUE_BYTES &&
                p2_read(m->pages->cursor, spec.start, m->pages->scratch, spec.length) &&
                rs_write_value(m, dst, (RsSpan){m->pages->scratch, spec.length});""")
    if name == "extensions.c":
        return replace(c, "if (code == 1 && r->pos < r->bytes.len && rs_peek(r) < 0x80) "
                          "return rs_policy_op(m, r, P_MOVE, dst);",
                       """if (code == 1) {
        uint8_t selector;
        if (!rs_peek(r, &selector)) return false;
        if (selector < 0x80) return rs_policy_op(m, r, P_MOVE, dst);
    }""")
    if name == "policy.c":
        c = replace(c, "    size_t start = r->pos;\n", "")
        c = replace(c, "Reader operands = {{selectors, 2}, 0};",
                    "Reader operands = {.bytes = {selectors, 2}};")
        c = replace(c, "RsSpan descriptor = {rs_reader_at(r, start), 1 + fields.len};",
                    """m->pages->curve[0] = width;
    memcpy(m->pages->curve + 1, fields.data, fields.len);
    RsSpan descriptor = {m->pages->curve, 1 + fields.len};""")
        c = replace(c, "    case P_SIZE:\n        if (r->pos < r->bytes.len && rs_peek(r) == 0xf) {",
                    """    case P_SIZE: {
        uint8_t tag;
        if (!rs_peek(r, &tag)) return false;
        if (tag == 0xf) {""")
        return replace(c, "    case P_MOVE:\n        return rs_operand",
                       "    }\n    case P_MOVE:\n        return rs_operand")
    if name != "verify.c":
        return c

    c = replace(c, '#include "scan.h"', (SOURCE / "scan.h").read_text())
    # This reader checks pages directly as bytes arrive.
    c = replace(c, "    RsPageReads *pages = m->v->pages;\n", "")
    for more in ("false", "true"):
        c = replace(c, f"if (pages && !rs_page_read(m, &s.reader, {more})) return false;", "")
    c = c[:c.index("/* BEGIN Lean: rs_reserve_transaction */")]
    c = replace(c, "if (rs_peek(r) != 255) {", """uint8_t tag;
    if (!rs_peek(r, &tag)) return INVALID;
    if (tag != 255) {""")
    c = replace(c, "uint8_t header = rs_next(r);", """uint8_t header;
    if (!rs_byte(r, &header)) return INVALID;""")
    c = replace(c, "start_walk(WalkState *s, RsSpan program)",
                "start_walk(WalkState *s, Machine *m, Code program)")
    for arg in ("def->body", "main", "program"):
        c = replace(c, f"start_walk(&s, {arg})", f"start_walk(&s, m, {arg})")
    for arg in ("program", "def->body"):
        c = replace(c, "(Reader){" + arg + ", 0}", f"rs_code_reader(m, {arg})")
    c = replace(c, "def->body.data >= rs_reader_at(r, 0)", "def->body.start >= r->base")
    c = replace(c, "walk(Machine *m, RsSpan program,", "walk(Machine *m, Code program,")
    c = replace(c, "run_deque_main(Machine *m, RsSpan main)", "run_deque_main(Machine *m, Code main)")
    c = replace(c, "run_deque_program(Machine *m, RsSpan program)",
                "run_deque_program(Machine *m, Code program)")
    c = replace(c, "Reader reader = {program, 0};", "Reader reader = rs_code_reader(m, program);")
    c = replace(c, "RsSpan main;", "Code main;")
    c = replace(c, "rs_take(&reader, program.len", "rs_take_code(&reader, program.len")
    c = replace(c, "defs[i].body.data == defs[i - 1].body.data",
                "defs[i].body.start == defs[i - 1].body.start")
    # A success marker can end either part of structural scanning early.
    for status in ("routine", "status"):
        c = replace(c, f"if ({status} != COMPLETE) return {status} == SUCCESS_MARKER;",
                    f"if ({status} != COMPLETE) return {status} == SUCCESS_MARKER && authorize(m, false);")
    clear = "    memset(m->w->length, 0, RS_REGISTERS"
    return replace(c, clear, "    if (!authorize(m, true)) return false;\n" + clear)


if __name__ == "__main__":
    output = Path(sys.argv[1])
    (output / "generated").mkdir(parents=True, exist_ok=True)
    for name in ("internal.h", "register_script.h", "packed.h", "policy.h", "generated/alu.inc", "workspace.c",
                 "memory.c", "policy.c", "hash.c", "values.c", "verify.c", "extensions.c", "sha256.h", "sha256.c"):
        (output / name).write_text(specialize(name))

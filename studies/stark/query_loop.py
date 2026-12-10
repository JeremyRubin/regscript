"""Recover a counted loop from the repeated Recursive Stwo query traces."""
from dataclasses import replace
from itertools import count

from stwo import (
    AUX, EMPTY, PAGE, STACK, STACK_LIMIT, DEFAULT_PAGE_BYTES, Page, RegisterCompiler,
    Step, Value, lift, optimize, unsigned_le, vector,
)
from compressed_vm import COMPRESSED_LEAF_VERSION, COPY_LEAF_VERSION
from inline_repeat import compact_size
from register_fips205 import emit
from register_vm import STACK_LEAF_VERSION, Op, PolicyOp, policy_op
from script_vm import encode_script_num


WIDE_REPEAT_LEAF_VERSION = 0xEA


def layout(steps):
    """Name local definitions and imported values by their first occurrence."""
    local = {}
    imports = {}
    instructions = []
    for step in steps:
        operands = []
        for value in step.inputs:
            if value.literal is not None:
                # Comparisons may bind an iteration to different committed
                # expected values. Other literals must match exactly.
                literal = None if step.op in ("equal", "num_equal") else value.literal
                key = ("literal", literal)
            elif value in local:
                key = ("local", local[value])
            else:
                key = ("import", imports.setdefault(value, len(imports)))
            operands.append((key, value.kind, value.limit if key != ("literal", None) else None))
        outputs = tuple((value.kind, value.limit) for value in step.outputs)
        instructions.append((step.op, step.param, tuple(operands), outputs))
        for value in step.outputs:
            local[value] = len(local)
    return instructions, tuple(imports)


def query_blocks(profile, steps):
    starts = {chunk: trace for trace, (chunk, offset, _, _) in
              zip(profile["hint_traces"], profile["hint_layout"], strict=True) if offset == 0}
    boundaries = [starts[chunk] for name, chunk, _ in profile["sections"] if name.startswith("query_")]
    if not 2 <= len(boundaries) <= 256 or boundaries != sorted(set(boundaries)):
        raise ValueError("profile has no consecutive query blocks")
    boundaries.append(profile["stage_trace_ends"][-1])
    if steps[-1].trace >= boundaries[-1]:
        raise ValueError("query loop would omit trailing instructions")
    prefix = [step for step in steps if step.trace < boundaries[0]]
    groups = [[step for step in steps if start <= step.trace < end]
              for start, end in zip(boundaries, boundaries[1:])]
    return prefix, groups


def match_queries(groups):
    """Require the same checks and value dependencies in every iteration."""
    layouts = [layout(group) for group in groups]
    if any(instructions != layouts[0][0] for instructions, _ in layouts[1:]):
        raise ValueError("query blocks have different operations or dependencies")

    columns = dict(zip(layouts[0][1], zip(*(imports for _, imports in layouts), strict=True), strict=True))
    fresh = count(-1, -1)
    body = []
    for steps in zip(*groups, strict=True):
        first = steps[0]
        inputs = list(first.inputs)
        for i, values in enumerate(zip(*(step.inputs for step in steps), strict=True)):
            if values[0].literal is None or all(v == values[0] for v in values):
                continue
            if first.op == "num_equal":
                numbers = [unsigned_le(value.literal) for value in values]
                limit = max(numbers)
                slot = Value(next(fresh), "num", limit)
                width = max(1, (limit.bit_length() + 8) // 8)
                data = tuple(encode_script_num(number).ljust(width, b"\0") for number in numbers)
            else:
                size = values[0].limit if all(value.limit == values[0].limit for value in values) else None
                slot = Value(next(fresh), "raw", size)
                data = tuple(value.literal for value in values)
            body.append(Step("loop_literal", (), (slot,), data, first.trace))
            inputs[i] = slot
        body.append(replace(first, inputs=tuple(inputs)))
    return body, columns


def retain_columns(compiler, columns):
    """Seal the prefix spills and materialize only iteration-dependent columns."""
    for reg in range(PAGE):
        compiler.evict(reg)
    compiler.seal()
    compiler.compact()
    imports = {}
    for slot, values in columns.items():
        if all(value == values[0] for value in values):
            page, offset, width = compiler.saved[values[0]]
            imports[slot] = (page, offset, width, False)
            continue

        width = max(1, (slot.limit.bit_length() + 8) // 8) if slot.kind == "num" else slot.limit
        if not width or len(values) * width > 256:
            raise ValueError("iteration-dependent values exceed one 256-byte column")
        for i, value in enumerate(values):
            page, offset, stored_width = compiler.saved[value]
            if stored_width != width:
                raise ValueError("iteration-dependent import has a different width")
            compiler.load_cell(AUX, page, offset, width)
            compiler.code.extend(vector(Op.JOIN, PAGE, PAGE if i else EMPTY, AUX))
        compiler.code.extend(policy_op(PolicyOp.MOVE, STACK, PAGE))
        page = Page()
        compiler.pages.append(page)
        if len(compiler.pages) >= STACK_LIMIT:
            raise ValueError("query imports exceed the RegScript stack limit")
        imports[slot] = (page, 0, width, True)
    return imports


def compile_query_loop(compiled, *, page_bytes=DEFAULT_PAGE_BYTES, read_loops=False,
                       wide_queries=True, minimum_repeat=2):
    """Emit matched query blocks as a loop or specialize their ordinals statically."""
    if wide_queries and STACK_LEAF_VERSION not in (
            WIDE_REPEAT_LEAF_VERSION, COMPRESSED_LEAF_VERSION, COPY_LEAF_VERSION):
        raise ValueError("wide query folding requires the experimental VM")
    if not 2 <= minimum_repeat <= 257:
        raise ValueError("minimum repeat count must be between 2 and 257")
    prefix, groups = query_blocks(compiled, optimize(lift(compiled)))
    body, columns = match_queries(groups)
    exported = {value for values in columns.values() for value in values}
    defined = {value for step in prefix for value in step.outputs}
    if not exported <= defined:
        raise ValueError("a query depends on another query")

    before = RegisterCompiler(prefix, page_bytes, exported=exported, read_loops=read_loops,
                              minimum_repeat=minimum_repeat)
    before.compile()
    imports = retain_columns(before, columns)

    def compile_body(ordinal):
        loop = RegisterCompiler(body, page_bytes, imports=imports, prefix_pages=before.pages,
                                read_loops=read_loops, minimum_repeat=minimum_repeat, query_ordinal=ordinal)
        loop.compile()
        loop.finish()
        return loop

    count = len(groups)
    wide = wide_queries and count >= minimum_repeat
    if wide:
        loop = compile_body(None)
        length = len(loop.code)
        if length <= 255:
            raise ValueError("query loop fits the ordinary REPEAT encoding")
        before.code.extend(emit(Op.REPEAT, 1, count - 1) + compact_size(length) + loop.code)
        bodies = [loop]
    else:
        bodies = [compile_body(ordinal) for ordinal in range(count)]
        for compiled_body in bodies:
            before.code.extend(compiled_body.code)
    before.finish()
    operations = before.operations + sum(compiled_body.operations for compiled_body in bodies)
    peak = max(before.peak, *(compiled_body.peak for compiled_body in bodies))
    short_loops = before.repeat_count + sum(compiled_body.repeat_count for compiled_body in bodies)
    loop_stats = {"iterations": count, "body_bytes": len(bodies[0].code)} if wide else None
    return bytes(before.code), operations, peak, loop_stats, short_loops

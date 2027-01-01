"""Outline straight-line extension-field arithmetic from the Stwo verifier profile."""
from itertools import groupby

from .compiler import Calls, share_results
from .field_words import call_operands, lower
from register_deque import BankOp, bank_op
from register_encoding import join_segments
from register_policy import word
from query_loop import match_queries, query_blocks
from stwo import (
    AUX, CACHED_PAGE, EMPTY, P, PRIME, STACK, STACK_LIMIT, TMP, PolicyOp, Step,
    encode_script_num, lift, optimize, policy_const, policy_op,
)


# Arithmetic lowerings use AUX and TMP as scratch and expect P in PRIME.
REGISTERS = (*range(AUX), CACHED_PAGE)
FIELD_OPS = {"add", "sub", "mul", "mod"}
PRIME_BYTES = encode_script_num(P)


def last_uses(steps, exports):
    last = {v: i for i, step in enumerate(steps) for v in step.inputs}
    last.update((v, len(steps)) for v in exports)
    return last


def operands(step):
    # The scalar lowering specializes the modulus in the instruction body.
    return step.inputs[:1] if step.op == "mod" else step.inputs


def field_routine(steps, outputs, *, banks, emit=lower):
    """Use local registers and immutable stack slots until this trace returns."""
    arguments = {}
    defined = set()
    for step in steps:
        for v in operands(step):
            if v not in defined and v.literal != PRIME_BYTES:
                arguments.setdefault(v, len(arguments))
        defined.update(step.outputs)
    if len(arguments) > AUX or len(arguments) + len(outputs) > PRIME:
        return None

    code = bytearray()
    registers = dict(arguments)
    saved = {}
    last = last_uses(steps, outputs)

    def available(needed):
        occupied = set(registers.values())
        for reg in REGISTERS:
            if reg not in occupied:
                return reg
        # Both operands must survive until the instruction has read them.
        # Evict a value whose final use is furthest away. Once spilled,
        # the immutable result is always available in the same stack slot.
        victim = max((v for v in registers if v not in needed), key=last.__getitem__)
        reg = registers.pop(victim)
        if victim not in saved:
            saved[victim] = len(saved)
            code.extend(join_segments(STACK, reg) if banks else policy_op(PolicyOp.MOVE, STACK, reg))
        return reg

    def reload(value, reg):
        depth = len(saved) - 1 - saved[value]
        if banks:
            code.extend(bank_op(BankOp.READ, 0, reg, depth) if depth < 64 else
                        bank_op(BankOp.READ, 0, reg, literal_age=depth))
            return
        selector = 0x10 + depth
        if depth > 15:
            code.extend(policy_const(TMP, word(depth, "big")))
            selector = TMP
        code.extend(policy_op(PolicyOp.PEEK, reg, selector))

    for i, step in enumerate(steps):
        inputs = operands(step)
        for v in inputs:
            if v.literal != PRIME_BYTES and v not in registers:
                reg = available(inputs)
                reload(v, reg)
                registers[v] = reg
        src = [PRIME if v.literal == PRIME_BYTES else registers[v] for v in inputs]
        for v in inputs:
            if last.get(v) == i:
                registers.pop(v, None)
        # All four eligible scalar operations allow the result to alias a
        # consumed input. An in-place reduction also avoids a redundant MOVE.
        inplace = step.op == "mod" and src[0] in REGISTERS and src[0] not in registers.values()
        reg = src[0] if inplace else available(inputs)
        code.extend(emit(step, src, [reg]))
        result, = step.outputs
        if last.get(result, -1) > i:
            registers[result] = reg

    # Both stacks are empty on entry. Stage all returns before assigning
    # any ABI destination, which may overlap another return's source.
    if len(saved) + len(outputs) > STACK_LIMIT:
        return None
    for v in outputs:
        reg = registers.get(v, AUX)
        if v not in registers:
            reload(v, reg)
        code.extend(bank_op(BankOp.PUSH, 1, reg) if banks else policy_op(PolicyOp.TOALT, 0, reg))
    for _ in saved:
        code.extend(bank_op(BankOp.POP, 0, TMP) if banks else policy_op(PolicyOp.TAKE, TMP, EMPTY))
    for i in reversed(range(len(outputs))):
        dst = len(arguments) + i
        code.extend(bank_op(BankOp.POP, 1, dst) if banks else policy_op(PolicyOp.FROMALT, dst))
    return Step("field_routine", tuple(arguments), tuple(outputs), (bytes(code),), steps[0].trace)


def outline(steps, exports, *, banks=False, emit=lower):
    last = last_uses(steps, exports)
    result = []
    for _, group in groupby(enumerate(steps), key=lambda t: t[1].trace):
        span = list(group)
        end = span[-1][0]
        trace = [step for _, step in span]
        ops = {s.op for s in trace}
        # Extension-field products mix multiplication and subtraction.
        # Component-wise arithmetic already compresses well as scalar calls.
        if {"mul", "sub"} <= ops <= FIELD_OPS:
            outputs = [v for step in trace for v in step.outputs if last.get(v, -1) > end]
            routine = field_routine(trace, outputs, banks=banks, emit=emit)
            if routine is not None:
                result.append(routine)
                continue
        result.extend(trace)
    return share_results(result)


def emit_region(builder, steps, exports=()):
    """Let scalar fusion see the uses in neighboring outlined calls."""
    last = last_uses(steps, exports)
    for outlined, group in groupby(enumerate(steps), key=lambda t: t[1].op == "field_routine"):
        if outlined:
            for _, step in group:
                body, = step.param
                builder.call(body, call_operands(step, step.inputs, builder.word_order), step.outputs)
        else:
            span = list(group)
            end = span[-1][0]
            scalar = [step for _, step in span]
            live = (v for step in scalar for v in step.outputs if last.get(v, -1) > end)
            builder.steps(scalar, live)


def compile_program(profile):
    prefix, queries = query_blocks(profile, optimize(lift(profile)))
    body, columns = match_queries(queries)
    prefix, aliases = outline(prefix, (v for values in columns.values() for v in values))
    columns = {slot: tuple(aliases.get(v, v) for v in values) for slot, values in columns.items()}
    body, _ = outline(body, ())
    builder = Calls()
    builder.call(policy_const(PRIME, word(P, builder.word_order)), (), ())
    emit_region(builder, prefix, (v for values in columns.values() for v in values))
    builder.repeat(len(queries), columns)
    emit_region(builder, body)
    return builder.serialize()

"""Recognize flat RegScript programs whose result stack can use one ring.

For every path through an eligible program, each stack group consumes all
pending results, all results have one statically known width, and execution
finishes with no pending results. Consequently a group of N results is the
last N writes in chronological order, even after the cursor wraps.
"""

from dataclasses import dataclass

from register_vm import (
    MAX_ITEM, MAX_SEGMENTS, RESERVED_TIMELOCK_MODES, SIGSITE_SAVE, STACK_DEST,
    STACK_ITEMS_BASE, TIMELOCK_MODES, Op, PolicyOp,
    VALUE_ARITY, _FIXED_OPERAND_BYTES, _POLICY_OPERAND_BYTES,
    _VECTOR_PREFIX_BYTES, _Reader, _scan_success,
)


@dataclass(frozen=True)
class HistoryLayout:
    width: int
    slots: int


def flat_history_layout(code):
    """Return fixed dimensions, or None when the specialization cannot apply.

    Use the ordinary flat-leaf success scan and instruction framing. A
    malformed instruction boundary raises the same ScriptFailure as the scan.
    The caller still performs every ordinary operand, witness and work check.
    """
    if _scan_success(code, 0, len(code)):
        return None
    width = 0

    def scan(start, end, pending):
        nonlocal width
        peak = pending
        drained = False
        reader = _Reader(code, start, end)
        while reader.pos < end:
            op, dst = divmod(reader.byte(), 16)
            output_width = None
            if op == Op.REPEAT:
                count = reader.byte() + 1
                body = reader.span(reader.byte())
                result = scan(*body, pending)
                if result is None:
                    return None
                after, body_peak, body_drained = result
                # Without a drain the body only appends. With a drain
                # repeat the same proof only from the same entry depth.
                if count > 1 and body_drained and after != pending:
                    return None
                pending += count * (after - pending)
                peak = max(peak, body_peak, pending)
                drained |= body_drained
            elif op == Op.POLICY:
                kind = reader.byte()
                if kind == PolicyOp.IF:
                    reader.byte()
                    yes, no = reader.branches()
                    a, b = scan(*yes, pending), scan(*no, pending)
                    if a is None or b is None or a[0] != b[0]:
                        return None
                    pending = a[0]
                    peak = max(peak, a[1], b[1])
                    drained |= a[2] or b[2]
                elif kind == PolicyOp.CONST:
                    reader.skip(reader.size())
                elif kind == PolicyOp.LOADCURVE:
                    field_width = reader.byte()
                    if field_width:
                        reader.skip(6 * field_width)
                    else:
                        reader.size()
                elif kind == PolicyOp.SIGSITE:
                    if reader.byte() == SIGSITE_SAVE and reader.byte() >= STACK_DEST:
                        return None
                elif (kind in VALUE_ARITY or kind in TIMELOCK_MODES or kind in RESERVED_TIMELOCK_MODES
                      or kind in (PolicyOp.ARG, PolicyOp.MOVE, PolicyOp.VERIFY, PolicyOp.PACK,
                                  PolicyOp.UNPACK, PolicyOp.LOAD32, PolicyOp.LOADCOMPACT,
                                  PolicyOp.PACKCOMPACT, PolicyOp.BIP340SCHNORR)):
                    reader.skip(_POLICY_OPERAND_BYTES[kind])
                else:
                    return None
            elif op == Op.VERIFY_EQUAL:
                if reader.byte() == 0xff:
                    reader.skip(reader.byte())
            elif op in _FIXED_OPERAND_BYTES:
                operands = reader.take(_FIXED_OPERAND_BYTES[op])
                if op == Op.PATH:
                    output_width = 1 + (operands[3] & 31)
                elif op == Op.READ:
                    output_width = operands[0]
            elif op in _VECTOR_PREFIX_BYTES:
                prefix = reader.take(_VECTOR_PREFIX_BYTES[op])
                if op == Op.CHAIN:
                    output_width = 1 + (prefix[3] & 31)
                elif op == Op.HASH:
                    output_width = prefix[0]
                for selector in reader.take(reader.byte()):
                    if STACK_ITEMS_BASE <= selector < STACK_ITEMS_BASE + MAX_SEGMENTS:
                        if pending != selector - STACK_ITEMS_BASE + 1:
                            return None
                        pending = 0
                        drained = True
            else:
                return None
            if dst == STACK_DEST:
                if not output_width or output_width > MAX_ITEM or width not in (0, output_width):
                    return None
                width = output_width
                pending += 1
                peak = max(peak, pending)
            if peak > 1000:
                return None
        return pending, peak, drained

    result = scan(0, len(code), 0)
    if result is None or result[0] != 0:
        return None
    return HistoryLayout(width, result[1])

"""Compile the frozen Recursive Stwo verifier into calls to RegScript routines."""
from argparse import ArgumentParser
from collections import Counter
from dataclasses import replace
from hashlib import sha256
from pathlib import Path
import sys

STUDY = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(STUDY))
from stwo import AUX, P, PRIME, lift, optimize, slice_bytes
from routines.field_words import call_operands, lower
from register_policy import word
from query_loop import match_queries, query_blocks
from replay import upstream_fixture
from register_vm import MAX_ITEM, STACK_DEST, PolicyOp, policy_const, policy_op
from script_vm import encode_script_num


def varuint(n):
    if not 0 <= n <= 0xffffffff:
        raise ValueError("operand exceeds uint32")
    result = bytearray()
    while n >= 128:
        result.append(128 | (n & 127))
        n >>= 7
    result.append(n)
    return result


class Calls:
    word_order = "big"
    lower = staticmethod(lower)
    slice_bytes = staticmethod(slice_bytes)

    def __init__(self):
        self.routines = {}
        self.code = bytearray()
        self.ids = {}
        self.outputs = 0
        self.previous = {}

    def define(self, value):
        if value in self.ids:
            raise ValueError("a result has more than one definition")
        self.ids[value] = self.outputs
        self.outputs += 1

    def call(self, code, inputs, outputs):
        if not code or len(inputs) + len(outputs) > STACK_DEST:
            raise ValueError("invalid routine body or register signature")
        routine = (len(inputs), len(outputs), bytes(code))
        index = self.routines.setdefault(routine, len(self.routines))
        if index >= 255:
            raise ValueError("more than 255 distinct routines")
        self.code.extend(varuint(2 + index))
        for position, value in enumerate(inputs):
            literal = value if isinstance(value, bytes) else value.literal
            if literal is not None:
                if len(literal) > MAX_ITEM:
                    raise ValueError("oversize literal")
                self.code.extend(varuint(0))
                self.code.extend(varuint(len(literal)))
                self.code.extend(literal)
            else:
                distance = self.outputs - self.ids[value]
                key = (index, position)
                delta = distance - self.previous.get(key, 0)
                self.previous[key] = distance
                self.code.extend(varuint(1 + (2 * delta if delta >= 0 else -2 * delta - 1)))
        for value in outputs:
            self.define(value)

    def literal_column(self, step):
        values = step.param
        if step.outputs[0].kind == "num":
            values = tuple(word(int.from_bytes(value, "little"), self.word_order) for value in values)
        width = len(values[0])
        if 0 < width <= 255 and width * len(values) <= MAX_ITEM and all(len(v) == width for v in values):
            # Put the table in the call's literal operand so distinct tables
            # share one ordinary indexed SLICE routine.
            code = self.slice_bytes(1, 0, 0, width, indexed=True)
            self.call(code, (b"".join(values),), step.outputs)
        else:
            self.call(self.lower(replace(step, param=values), [], [0]), (), step.outputs)

    def steps(self, steps, exports=()):
        uses = Counter(value for step in steps for value in step.inputs)
        uses.update(exports)
        prime = encode_script_num(P)
        i = 0
        while i < len(steps):
            step = steps[i]
            i += 1
            if step.op == "loop_literal":
                self.literal_column(step)
                continue
            # The reduction's literal modulus selects its instruction body
            # at compile time. Only the dividend is a runtime argument.
            inputs = step.inputs[:1] if step.op == "mod" else step.inputs
            if (step.op == "add" and step.inputs[1].literal == prime and i < len(steps)
                    and steps[i].op == "sub" and steps[i].inputs[0] == step.outputs[0]
                    and uses[step.outputs[0]] == 1):
                # Keep x + P in the destination register until SUB consumes
                # it. The prime already lives in r14 for the reduction.
                inputs = (step.inputs[0], steps[i].inputs[1])
                step = steps[i]
                i += 1
                code = policy_op(PolicyOp.ADD, 2, 0, PRIME) + self.lower(step, [2, 1], [2])
            else:
                arity = len(inputs)
                end = arity + len(step.outputs)
                if end > AUX:
                    raise ValueError("routine arguments or results overlap scratch registers")
                code = self.lower(step, list(range(arity)), list(range(arity, end)))
            inputs = call_operands(step, inputs, self.word_order)
            if step.op in ("add", "sub", "mul") and i < len(steps):
                reduction = steps[i]
                result, = step.outputs
                if reduction.op == "mod" and reduction.inputs[0] == result and uses[result] == 1:
                    dest = len(inputs)
                    code += self.lower(reduction, [dest], [dest])
                    step = reduction
                    i += 1
            self.call(code, inputs, step.outputs)

    def repeat(self, count, columns):
        if not 1 <= count <= 256:
            raise ValueError("query loop needs 1 to 256 visits")
        # The lifted first query supplies the slot names. A changing column
        # shadows its first prefix value within the loop, while the other
        # columns must still capture their values from the prefix.
        prefix_ids = self.ids.copy()
        self.code.append(0)
        self.code.extend(varuint(count))
        self.previous.clear()
        for slot, values in columns.items():
            if len(values) != count or any(value not in prefix_ids for value in values):
                raise ValueError("query imports must name one prefix result per iteration")
            if all(value == values[0] for value in values):
                self.ids[slot] = prefix_ids[values[0]]
            else:
                self.code.append(1)
                for value in values:
                    self.code.extend(varuint(self.outputs - prefix_ids[value]))
                self.ids[slot] = self.outputs
                self.outputs += 1

    def serialize(self):
        wire = varuint(len(self.routines))
        for arity, returns, code in self.routines:
            wire.extend((arity, returns))
            wire.extend(varuint(len(code)))
            wire.extend(code)
        wire.extend(self.code)
        return bytes(wire)


def share_results(steps):
    """Reuse immutable results within one straight-line part of the schedule."""
    aliases = {}
    results = {}
    kept = []
    for step in steps:
        inputs = tuple(aliases.get(value, value) for value in step.inputs)
        if inputs != step.inputs:
            step = replace(step, inputs=inputs)
        # Reads advance the proof cursor. Assertions have no result and
        # stay in place. Every other lifted result is a function of its
        # inputs, parameters and the ordinal (fixed within this region).
        if step.outputs and step.op not in ("read", "read_num"):
            shape = tuple((value.kind, value.limit) for value in step.outputs)
            key = step.op, inputs, step.param, shape
            if key in results:
                aliases.update(zip(step.outputs, results[key], strict=True))
                continue
            results[key] = step.outputs
        kept.append(step)
    return kept, aliases


def compile_program(profile):
    prefix, queries = query_blocks(profile, optimize(lift(profile)))
    body, columns = match_queries(queries)
    prefix, aliases = share_results(prefix)
    columns = {slot: tuple(aliases.get(value, value) for value in values)
               for slot, values in columns.items()}
    body, _ = share_results(body)
    builder = Calls()
    builder.call(policy_const(PRIME, word(P, builder.word_order)), (), ())
    builder.steps(prefix, (value for values in columns.values() for value in set(values)))
    builder.repeat(len(queries), columns)
    builder.steps(body)
    return builder.serialize()


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("upstream", type=Path, help="checkout containing the pinned Recursive Stwo profile")
    parser.add_argument("output", type=Path, help="write the decoded routine program")
    args = parser.parse_args()
    profile, _, _ = upstream_fixture(args.upstream)
    program = compile_program(profile)
    args.output.write_bytes(program)
    print(f"{sha256(program).hexdigest()}  {len(program)} bytes")

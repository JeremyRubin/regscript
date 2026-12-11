"""Replay the compiled STWO verifier with the existing Python RegScript evaluator."""
from argparse import ArgumentParser
from hashlib import sha256
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from routines.compiler import compile_program
from replay import upstream_fixture
from fips205_spend import make_p2mr_transaction
from register_vm import MAX_ITEM, ROUTINE_LEAF_VERSION, STACK_DEST, _Machine, _scan_success, register_work_budget
from script_vm import serialize_witness


class Reader:
    def __init__(self, program):
        self.program = program
        self.pos = 0

    def take(self, count):
        end = self.pos + count
        if end > len(self.program):
            raise ValueError("truncated routine program")
        data = self.program[self.pos:end]
        self.pos = end
        return data

    def uint(self):
        value = 0
        for shift in range(0, 35, 7):
            byte = self.take(1)[0]
            value |= (byte & 127) << shift
            if byte < 128:
                if (byte == 0 and shift) or value > 0xffffffff:
                    break
                return value
        raise ValueError("noncanonical or oversized ULEB128")


def evaluate(program, proof):
    """Audit the compiler's arithmetic and hash bodies on an authentic proof stream."""
    reader = Reader(program)
    count = reader.uint()
    if not 1 <= count <= 255:
        raise ValueError("invalid routine table size")
    routines = []
    for _ in range(count):
        arity, returns = reader.take(2)
        body = reader.take(reader.uint())
        if (not body or arity + returns > STACK_DEST or _scan_success(body, 0, len(body))):
            raise ValueError("invalid compiled routine")
        routines.append((arity, returns, body))

    # The STWO bodies use the existing register and hash semantics. They
    # neither inspect the transaction nor perform signature operations.
    tx = make_p2mr_transaction(program, leaf_version=ROUTINE_LEAF_VERSION, sibling_hash=None)
    physical = len(serialize_witness([proof, program, tx.control_block]))
    arena_limit = min(4_000_000, 16 * physical)
    budget = register_work_budget(physical)
    vm = _Machine([proof], tx.context, tx.context.tapleaf_hash(program), None, budget, research=False)
    vm.debit(count)
    reset_cost = (4 * sum(arity for arity, _, _ in routines) + 7) // 8
    vm.debit(reset_cost)
    previous = {}
    tape = []
    arena = peak_arena = 0
    visits = ordinal = calls = 0

    def ref(distance):
        if not 1 <= distance <= len(tape):
            raise ValueError("undefined result reference")
        return tape[-distance]

    def append(value):
        nonlocal arena, peak_arena
        if len(value) > MAX_ITEM:
            raise ValueError("oversize routine result")
        vm.debit((len(value) + 7) // 8)
        arena += 4 + len(value)  # uint32 end offset and the immutable result
        if arena > arena_limit:
            raise ValueError("routine result arena exhausted")
        tape.append(value)
        peak_arena = max(peak_arena, arena)

    while reader.pos < len(program):
        token = reader.uint()
        vm.debit(1)
        if token == 0:
            if visits:
                raise ValueError("nested query loop")
            visits = reader.uint()
            if not 1 <= visits <= 256 or reader.pos == len(program):
                raise ValueError("invalid repeated tail")
            loop_start = reader.pos
            prefix_count, prefix_arena = len(tape), arena
            previous.clear()
            vm.debit(reset_cost)
        elif token == 1:
            if not visits:
                raise ValueError("ordinal selection outside a loop")
            vm.debit(visits)
            values = [ref(reader.uint()) for _ in range(visits)]
            append(values[ordinal])
        else:
            if token - 2 >= count:
                raise ValueError("undefined routine")
            arity, returns, body = routines[token - 2]
            for i in range(arity):
                selector = reader.uint()
                if selector == 0:
                    size = reader.uint()
                    if size > MAX_ITEM:
                        raise ValueError("oversize literal")
                    value = reader.take(size)
                else:
                    delta = selector // 2 if selector & 1 else -(selector // 2)
                    key = (token, i)
                    previous[key] = previous.get(key, 0) + delta
                    value = ref(previous[key])
                vm.debit((len(value) + 7) // 8)
                vm.registers[i] = value
            vm.run(body, 0, len(body), (ordinal,) if visits else ())
            calls += 1
            for value in vm.registers[arity:arity + returns]:
                append(value)

        if reader.pos == len(program) and ordinal + 1 < visits:
            ordinal += 1
            reader.pos = loop_start
            del tape[prefix_count:]
            arena = prefix_arena
            previous.clear()
            vm.debit(reset_cost)
    vm.finish()
    return {"program_sha256": sha256(program).hexdigest(), "program_bytes": len(program),
            "routine_definitions": count, "routine_calls": calls,
            "work": budget - vm.budget, "body_dispatches": vm.dispatched,
            "hash_calls": vm.calls, "hash_compression_blocks": vm.blocks,
            "peak_result_arena_bytes": peak_arena}


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("upstream", type=Path, help="checkout containing the pinned Recursive Stwo profile")
    args = parser.parse_args()
    profile, chunks, _ = upstream_fixture(args.upstream)
    report = evaluate(compile_program(profile), b"".join(chunks))
    if (report["hash_calls"], report["hash_compression_blocks"]) != (9_491, 16_278):
        raise ValueError("execution differs from the pinned verifier")
    print(json.dumps(report, indent=2))

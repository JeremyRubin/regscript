"""Assign separate argument-distance predictors to frequent near/far call patterns."""
from argparse import ArgumentParser
from collections import Counter
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from routines.compiler import varuint
from routines.reference import Reader
from register_vm import MAX_ITEM, STACK_DEST


def decode_schedule(program):
    """Read a compiled schedule, expressing references as absolute backward distances."""
    reader = Reader(program)
    count = reader.uint()
    if not 1 <= count <= 255:
        raise ValueError("invalid definition count")
    definitions = []
    for _ in range(count):
        arity, returns = reader.take(2)
        body = reader.take(reader.uint())
        if arity + returns > STACK_DEST or not body:
            raise ValueError("invalid routine signature or empty definition")
        definitions.append((arity, returns, body))

    schedule = []
    previous = {}
    results = visits = 0
    while reader.pos < len(program):
        token = reader.uint()
        if token == 0:
            if visits:
                raise ValueError("multiple loop entries")
            visits = reader.uint()
            if not 1 <= visits <= 256 or reader.pos == len(program):
                raise ValueError("invalid repeated tail")
            previous.clear()
            operands = [visits]
        elif token == 1:
            if not visits:
                raise ValueError("selection outside loop")
            operands = [reader.uint() for _ in range(visits)]
            if not all(1 <= distance <= results for distance in operands):
                raise ValueError("invalid ordinal selection")
            results += 1
        else:
            if token - 2 >= len(definitions):
                raise ValueError("undefined routine")
            arity, returns, _ = definitions[token - 2]
            operands = []
            for position in range(arity):
                selector = reader.uint()
                if selector:
                    delta = selector // 2 if selector & 1 else -(selector // 2)
                    key = (token, position)
                    distance = previous.get(key, 0) + delta
                    if not 1 <= distance <= results:
                        raise ValueError("reference outside result tape")
                    previous[key] = distance
                    operands.append(distance)
                else:
                    size = reader.uint()
                    if size > MAX_ITEM:
                        raise ValueError("oversize literal")
                    operands.append(reader.take(size))
            results += returns
        schedule.append((token, tuple(operands)))
    return definitions, schedule


def encode_schedule(definitions, schedule):
    program = varuint(len(definitions))
    for arity, returns, body in definitions:
        program.extend((arity, returns))
        program.extend(varuint(len(body)))
        program.extend(body)
    previous = {}
    for token, operands in schedule:
        program.extend(varuint(token))
        if token == 0:
            previous.clear()
        for position, operand in enumerate(operands):
            if token < 2:
                program.extend(varuint(operand))
            elif isinstance(operand, bytes):
                program.append(0)
                program.extend(varuint(len(operand)))
                program.extend(operand)
            else:
                key = (token, position)
                delta = operand - previous.get(key, 0)
                previous[key] = operand
                program.extend(varuint(1 + (2 * delta if delta >= 0 else -2 * delta - 1)))
    return bytes(program)


def specialize(program, threshold=64, limit=24):
    """Copy definitions to separate the predictors of near and distant operands."""
    if threshold < 1 or limit < 0:
        raise ValueError("expected a positive distance threshold and nonnegative copy limit")
    definitions, schedule = decode_schedule(program)

    def pattern(call):
        token, operands = call
        return token, tuple(isinstance(value, int) and value > threshold for value in operands)

    counts = Counter(pattern(call) for call in schedule if call[0] >= 2)
    retained = set()
    copies = {}
    original_token = list(range(len(definitions) + 2))
    for (token, mask), occurrences in counts.most_common():
        if occurrences < 3 or len(copies) == limit or len(definitions) == 255:
            break
        # The most frequent pattern for each routine keeps the original ID.
        if token not in retained:
            retained.add(token)
            continue
        copies[token, mask] = len(definitions) + 2
        definitions.append(definitions[token - 2])
        original_token.append(token)

    specialized = [(copies.get(pattern(call), call[0]), call[1]) for call in schedule]
    encoded = encode_schedule(definitions, specialized)
    # Check identities, literals, selections and absolute references in the
    # emitted bytes, including the reset at the entrance of the repeated tail.
    actual_defs, actual_calls = decode_schedule(encoded)
    if (actual_defs != definitions or
            [(original_token[token], operands) for token, operands in actual_calls] != schedule):
        raise ValueError("specialization changed the decoded schedule")
    return encoded


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path, help="existing decoded routine program")
    parser.add_argument("output", type=Path, help="compiled program with specialized predictors")
    parser.add_argument("--threshold", type=int, default=64, help="largest near distance")
    parser.add_argument("--limit", type=int, default=24, help="maximum additional definitions")
    args = parser.parse_args()
    args.output.write_bytes(specialize(args.input.read_bytes(), args.threshold, args.limit))

"""Shortest straight-line replacements within two small value grammars.

Bytewise operations use arbitrary strings and the empty literal. Logical
operations accept arbitrary strings or canonical boolean words (eight-byte
little-endian 0 or 1). They may use OR on any strings and AND/XOR on
normalized values, including b1 and the empty literal.

Inputs a and b are read-only. The destination d is available for intermediates
and must be distinct from the inputs. Allow one extra scratch register.
Only final destination values are compared.
"""
from argparse import ArgumentParser
from functools import cache
from heapq import heappop, heappush
from itertools import combinations, combinations_with_replacement, product
from operator import and_, or_, xor

BITS = {"OR": or_, "AND": and_, "XOR": xor}
BYTES = (*BITS, "MOVE", "INVERT")
LOGIC = ("NOT", "BOOLAND", "BOOLOR")
UNARY = ("MOVE", "INVERT", "NOT")
EMPTY = 'z""'


def column(cases):
    # At one bit position each operand is absent, zero or one. Every such
    # pairing is attainable. Presence distinguishes padding from a stored zero.
    return (sum(1 << i for i, x in enumerate(cases) if x is not None),
            sum(1 << i for i, x in enumerate(cases) if x == 1))


A, B = map(column, zip(*product((None, 0, 1), repeat=2)))


def byte_op(op, x, y=None):
    if op == "MOVE":
        return x
    if op == "INVERT":
        return x[0], x[0] ^ x[1]
    return x[0] | y[0], BITS[op](x[1], y[1])


def truth_op(op, x, y=None):
    # (width, truth table over FF, FT, TF, TT). None denotes arbitrary
    # strings. OR preserves truth even then. AND and XOR require values with
    # only bit zero possibly set, including the one-byte literal b1.
    if op == "NOT":
        return 8, x[1] ^ 15
    if op in ("BOOLAND", "BOOLOR"):
        return 8, BITS[op[4:]](x[1], y[1])
    if x[0] is None or y[0] is None:
        return (None, x[1] | y[1]) if op == "OR" else None
    return max(x[0], y[0]), BITS[op](x[1], y[1])


def grammar(target, boolean_words=False):
    if target in BYTES:
        operations, apply = BYTES, byte_op
        inputs = {"a": A, "b": B, EMPTY: (0, 0)}
    else:
        operations, apply = (*LOGIC, *BITS), truth_op
        width = 8 if boolean_words else None
        inputs = {"a": (width, 12), "b": (width, 10), EMPTY: (0, 0), "b1": (1, 15)}
    if target in UNARY:
        del inputs["b"]
    goal = apply(target, inputs["a"], inputs.get("b"))
    return operations, apply, inputs, goal


def bases(*, scratch=1, max_bytes=None):
    """Minimize retained instructions without circular replacements."""
    targets = BYTES + LOGIC

    def covered(op, kept):
        if op in kept:
            return True
        result = shortest(op, scratch=scratch, kept=kept)
        return result is not None and (max_bytes is None or result[0] <= max_bytes)

    for n in range(1, len(targets) + 1):
        found = [kept for kept in combinations(targets, n)
                 if all(covered(op, kept) for op in targets)]
        if found:
            return found


def shortest(target, *, boolean_words=False, kept=BYTES + LOGIC, scratch=1):
    """Minimize encoded bytes, then dispatches, then scratch register count."""
    if scratch not in (0, 1):
        raise ValueError("expected zero or one scratch register")
    operations, _, _, _ = grammar(target, boolean_words)
    allowed = tuple(op for op in operations if op != target and op in kept)
    return search(target, boolean_words, allowed, scratch)


@cache
def search(target, boolean_words, operations, scratch):
    _, apply, inputs, goal = grammar(target, boolean_words)
    queue = [(0, 0, 0, (), {})]
    seen = set()
    while queue:
        size, steps, count, code, work = heappop(queue)
        if goal in work.values():
            # Name the last output d, regardless of its earlier uses.
            dest = code[-1][1]
            names = {k: ("d" if k == dest else "t") for k in work}
            return size, steps, count - 1, tuple(
                tuple(names.get(token, token) for token in inst) for inst in code)
        # Work register names are interchangeable. Each instruction can
        # overwrite any one of them or allocate one more.
        state = frozenset(work.values())
        if state in seen:
            continue
        seen.add(state)
        available = inputs | work
        for op in operations:
            arity = 1 if op in UNARY else 2
            for args in combinations_with_replacement(available, arity):
                value = apply(op, *(available[k] for k in args))
                if value is None or (value in available.values() and value != goal):
                    continue
                destinations = (*work, f"t{count}") if count <= scratch else work
                for dst in destinations:
                    after = work | {dst: value}
                    inst = (op, dst, *args)
                    # Only a register source fits the low nibble.
                    short = op in ("INVERT", "NOT") and args[0] not in (EMPTY, "b1")
                    cost = 2 if short else 3
                    heappush(queue, (size + cost, steps + 1, len(after), code + (inst,), after))
    return None


def show(target, result):
    if result is None:
        print(f"  {target} unreachable")
        return
    size, steps, scratch, program = result
    print(f"  {target} {size} B, ops {steps}, scratch {scratch}",
          "; ".join(" ".join(inst) for inst in program))


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--scratch", type=int, choices=(0, 1), default=1)
    parser.add_argument("--max-bytes", type=int, help="maximum replacement size for subset search")
    args = parser.parse_args()
    for kept in bases(scratch=args.scratch, max_bytes=args.max_bytes):
        print("Smallest retained set", *kept)
        for name in BYTES + LOGIC:
            if name not in kept:
                show(name, shortest(name, scratch=args.scratch, kept=kept))
    for group, targets in (("bytes", BYTES), ("truth", LOGIC), ("boolean words", LOGIC)):
        print("Independent replacements on", group)
        for name in targets:
            show(name, shortest(name, boolean_words=group == "boolean words", scratch=args.scratch))

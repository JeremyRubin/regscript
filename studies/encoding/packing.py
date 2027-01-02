"""Experimental code spaces for the ten two-source, one-result ALU ops."""

from collections import Counter
from dataclasses import dataclass
from itertools import product


# Each pair shares the same input interpretation and is commutative.
# SUB and LT must preserve order. Destination and both reads stay explicit.
GROUPS = (("ADD", "NUMEQUAL"), ("SUB",), ("LT",), ("XOR", "EQUAL"),
          ("AND", "OR"), ("BOOLAND", "BOOLOR"))
SHARED = (("AND", "OR"), ("BOOLAND", "BOOLOR"))
OPS = tuple(op for group in GROUPS for op in group)
REGS = tuple(range(15))
SMALL = tuple(range(0x10, 0x20))
ZEROS = tuple(range(0x20, 0x30))
BANKS = tuple(range(0x40, 0x80))
LOCAL = REGS + (0x30,) + SMALL  # r0..14, i, b0..15
SCALARS = LOCAL + ZEROS + BANKS


def canonical(op, tag, *, words=True, truth=True):
    if words and op in ("ADD", "SUB", "LT", "NUMEQUAL") and tag in ZEROS:
        return 0x10
    if truth and op in ("BOOLAND", "BOOLOR"):
        if tag in ZEROS:
            return 0x10
        if tag in SMALL:
            return min(tag, 0x11)
    return tag


def alphabet(op, *, words=True, truth=True):
    return tuple(tag for tag in SCALARS if canonical(op, tag, words=words, truth=truth) == tag)


@dataclass(frozen=True)
class Form:
    ops: tuple[str, ...]
    tags: tuple[int, ...]
    shared: bool = False

    @property
    def extra_row(self):
        return int(len(self.ops) == 2 and not self.shared)

    @property
    def size(self):
        n = len(self.tags)
        return n * (n + self.extra_row)

    def encode(self, op, a, b):
        if op not in self.ops:
            raise ValueError("operation outside form")
        x, y = self.tags.index(a), self.tags.index(b)
        if len(self.ops) == 2:
            # An extra row preserves the second diagonal unless it is redundant.
            x, y = min(x, y), max(x, y)
            if op == self.ops[1]:
                x, y = y + self.extra_row, x
        return x * len(self.tags) + y

    def decode(self, index):
        if not 0 <= index < self.size:
            raise ValueError("outside code range")
        x, y = divmod(index, len(self.tags))
        if len(self.ops) == 2 and x > y:
            return self.ops[1], self.tags[y], self.tags[x - self.extra_row]
        return self.ops[0], self.tags[x], self.tags[y]


def full_layout(*, pair=False, words=False, truth=False, share=False):
    """Cover the entire input domain with one contiguous range per form."""
    for group in GROUPS:
        tags = alphabet(group[0], words=words, truth=truth)
        if pair:
            yield Form(group, tags, share and group in SHARED)
        else:
            for op in group:
                yield Form((op,), tags)


def alternatives(group):
    # Keep the four-byte fallback. Each op may have at most one short form.
    tags = alphabet(group[0])
    sizes = (REGS, REGS + (0x10,), tuple(t for t in tags if t not in BANKS), tags)
    for selected in product(((), *sizes), repeat=len(group)):
        yield tuple(Form((op,), t) for op, t in zip(group, selected) if t)
    if len(group) == 2:
        for t in sizes:
            yield (Form(group, t, group in SHARED),)


def solve(demand, capacity):
    """Maximize covered sites, then minimize code points, then range count.

    demand counts (op, lhs, rhs) triples. Each short instruction saves one
    byte. Group alternatives have disjoint sites, so for each capacity it
    suffices to keep the best result for the groups already visited.
    """
    counts = Counter()
    for (op, a, b), hits in demand.items():
        counts[op, canonical(op, a), canonical(op, b)] += hits

    def score(form):
        tags = set(form.tags)
        return sum(hits for (op, a, b), hits in counts.items()
                   if op in form.ops and a in tags and b in tags)

    best = {0: (0, ())}
    for group in GROUPS:
        candidates = {}
        for forms in alternatives(group):
            cost = sum(form.size for form in forms)
            if cost > capacity:
                continue
            gain = sum(map(score, forms))
            for used, (hits, previous) in best.items():
                size = used + cost
                if size > capacity:
                    continue
                total, layout = hits + gain, previous + forms
                old, existing = candidates.get(size, (-1, ()))
                if (total, -len(layout)) > (old, -len(existing)):
                    candidates[size] = (total, layout)
        # A more expensive layout with no extra hits can never win.
        best = {}
        high = -1
        for size, (hits, layout) in sorted(candidates.items()):
            if hits > high:
                best[size] = (hits, layout)
                high = hits
    return best[max(best)]

"""Lower the frozen Stwo verifier to fixed-capacity banks and plain register calls."""
from collections import Counter, defaultdict
from pathlib import Path
import sys
from compression.zstd import compress

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "demo"))
from query_loop import query_blocks, match_queries
from register_deque import CURSOR_UNIT, BankOp, Cursor, Routine, bank_op, batch, call_routine, deque_program
from register_fips205 import static_repeat
from register_policy import word
from register_encoding import branch, constant, hash_segments, slice_value, verify, verify_equal
from register_vm import PolicyOp, policy_op
from routines.compiler import Calls
from routines.outline import emit_region, outline
from routines.field_words import lower as lower_word
from stwo import AUX, P, PRIME, TMP, lift, optimize


def _word_bits(dst, src, offset, width, size):
    # SLICE numbers bits from the most significant end. Restore the native
    # word order before feeding the selected field to arithmetic.
    return (policy_op(PolicyOp.BYTEREV, dst, src)
            + slice_value(dst, dst, offset, width, size)
            + policy_op(PolicyOp.BYTEREV, dst, dst))


def packed_step(step, args, dsts):
    """Emit packed instructions for both scalar calls and outlined arithmetic."""
    op = step.op
    dst = dsts[0] if dsts else None
    if op == "read_num":
        return policy_op(PolicyOp.LOAD32, dst) + policy_op(PolicyOp.LT, TMP, dst, PRIME) + verify(TMP)
    if op == "mul":
        return policy_op(0xb0 + AUX, dst, *args)
    if op == "bit":
        return _word_bits(dst, args[0], 63 - step.param, 1, 8)
    if op == "low_bits":
        return _word_bits(dst, args[0], 64 - step.param, step.param, 8)
    if op == "slice":
        return slice_value(dst, args[0], step.param, step.outputs[0].limit, byte_units=True)
    if op == "verify":
        return verify(args[0])
    if op in ("equal", "num_equal"):
        # Numerical operands have already been normalized to eight-byte words.
        return verify_equal(*args)
    if op == "sha":
        return hash_segments(dst, 32, *args)
    if op == "ordered_hash":
        flag, a, b = args
        return branch(flag, hash_segments(dst, 32, b, a), hash_segments(dst, 32, a, b))
    if op == "swap_if":
        flag, a, b = args
        x, y = dsts

        def pair(left, right):
            return policy_op(PolicyOp.MOVE, x, left) + policy_op(PolicyOp.MOVE, y, right)

        return branch(flag, pair(b, a), pair(a, b))
    if op == "subtract_if_ge":
        a, b, flag = args
        return branch(flag, policy_op(PolicyOp.SUB, dst, a, b), policy_op(PolicyOp.MOVE, dst, a))
    if op == "loop_literal":
        def select(start, end):
            if end - start == 1:
                return constant(dst, step.param[start])
            mid = (start + end) // 2
            return (constant(AUX, word(mid)) + policy_op(PolicyOp.LT, AUX, 0x30, AUX)
                    + branch(AUX, select(start, mid), select(mid, end)))
        return select(0, len(step.param))
    if op in ("read", "uint_le", "hash_field", "unsigned_bytes", "bit_window", "mod",
              "add", "sub", "lt", "le", "ge", "and", "not", "cat", "reverse"):
        return lower_word(step, args, dsts, extract=_word_bits, branch=branch)
    raise ValueError(f"unsupported packed operation {op}")


class Region(Calls):
    """Retain the register ABI chosen by the existing arithmetic outliner."""
    lower = staticmethod(packed_step)
    word_order = "little"

    @staticmethod
    def slice_bytes(dst, src, offset, size, *, indexed=False):
        return slice_value(dst, src, offset, size, byte_units=True, indexed=indexed)

    def __init__(self):
        self.rows = []

    def call(self, code, inputs, outputs):
        self.rows.append((bytes(code), tuple(inputs), tuple(outputs)))


def value_widths(steps):
    spans = {}

    def shape(value):
        return (len(value.literal),) * 2 if value.literal is not None else spans[value]

    for step in steps:
        for value in step.outputs:
            if value.kind in ("num", "bool") or step.op == "bit_window":
                span = (8, 8)
            elif step.op == "hash_field":
                span = (0, 9)
            elif step.op == "unsigned_bytes":
                span = (0, 8)
            elif step.op == "reverse":
                span = shape(step.inputs[0])
            elif step.op == "cat":
                span = tuple(min(520, sum(widths)) for widths in zip(*map(shape, step.inputs)))
            elif step.op == "and":
                span = tuple(max(widths) for widths in zip(*map(shape, step.inputs)))
            elif step.op == "swap_if":
                choices = [shape(v) for v in step.inputs[1:]]
                span = (min(lo for lo, _ in choices), max(hi for _, hi in choices))
            elif step.op in ("read", "slice", "sha", "ordered_hash"):
                span = (value.limit,) * 2
            else:
                raise ValueError(f"missing static width for {step.op}")
            spans[value] = span
    return spans


def load_register(dst, operand):
    if isinstance(operand, bytes):
        return constant(dst, operand)
    bank, age = operand
    if age < 64:
        return bank_op(BankOp.READ, bank, dst, age)
    return bank_op(BankOp.READ, bank, dst, literal_age=age)


class Banks:
    def __init__(self, spans):
        self.spans = spans
        self.widths = [8, 8]  # The register outliner uses these two scratch stacks.
        self.capacities = Counter({0: 6, 1: 6})
        self.writes = Counter()
        self.locations = {}
        self.destinations = {}

    def width(self, value):
        lo, hi = self.spans[value]
        return hi if lo == hi and hi else 520 + max(1, hi)

    def new_bank(self, width):
        number = len(self.widths)
        self.widths.append(width)
        return number

    def source(self, value):
        literal = value if isinstance(value, bytes) else value.literal
        if literal is not None:
            return literal
        bank, index = self.locations[value]
        age = self.writes[bank] - index - 1
        self.capacities[bank] = max(self.capacities[bank], age + 1)
        return bank, age

    def store(self, src, value):
        bank = self.destinations[value]
        self.locations[value] = (bank, self.writes[bank])
        self.writes[bank] += 1
        return bank_op(BankOp.WRITE, bank, src)

    def region(self, rows, exports=()):
        last = {v: i for i, (_, inputs, _) in enumerate(rows) for v in inputs}
        last.update((v, len(rows)) for v in exports)
        groups = {}
        for i, (_, _, outputs) in enumerate(rows):
            for value in outputs:
                if value in last:
                    # Long-lived values survive many short-lived intermediates.
                    group = (self.width(value), last[value] - i > 512)
                    if group not in groups:
                        groups[group] = self.new_bank(group[0])
                    self.destinations[value] = groups[group]
        code = []
        for body, inputs, outputs in rows:
            operands = tuple(self.source(v) for v in inputs)
            stores = b"".join(self.store(i, v) for i, v in enumerate(outputs, len(inputs))
                              if v in self.destinations)
            code.append((operands, body, stores))
        return code

    def imports(self, columns):
        prefix, query = bytearray(), bytearray()
        for value, choices in columns.items():
            if len(set(choices)) == 1:
                self.locations[value] = self.locations[choices[0]]
                continue
            # The query ordinal selects one prefix result. Other prefix banks
            # remain frozen, so the same static ages work across all visits.
            if not 1 <= len(choices) <= 64:
                raise ValueError("query selector exceeds the reverse ordinal age range")
            bank = self.new_bank(self.width(value))
            self.capacities[bank] = len(choices)
            for source in choices:
                prefix.extend(load_register(0, self.source(source)) + bank_op(BankOp.WRITE, bank, 0))
            query.extend(bank_op(BankOp.READ, bank, 0, 128 + len(choices) - 1))
            self.destinations[value] = self.new_bank(self.width(value))
            query.extend(self.store(0, value))
        return prefix, query


def routines(prefix):
    def frequent(counter, limit, used=()):
        candidates = ((n * (len(b) - 2) - len(b), b) for b, n in counter.items()
                      if len(b) > 2 and n > 1 and b not in used)
        return [b for savings, b in sorted(candidates, reverse=True)[:limit] if savings > 0]

    plain = frequent(Counter(body for _, body, _ in prefix), 74)
    bound = frequent(Counter(b"".join(parts) for parts in prefix), 200 - len(plain), set(plain))
    bodies = plain + bound
    calls = {body: call_routine(i) for i, body in enumerate(bodies)}
    code = b"".join(calls.get(load + body + store, load + calls.get(body, body) + store)
                    for load, body, store in prefix)
    return [Routine(body) for body in bodies], code


def explicit(parts):
    return [(b"".join(load_register(i, op) for i, op in enumerate(inputs)), body, stores)
            for inputs, body, stores in parts]


def cursor_operand(index, age, previous):
    # Give the common newest entry a stable spelling. Also take an absolute
    # byte when the corresponding signed delta needs more than one byte.
    if previous is None or age == 0 or (age < 128 and not -64 <= age - previous < 64):
        return Cursor(index, age, absolute=True)
    return Cursor(index, age - previous)


def cursor_boundaries(samples, initial):
    # Estimate each bank's compressed operand stream using the same
    # initial ages as the encoder.
    candidates = [(), *((n,) for n in (0, 2, 4, 8, 16, 24, 32, 64, 128, 256)),
                  (0, 16), (0, 64), (8, 64), (8, 256), (16, 128), (32, 256),
                  (32, 512), (0, 8, 64), (4, 16, 128)]

    def cost(boundaries):
        previous = [initial] * (len(boundaries) + 1)
        data = bytearray()
        for age in samples:
            cursor = sum(age > bound for bound in boundaries)
            data.extend(cursor_operand(cursor, age, previous[cursor]).encode())
            previous[cursor] = age
        return len(compress(data, level=20))

    return min(candidates, key=cost)


def cursor_bindings(region, initial):
    """Pack the used age buckets of each bank into consecutive local cursor slots."""
    samples = defaultdict(list)
    for inputs, _, _ in region:
        for op in inputs:
            if not isinstance(op, bytes):
                bank, age = op
                samples[bank].append(age)
    bindings = {}
    for bank, values in samples.items():
        boundaries = cursor_boundaries(values, initial)
        buckets = {age: sum(age > bound for bound in boundaries) for age in values}
        counts = Counter(buckets[age] for age in values)
        slots = {k: i for i, (k, _) in enumerate(counts.most_common())}
        for age, bucket in buckets.items():
            bindings[bank, age] = (bank, slots[bucket])
    return bindings


def batches(prefix, stage, collect, query, visits):
    regions = (prefix, ([((), bytes(collect), b"")] if collect else []) + query)
    frequency = Counter((body + stores, len(inputs)) for region in regions for inputs, body, stores in region)
    definitions = [key for key, _ in frequency.most_common()]
    routine_ids = {key: i for i, key in enumerate(definitions)}
    bodies = [Routine(body, arity) for body, arity in definitions]
    # Reuse a slot across schedules only when it points to the same bank.
    # Only the single-visit prefix can assume known initial ages.
    initial = (0, None)
    bindings = [cursor_bindings(region, age) for region, age in zip(regions, initial)]
    keys = sorted({key for table in bindings for key in table.values()})
    ids = {key: i for i, key in enumerate(keys)}
    code = bytearray()
    for index, (region, table) in enumerate(zip(regions, bindings)):
        previous = [initial[index]] * len(keys)
        records = []
        for inputs, body, stores in region:
            args = []
            for op in inputs:
                if isinstance(op, bytes):
                    args.append(op)
                else:
                    c = ids[table[op]]
                    age = op[1]
                    args.append(cursor_operand(c, age, previous[c]))
                    previous[c] = age
            records.append((routine_ids[body + stores, len(inputs)], args))
        if index:
            # The query is larger than a REPEAT body. Its calls all target
            # earlier routines and inherit the ordinal of this two-byte loop body.
            code.extend(static_repeat(visits, call_routine(len(bodies))))
            bodies.append(Routine(batch(records)))
        else:
            code.extend(batch(records))
            code.extend(stage)
    return bodies, bytes(code), Counter(bank for bank, _ in keys)


def compile_program(profile, *, batched=True):
    steps = optimize(lift(profile))
    spans = value_widths(steps)
    prefix, queries = query_blocks(profile, steps)
    query, columns = match_queries(queries)
    exports = [v for choices in columns.values() for v in choices]
    # Regions 0 and 1 hold spills and staged returns in this leaf.
    prefix, aliases = outline(prefix, exports, banks=True, emit=packed_step)
    columns = {v: tuple(aliases.get(x, x) for x in choices) for v, choices in columns.items()}
    for step in query:
        if step.op == "loop_literal":
            value, = step.outputs
            lengths = list(map(len, step.param))
            spans[value] = (8, 8) if value.kind == "num" else (min(lengths), max(lengths))
    query, _ = outline(query, (), banks=True, emit=packed_step)
    setup, loop = Region(), Region()
    setup.call(constant(PRIME, word(P)), (), ())
    emit_region(setup, prefix, (v for choices in columns.values() for v in set(choices)))
    emit_region(loop, query)
    banks = Banks(spans)
    setup_code = banks.region(setup.rows, (v for choices in columns.values() for v in choices))
    stage, collect = banks.imports(columns)
    query_code = banks.region(loop.rows)
    if batched:
        bodies, main, cursors = batches(setup_code, stage, collect, query_code, len(queries))
    else:
        bodies, main = routines(explicit(setup_code))
        main += stage + static_repeat(len(queries), call_routine(len(bodies)))
        bodies.append(Routine(bytes(collect) + b"".join(b"".join(parts) for parts in explicit(query_code))))
        cursors = Counter()
    layout = [(width, banks.capacities[i]) for i, width in enumerate(banks.widths)]
    declarations = [(width + CURSOR_UNIT * cursors[i], n) for i, (width, n) in enumerate(layout)]
    return deque_program(declarations, main, routines=bodies), layout, sum(cursors.values())

"""Lower the frozen Recursive Stwo verifier profile to Register Script."""
from collections import Counter, defaultdict
from dataclasses import dataclass, replace
from functools import lru_cache
from itertools import count, groupby
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "demo"))
from register_fips205 import BYTE_UNITS, emit
from register_vm import (
    MAX_ITEM, MAX_SEGMENTS, STACK_DEST, Op, PolicyOp, policy_const, policy_if, policy_op, stack_items,
)
from script_vm import encode_script_num

P = (1 << 31) - 1
OPS = dict(zip(
    bytes.fromhex("63 64 67 68 69 6b 6c 6d 75 76 78 79 7a 7b 7c 7e 7f 81 82 84 88"
                  " 93 94 95 97 9f a1 a2 a8 cf"),
    ("IF NOTIF ELSE END VERIFY TOALT FROMALT 2DROP DROP DUP OVER PICK ROLL ROT SWAP"
     " CAT SUBSTR RIGHT SIZE AND EQUALVERIFY ADD SUB MUL MOD LT LE GE SHA BYTEREV").split(),
))
ENCODE_FIELD = ("DUP", b"\1", "RIGHT", b"\x80\0", "GE", "IF", b"\0", "CAT", "END")


@lru_cache(maxsize=4096)
def parse(code):
    """Decode one profile fragment. Its push data cannot be read as opcodes."""
    tokens = []
    pc = 0
    while pc < len(code):
        op = code[pc]
        pc += 1
        if op <= 0x4e:
            if op <= 75:
                size = op
            else:
                width = 1 << (op - 76)
                size = int.from_bytes(code[pc:pc + width], "little")
                pc += width
            if pc + size > len(code):
                raise ValueError("truncated GSR push")
            tokens.append(code[pc:pc + size])
            pc += size
        elif 0x51 <= op <= 0x60:
            tokens.append(bytes([op - 0x50]))
        else:
            tokens.append(OPS[op])
    return tuple(tokens)


def profile_fragments(profile):
    """Replace witness-spooling code with fixed, range-checked stream reads."""
    script = bytes.fromhex(profile["script"])
    functions = {bytes([0xd1, f["id"]]): bytes.fromhex(f["bytes"])
                 for f in profile["functions"]}
    hints = dict(zip(profile["hint_traces"], profile["hint_layout"], strict=True))
    spans = defaultdict(list)
    pc = profile["spans"][0][0]
    for start, end, trace in profile["spans"]:
        if not pc == start < end <= len(script):
            raise ValueError("inconsistent profile spans")
        fragment = script[start:end]
        spans[trace].append(functions.get(fragment, fragment))
        pc = end
    if pc != len(script):
        raise ValueError("surplus profile script")
    # The GSR tail discards residual temporaries, enforces exact witness
    # consumption and pushes true. RegScript enforces consumption at exit.
    tail = spans.pop(max(spans))
    if len(tail) != 1 or not tail[0].endswith(bytes.fromhex("74008851")):
        raise ValueError("unexpected GSR verifier tail")
    for trace, fragments in spans.items():
        if trace in hints:
            _, _, size, numeric = hints.pop(trace)
            yield trace, (("read_num" if numeric else "read", size),)
        else:
            yield trace, tuple(token for fragment in fragments for token in parse(fragment))
    if hints:
        raise ValueError("missing hint reader")


@dataclass(frozen=True)
class Value:
    id: int
    kind: str
    limit: int | None = None  # Numeric upper bound or exact raw byte length.
    literal: bytes | None = None


@dataclass(frozen=True)
class Step:
    op: str
    inputs: tuple[Value, ...]
    outputs: tuple[Value, ...]
    param: int | tuple[bytes, ...] = 0
    trace: int = 0


def unsigned_le(data):
    return int.from_bytes(data, "little")


class GsrTrace:
    """Resolve GSR stack moves statically and retain the verification checks."""
    def __init__(self):
        self.ids = count()
        self.steps = []
        self.stack = []
        self.alt = []
        self.bounds = {}
        self.minimums = {}
        self.producers = {}
        self.constants = {}
        self.trace = 0

    def const(self, data):
        if data not in self.constants:
            self.constants[data] = Value(next(self.ids), "literal", len(data), data)
        return self.constants[data]

    def put(self, op, inputs, kind=None, limit=None, param=0):
        outputs = () if kind is None else (Value(next(self.ids), kind, limit),)
        step = Step(op, tuple(inputs), outputs, param, self.trace)
        self.steps.append(step)
        if outputs:
            self.producers[outputs[0]] = step
        return outputs[0] if outputs else None

    def choose_pairs(self, condition, left, right):
        pairs = list(zip(left, right, strict=True))
        first, second = [], []
        for a, b in pairs:
            kind = a.kind
            if kind != b.kind or kind == "literal":
                raise ValueError(f"mismatched conditional values: {a}, {b}")
            bound = (max(a.limit, b.limit) if kind in ("num", "bool")
                     else a.limit if a.limit == b.limit else None)
            x, y = (Value(next(self.ids), kind, bound) for _ in range(2))
            self.steps.append(Step("swap_if", (condition, b, a), (x, y), trace=self.trace))
            first.append(x)
            second.append(y)
        return first + second

    def numeric(self, value):
        if value.kind == "literal":
            return self.const(encode_script_num(unsigned_le(value.literal)))
        if value.kind not in ("num", "bool"):
            if value.limit is None or value.limit > 7:
                raise ValueError(f"unsupported GSR number width: {value}")
            return self.put("uint_le", [value], "num", (1 << (8 * value.limit)) - 1)
        return value

    def raw(self, value):
        if value.kind in ("raw", "literal", "bool"):
            return value
        return self.put("unsigned_bytes", [value], "raw", param=(value.limit.bit_length() + 7) // 8)

    def bound(self, value):
        return unsigned_le(value.literal) if value.literal is not None else self.bounds.get(value, value.limit)

    def minimum(self, value):
        return unsigned_le(value.literal) if value.literal is not None else self.minimums.get(value, 0)

    def lower(self, tokens):
        stack, alt = self.stack, self.alt
        i = 0
        while i < len(tokens):
            op = tokens[i]
            i += 1
            if isinstance(op, bytes):
                stack.append(self.const(op))
            elif isinstance(op, tuple):
                kind, size = op
                if kind == "read_num" and size != 4:
                    raise ValueError("unexpected field hint width")
                stack.append(self.put(kind, (), "raw" if kind == "read" else "num",
                                      size if kind == "read" else P - 1, size))
            elif op == "DUP" and tokens[i - 1:i + 8] == ENCODE_FIELD:
                value = self.numeric(stack.pop())
                # The source gadget turns minimal unsigned LE into positive ScriptNum.
                # Our numeric values already use that exact physical encoding.
                stack.append(self.put("hash_field", [value], "raw"))
                i += 8
            elif op == "DUP" and self.bit_split(tokens, i - 1):
                powers = []
                start = i - 1
                while self.bit_split(tokens, start):
                    power = unsigned_le(tokens[start + 1])
                    if powers and power * 2 != powers[-1]:
                        break
                    powers.append(power)
                    start += 12
                i = start
                value = self.numeric(stack.pop())
                while powers and self.bound(value) >= 2 * powers[0]:
                    power = powers.pop(0)
                    threshold = self.const(encode_script_num(power))
                    alt.append(self.put("ge", [value, threshold], "bool", 1))
                    value = self.put("subtract_if_ge", [value, threshold, alt[-1]], "num",
                                     max(power - 1, self.bound(value) - power))
                if not powers:
                    stack.append(value)
                    continue
                high_bit = powers[0].bit_length() - 1
                low_bit = powers[-1].bit_length() - 1
                packed = self.put("bit_window", [value], "raw", 4)
                for bit in range(high_bit, low_bit - 1, -1):
                    alt.append(self.put("bit", [packed], "bool", 1, bit))
                remainder = (self.put("low_bits", [packed], "num", (1 << low_bit) - 1, low_bit)
                             if low_bit else self.const(b""))
                stack.append(remainder)
            elif op == "DUP":
                stack.append(stack[-1])
            elif op == "OVER":
                stack.append(stack[-2])
            elif op == "SWAP":
                stack[-2:] = reversed(stack[-2:])
            elif op == "ROT":
                stack.append(stack.pop(-3))
            elif op in ("PICK", "ROLL"):
                selector = stack.pop()
                assert selector.literal is not None
                depth = -1 - unsigned_le(selector.literal)
                stack.append(stack.pop(depth) if op == "ROLL" else stack[depth])
            elif op in ("DROP", "2DROP"):
                del stack[-(1 if op == "DROP" else 2):]
            elif op == "TOALT":
                alt.append(stack.pop())
            elif op == "FROMALT":
                stack.append(alt.pop())
            elif op in ("IF", "NOTIF"):
                condition = self.numeric(stack.pop())
                if op == "NOTIF":
                    condition = self.put("not", [condition], "bool", 1)
                # Both deployed conditional stack patterns are permutations.
                if tokens[i:i + 2] == ("SWAP", "END"):
                    stack[-2:] = self.choose_pairs(condition, stack[-1:], stack[-2:-1])
                    i += 2
                elif tokens[i:i + 9] == (b"\7", "ROLL") * 4 + ("END",):
                    stack[-8:] = self.choose_pairs(condition, stack[-4:], stack[-8:-4])
                    i += 9
                else:
                    raise ValueError(f"unsupported GSR conditional: {tokens[i:i + 9]}")
            elif op in ("ADD", "SUB", "MUL", "MOD", "LT", "LE", "GE"):
                b, a = (self.numeric(stack.pop()) for _ in range(2))
                x, y = self.bound(a), self.bound(b)
                if op in ("LT", "LE", "GE"):
                    kind, limit = "bool", 1
                else:
                    kind = "num"
                    if op == "ADD":
                        limit = x + y
                    elif op == "SUB":
                        limit = x
                    elif op == "MUL":
                        limit = x * y
                    else:
                        if b.literal is None or not (y == P or y.bit_count() == 1):
                            raise ValueError("unsupported modulus")
                        limit = y - 1
                    if limit >= (1 << 63):
                        raise ValueError("GSR arithmetic exceeds RegScript word")
                result = self.put("unsigned_sub" if op == "SUB" and self.minimum(a) < y else op.lower(),
                                  [a, b], kind, limit)
                if op == "ADD":
                    self.minimums[result] = self.minimum(a) + self.minimum(b)
                stack.append(result)
            elif op in ("VERIFY", "EQUALVERIFY"):
                b = stack.pop()
                if op == "VERIFY":
                    self.put("verify", [self.numeric(b)])
                    comparison = self.producers.get(b)
                    if comparison and comparison.op in ("lt", "le"):
                        item, upper = comparison.inputs
                        if upper.literal is not None:
                            bound = unsigned_le(upper.literal) - (comparison.op == "lt")
                            self.bounds[item] = min(self.bound(item), bound)
                else:
                    a = stack.pop()
                    if a.kind in ("num", "bool") or b.kind in ("num", "bool"):
                        if any(v.literal and v.literal[-1] == 0 for v in (a, b)):
                            raise ValueError("GSR byte equality against a nonminimal literal")
                        self.put("num_equal", [self.numeric(a), self.numeric(b)])
                    else:
                        self.put("equal", [self.raw(a), self.raw(b)])
            elif op == "SUBSTR":
                length, start, a = (stack.pop() for _ in range(3))
                assert length.literal is not None and start.literal is not None
                stack.append(self.put("slice", [self.raw(a)], "raw", unsigned_le(length.literal),
                                      unsigned_le(start.literal)))
            elif op == "SIZE":
                size = self.raw(stack[-1]).limit
                if size is None:
                    raise ValueError("unknown GSR byte length")
                stack.append(self.const(encode_script_num(size)))
            elif op == "CAT":
                b, a = (self.raw(stack.pop()) for _ in range(2))
                size = None if a.limit is None or b.limit is None else a.limit + b.limit
                stack.append(self.put("cat", [a, b], "raw", size))
            elif op == "SHA":
                stack.append(self.put("sha", [self.raw(stack.pop())], "raw", 32))
            elif op == "AND":
                b, a = (self.raw(stack.pop()) for _ in range(2))
                assert a.limit is not None and b.limit is not None
                stack.append(self.put("and", [a, b], "raw", max(a.limit, b.limit)))
            elif op == "BYTEREV":
                a = self.raw(stack.pop())
                stack.append(self.put("reverse", [a], "raw", a.limit))
            else:
                raise ValueError(f"unsupported GSR operation: {op}")

    @staticmethod
    def bit_split(tokens, i):
        body = tokens[i:i + 12]
        if len(body) != 12:
            return False
        power = body[1]
        return (isinstance(power, bytes) and unsigned_le(power).bit_count() == 1
                and body == ("DUP", power, "GE", "IF", b"\1", "TOALT", power,
                             "SUB", "ELSE", b"", "TOALT", "END"))


def lift(profile):
    """Build one value graph from the profile, independently of the proof."""
    compiler = GsrTrace()
    for trace, tokens in profile_fragments(profile):
        compiler.trace = trace
        try:
            compiler.lower(tokens)
        except (ValueError, AssertionError, IndexError) as error:
            raise ValueError(f"trace {trace}: {tokens}") from error
    if compiler.alt:
        raise ValueError("GSR program leaves an alternate stack")
    return compiler.steps


def optimize(steps):
    """Pass hashes their segments directly and discard unused pure results."""
    uses = Counter(value for step in steps for value in step.inputs)
    producers = {value: step for step in steps for value in step.outputs}
    selected = []
    needed = set()
    for step in reversed(steps):
        if step.outputs and step.op not in ("read", "read_num") and not needed.intersection(step.outputs):
            continue
        if step.op == "sha":
            cat = producers.get(step.inputs[0])
            if cat and cat.op == "cat" and uses[step.inputs[0]] == 1:
                swap = producers.get(cat.inputs[0])
                if (swap and swap.op == "swap_if" and swap.outputs == cat.inputs
                        and all(uses[value] == 1 for value in swap.outputs)):
                    step = replace(step, op="ordered_hash", inputs=swap.inputs)
                else:
                    step = replace(step, inputs=cat.inputs)
        if step.op == "not" and step.inputs[0].kind == "literal":
            raise ValueError("unexpected constant conditional")
        needed.update(step.inputs)
        selected.append(step)
    return list(reversed(selected))


EMPTY = 0x20
ZERO = EMPTY + 1
STACK = STACK_DEST
PAGE = 10
AUX, TMP, CACHED_PAGE, PRIME = range(11, 15)
DEFAULT_PAGE_BYTES = 256
STACK_LIMIT = 1000


def vector(op, dst, *sources):
    prefix = (32,) if op == Op.HASH else ()
    return emit(op, dst, *prefix, len(sources), *sources)


def slice_bytes(dst, src, offset, size, *, indexed=False):
    flags = BYTE_UNITS | src | (0x40 if indexed else 0)
    return emit(Op.SLICE, dst, flags, offset, size, size)


def slice_bits(dst, src, offset, width, size):
    return emit(Op.SLICE, dst, src, offset, width, size)


def repeat(count, body):
    if count == 1:
        return body
    if not body or len(body) > 255:
        raise ValueError("ordinary REPEAT needs 1 through 255 body bytes")
    return emit(Op.REPEAT, 0, count - 1, len(body)) + body


class Page:
    """One immutable spilled stack cell, or the page being filled in r10."""
    def __init__(self):
        self.size = 0
        self.live = 0


class RegisterCompiler:
    """Allocate values to registers and pack long-lived spills into stack cells."""
    def __init__(self, steps, page_bytes=DEFAULT_PAGE_BYTES, *, exported=(), imports=None,
                 prefix_pages=(), read_loops=False, minimum_repeat=2, query_ordinal=None):
        if not 32 <= page_bytes <= 256:
            raise ValueError("spill page size must be between 32 and 256 bytes")
        self.steps = steps
        self.read_loops = read_loops
        self.minimum_repeat = minimum_repeat
        self.query_ordinal = query_ordinal
        self.repeat_count = 0
        self.page_bytes = page_bytes
        self.uses = defaultdict(list)
        for i in reversed(range(len(steps))):
            for value in set(steps[i].inputs):
                self.uses[value].append(i)
        for value in exported:
            self.uses[value].insert(0, len(steps))
        self.named = [None] * PAGE
        self.saved = {}
        self.pages = list(prefix_pages)
        self.prefix_count = len(prefix_pages)
        self.imports = {} if imports is None else imports
        self.page = Page()
        self.cached_page = None
        self.fixed_reads = {step.outputs[0] for step in steps if step.op == "read_num"}
        self.code = bytearray()
        if not self.prefix_count:
            self.code.extend(policy_const(PRIME, encode_script_num(P)))
        self.peak = self.prefix_count
        self.operations = 0

    def seal(self):
        if self.page.live:
            self.code.extend(policy_op(PolicyOp.MOVE, STACK, PAGE))
            self.pages.append(self.page)
            self.peak = max(self.peak, len(self.pages))
        self.page = Page()

    def compact(self):
        """Drain dead cells using sequential moves, preserving live page order."""
        runs = []
        live_pages = []
        for page in reversed(self.pages[self.prefix_count:]):
            live = bool(page.live)
            if live:
                live_pages.append(page)
            if runs and runs[-1][0] == live:
                runs[-1][1] += 1
            else:
                runs.append([live, 1])
        take = policy_op(PolicyOp.TAKE, AUX, EMPTY)
        transfer = take + policy_op(PolicyOp.TOALT, 0, AUX)
        for live, n in runs:
            self.repeated(n, transfer if live else take)
        self.repeated(len(live_pages), policy_op(PolicyOp.FROMALT, STACK))
        self.pages[self.prefix_count:] = reversed(live_pages)

    def repeat_or_inline(self, count, body):
        if count < self.minimum_repeat:
            return body * count
        self.repeat_count += 1
        return repeat(count, body)

    def repeated(self, n, body):
        while n:
            batch = min(n, 256)
            self.code.extend(self.repeat_or_inline(batch, body))
            n -= batch

    def evict(self, reg):
        value = self.named[reg]
        if (value is None or not self.uses[value] or value.literal is not None
                or value in self.saved or value in self.imports):
            return
        width = value.limit
        if value.kind in ("num", "bool"):
            width = max(1, (value.limit.bit_length() + 8) // 8)
            if value not in self.fixed_reads:
                self.code.extend(vector(Op.JOIN, AUX, reg, EMPTY + width))
                self.code.extend(slice_bytes(AUX, AUX, 0, width))
                reg = AUX
        if width is None or width > self.page_bytes:
            self.seal()
            variable = Page()
            variable.live = 1
            self.saved[value] = (variable, 0, None)
            self.code.extend(policy_op(PolicyOp.MOVE, STACK, reg))
            self.pages.append(variable)
            self.peak = max(self.peak, len(self.pages))
            return
        if self.page.size + width > self.page_bytes:
            self.seal()
        self.saved[value] = (self.page, self.page.size, width)
        self.code.extend(vector(Op.JOIN, PAGE, PAGE if self.page.size else EMPTY, reg))
        self.page.size += width
        self.page.live += 1

    def reserve(self, protected):
        """Evict the value whose next use is farthest away."""
        def priority(reg):
            value = self.named[reg]
            if value is None or not self.uses[value]:
                return (2, 0)
            if value.literal is not None:
                return (1, self.uses[value][-1])
            return (0, self.uses[value][-1])
        reg = max((r for r in range(PAGE) if r not in protected), key=priority)
        self.evict(reg)
        return reg

    def load(self, value, protected):
        data = value.literal
        if data is not None:
            if data == encode_script_num(P):
                return PRIME
            if len(data) <= 15 and data == bytes(len(data)):
                return EMPTY + len(data)
            if len(data) == 1 and data[0] <= 15:
                return 0x10 + data[0]
        if value in self.named:
            return self.named.index(value)
        dst = self.reserve(protected)
        self.named[dst] = value
        if data is not None:
            self.code.extend(policy_const(dst, data))
        elif value in self.imports:
            page, offset, width, indexed = self.imports[value]
            self.load_cell(dst, page, offset, width, indexed=indexed)
        else:
            page, offset, width = self.saved[value]
            self.load_cell(dst, page, offset, width)
        return dst

    def load_cell(self, dst, page, offset, width, *, indexed=False):
        if page is self.page:
            src = PAGE
        else:
            src = CACHED_PAGE if width is not None else dst
            if width is None or self.cached_page is not page:
                depth = len(self.pages) - 1 - self.pages.index(page)
                if depth > 15:
                    self.code.extend(policy_const(TMP, encode_script_num(depth)))
                    selector = TMP
                else:
                    selector = 0x10 + depth
                self.code.extend(policy_op(PolicyOp.PEEK, src, selector))
                if width is not None:
                    self.cached_page = page
        if width is not None:
            if indexed and self.query_ordinal is not None:
                offset += self.query_ordinal * width
                indexed = False
            self.code.extend(slice_bytes(dst, src, offset, width, indexed=indexed))

    def finish(self):
        self.repeated(len(self.pages) - self.prefix_count, policy_op(PolicyOp.TAKE, AUX, EMPTY))

    def check_stack_room(self):
        if len(self.pages) >= STACK_LIMIT - 4:
            self.compact()
            if len(self.pages) >= STACK_LIMIT - 4:
                raise ValueError("verifier exceeds the RegScript stack limit")

    def batch_reads(self, run):
        """Group adjacent fixed-width reads directly into their spill cells."""
        width = run[0][1].param
        if len(run) < 2 or self.page_bytes < 2 * width:
            for i, step in run:
                self.compile_step(i, step)
            return
        numeric = run[0][1].op == "read_num"
        reader = (read_field(CACHED_PAGE) + policy_op(PolicyOp.MOVE, STACK, CACHED_PAGE)
                  if numeric else emit(Op.READ, STACK, width))
        at = 0
        while at < len(run):
            self.check_stack_room()
            if self.page.size + width > self.page_bytes:
                self.seal()
            existing = (PAGE,) if self.page.size else ()
            count = min(len(run) - at, (self.page_bytes - self.page.size) // width,
                        STACK_LIMIT - len(self.pages), MAX_SEGMENTS - len(existing))
            # Stage the group on the stack and copy the active cell once.
            # Growing it inside the loop would recopy the prefix every time.
            encoded = self.repeat_or_inline(count, reader) + vector(Op.JOIN, PAGE, *existing, stack_items(count))
            self.code.extend(encoded)
            self.operations += len(encoded)
            self.peak = max(self.peak, len(self.pages) + count)
            if numeric:
                self.cached_page = None
            for _, step in run[at:at + count]:
                value, = step.outputs
                if self.uses[value]:
                    self.saved[value] = self.page, self.page.size, width
                    self.page.live += 1
                self.page.size += width
            at += count

    def compile(self):
        def run_key(item):
            _, step = item
            return (step.op, step.param) if step.op in ("read", "read_num") else None

        for key, run in groupby(enumerate(self.steps), key=run_key):
            if self.read_loops and key:
                self.batch_reads(list(run))
            else:
                for i, step in run:
                    self.compile_step(i, step)

    def compile_step(self, i, step):
        self.check_stack_room()
        protected = set()
        sources = []
        for value in step.inputs:
            src = self.load(value, protected)
            sources.append(src)
            protected.add(src)
        for value in set(step.inputs):
            if self.uses[value].pop() != i:
                raise ValueError("invalid use ordering")
            if not self.uses[value] and value in self.saved:
                page, _, _ = self.saved.pop(value)
                page.live -= 1
        # Sealed pages are reclaimed in a batch, never by a deep TAKE.
        distinct = protected if step.op in ("swap_if", "subtract_if_ge", "unsigned_bytes") else set()
        in_place = (step.op == "mod" and sources[0] < PAGE
                    and not self.uses[step.inputs[0]])
        destinations = []
        for value in step.outputs:
            dst = sources[0] if in_place else self.reserve(distinct | set(destinations))
            self.named[dst] = value
            destinations.append(dst)
        if step.op == "loop_literal" and self.query_ordinal is not None:
            code = policy_const(destinations[0], step.param[self.query_ordinal])
        else:
            code = lower(step, sources, destinations)
        self.operations += len(code)
        self.code.extend(code)


def as_big_endian(src, width):
    return (vector(Op.JOIN, AUX, src, EMPTY + width)
            + slice_bytes(AUX, AUX, 0, width) + policy_op(PolicyOp.BYTEREV, AUX, AUX))


def read_field(dst):
    return (emit(Op.READ, dst, 4) + vector(Op.JOIN, AUX, dst, ZERO)
            + policy_op(PolicyOp.LT, TMP, AUX, PRIME)
            + policy_op(PolicyOp.VERIFY, 0, TMP))


def indexed_literal(dst, values, index_constant=encode_script_num):
    """Read an expected value selected by the enclosing query ordinal."""
    width = len(values[0])
    if width and all(len(value) == width for value in values) and width * len(values) <= MAX_ITEM:
        return (policy_const(AUX, b"".join(values))
                + slice_bytes(dst, AUX, 0, width, indexed=True))

    def branch(start, end):
        if end - start == 1:
            return policy_const(dst, values[start])
        middle = (start + end) // 2
        return (policy_const(AUX, index_constant(middle))
                + policy_op(PolicyOp.LT, AUX, 0x30, AUX)
                + policy_if(AUX, branch(start, middle), branch(middle, end)))

    # Branch comparisons use the ordinal as a signed ScriptNum.
    if len(values) > 128:
        raise ValueError("literal needs at most 128 query positions")
    return branch(0, len(values))


def lower(step, args, dsts, *, policy_op=policy_op):
    """Emit published RegScript bytes for one lifted operation."""
    op = step.op
    dst = dsts[0] if dsts else None
    a = args[0] if args else None
    b = args[1] if len(args) > 1 else None
    if op == "loop_literal":
        return indexed_literal(dst, step.param)
    if op == "read_num":
        return read_field(dst)
    if op == "read":
        return emit(Op.READ, dst, step.param)
    if op == "unsigned_sub":
        return (policy_op(PolicyOp.LT, AUX, a, b) + policy_op(PolicyOp.NOT, AUX, AUX)
                + policy_op(PolicyOp.VERIFY, 0, AUX) + policy_op(PolicyOp.SUB, dst, a, b))
    if op == "uint_le":
        return vector(Op.JOIN, dst, a, ZERO)
    if op in ("add", "sub", "lt", "and"):
        return policy_op({"add": PolicyOp.ADD, "sub": PolicyOp.SUB, "lt": PolicyOp.LT,
                          "and": PolicyOp.AND}[op], dst, a, b)
    if op == "mul":
        return policy_op(PolicyOp.MUL, dst, AUX, a, b)
    if op in ("ge", "le"):
        operands = (a, b) if op == "ge" else (b, a)
        return policy_op(PolicyOp.LT, dst, *operands) + policy_op(PolicyOp.NOT, dst, dst)
    if op == "not":
        return policy_op(PolicyOp.NOT, dst, a)
    if op == "verify":
        return policy_op(PolicyOp.VERIFY, 0, a)
    if op in ("equal", "num_equal"):
        return (policy_op(PolicyOp.EQUAL if op == "equal" else PolicyOp.NUMEQUAL, AUX, a, b)
                + policy_op(PolicyOp.VERIFY, 0, AUX))
    if op == "hash_field":
        return policy_op(PolicyOp.ADD, dst, a, EMPTY)
    if op == "sha":
        return vector(Op.HASH, dst, *args)
    if op == "cat":
        size = step.outputs[0].limit
        if size is not None and size > MAX_ITEM:
            raise ValueError("oversized GSR concatenation")
        return vector(Op.JOIN, dst, a, b)
    if op == "ordered_hash":
        return (policy_op(PolicyOp.NOT, AUX, a)
                + policy_if(AUX, vector(Op.HASH, dst, b, args[2]),
                            vector(Op.HASH, dst, args[2], b)))
    if op == "swap_if":
        x, y = dsts
        c = args[2]
        return (policy_op(PolicyOp.NOT, AUX, a)
                + policy_if(AUX, policy_op(PolicyOp.MOVE, x, b) + policy_op(PolicyOp.MOVE, y, c),
                            policy_op(PolicyOp.MOVE, x, c) + policy_op(PolicyOp.MOVE, y, b)))
    if op == "subtract_if_ge":
        return (policy_op(PolicyOp.MOVE, dst, a)
                + policy_op(PolicyOp.NOT, AUX, args[2])
                + policy_if(AUX, b"", policy_op(PolicyOp.SUB, dst, a, b)))
    if op == "slice":
        return slice_bytes(dst, a, step.param, step.outputs[0].limit)
    if op == "reverse":
        return policy_op(PolicyOp.BYTEREV, dst, a)
    if op == "bit_window":
        return as_big_endian(a, 4) + policy_op(PolicyOp.MOVE, dst, AUX)
    if op == "bit":
        return (slice_bits(dst, a, 31 - step.param, 1, 1)
                + policy_op(PolicyOp.BOOLOR, dst, dst, EMPTY))
    if op == "low_bits":
        return slice_bits(dst, a, 32 - step.param, step.param, 4) + policy_op(PolicyOp.BYTEREV, dst, dst)
    if op == "mod":
        modulus = unsigned_le(step.inputs[1].literal)
        value = step.inputs[0]
        limit = unsigned_le(value.literal) if value.literal is not None else value.limit
        if limit < modulus:
            return b"" if dst == a else policy_op(PolicyOp.MOVE, dst, a)
        if modulus != P:
            bits = modulus.bit_length() - 1
            return (as_big_endian(a, 4) + slice_bits(dst, AUX, 32 - bits, bits, 4)
                    + policy_op(PolicyOp.BYTEREV, dst, dst))
        if limit >= P * 2:
            if limit >= 1 << 62:
                raise ValueError("M31 fold expects an input below 2^62")
            fold = (as_big_endian(a, 8) + slice_bits(TMP, AUX, 2, 31, 4)
                    + policy_op(PolicyOp.BYTEREV, TMP, TMP)
                    + policy_op(PolicyOp.AND, dst, a, PRIME)
                    + policy_op(PolicyOp.ADD, dst, dst, TMP))
        else:
            fold = b"" if dst == a else policy_op(PolicyOp.MOVE, dst, a)
        return (fold + policy_op(PolicyOp.LT, AUX, dst, PRIME)
                + policy_if(AUX, b"", policy_op(PolicyOp.SUB, dst, dst, PRIME)))
    if op == "unsigned_bytes":
        # Remove the sign-padding byte exactly in the intervals where
        # positive ScriptNum includes one. The GSR relation uses raw LE here.
        code = policy_op(PolicyOp.ADD, dst, a, EMPTY)
        for width in range(1, step.param + 1):
            code += policy_const(AUX, encode_script_num(1 << (8 * width - 1)))
            code += policy_op(PolicyOp.LT, TMP, a, AUX)
            code += policy_const(AUX, encode_script_num(1 << (8 * width)))
            code += policy_op(PolicyOp.LT, AUX, a, AUX)
            code += policy_op(PolicyOp.NOT, TMP, TMP)
            code += policy_op(PolicyOp.BOOLAND, TMP, TMP, AUX)
            code += policy_if(TMP, slice_bytes(dst, dst, 0, width))
        return code
    raise ValueError(f"unsupported lifted operation: {op}")


def compile_profile(compiled, *, page_bytes=DEFAULT_PAGE_BYTES, read_loops=False):
    """Return program bytes, core operation bytes and peak spill cells."""
    registers = RegisterCompiler(optimize(lift(compiled)), page_bytes, read_loops=read_loops)
    registers.compile()
    registers.finish()
    return bytes(registers.code), registers.operations, registers.peak

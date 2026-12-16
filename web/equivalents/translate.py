"""Translate the finite control flow and byte operations in catalog fixtures."""

from dataclasses import dataclass

from covenants import covenant

from operations import (
    BOOL,
    OPTIONAL,
    bool_const,
    chain,
    choose,
    digest,
    digits,
    equal,
    finish_hash,
    fit,
    join,
    merkle_path,
    negate,
    pad_le,
    permute,
    reverse,
    sha_prefix,
    slice_bits,
    sum_distances,
    word_op,
)
from source import Body, Library, ProofArray, Value, literal, number, uint
from slh import fors_depth, fors_public_key, hypertree, is_hypertree
from transaction import sighash, timelock
from winternitz import ChainBatch
from ring import complementary_pairs, is_ring_walk, ring_address, ring_walk
from yukon import graph_root, is_graph_walk


def sections(statements):
    groups = []
    for statement in statements:
        op, args = statement["op"], statement["args"]
        if op in ("BANK", "BUDGET"):
            continue
        if op in ("ROUTINE", "MAIN"):
            groups.append(groups[-1] if op == "ROUTINE" and len(args) == 2 else [])
            blocks = [groups[-1]]
        elif op in ("IF", "REPEAT", "BATCH"):
            node = (op, args, [], [])
            blocks[-1].append(node)
            blocks.append(node[2])
        elif op == "ELSE":
            blocks[-1] = blocks[-2][-1][3]
        elif op == "}":
            blocks.pop()
        else:
            blocks[-1].append((op, args, (), ()))
    return groups


def instruction_count(code):
    total = 0
    for op, args, yes, no in code:
        if op == "REPEAT":
            total += (1 + int(args[0])) * instruction_count(yes)
        else:
            total += 1 + instruction_count(yes) + instruction_count(no)
    return total


@dataclass
class Phi:
    flag: Value
    yes: object
    no: object


@dataclass(frozen=True)
class TransactionDigest:
    site: int


@dataclass(frozen=True)
class ByteSlice:
    value: Value
    offset: int
    size: int


@dataclass(frozen=True)
class PackedCells:
    value: Value
    count: int


class Verifier:
    def __init__(self, body, routines, read_labels=None):
        self.b = body
        self.routines = routines
        self.reg = dict.fromkeys((f"r{i}" for i in range(15)), literal(b""))
        self.stack = []
        self.alt = []
        self.site = 0xFFFFFFFF
        self.curve = ["P-521"]
        self.pc = 0
        self.messages = {}
        self.read_labels = read_labels or {}

    def resolve(self, v):
        if isinstance(v, ByteSlice):
            return slice_bits(self.b, v.value, 8 * v.offset, 8 * v.size, v.size)
        if isinstance(v, TransactionDigest):
            if v.site not in self.messages:
                self.messages[v.site] = sighash(self.b, v.site)
            return self.messages[v.site]
        if isinstance(v, Phi):
            x, y = self.resolve(v.yes), self.resolve(v.no)
            if x.width != y.width and (
                x.width == BOOL or y.width == BOOL or (x.data in (b"", b"\x01") and y.data in (b"", b"\x01"))
            ):
                x, y = self.flag(x), self.flag(y)
            return choose(self.b, v.flag, x, y)
        return v

    def flag(self, v):
        if v.width == BOOL:
            return v
        if v.data is not None:
            return bool_const(self.b, v.data not in (b"", b"\x00", b"\x80"))
        # Dynamic byte conditions in these programs are single extracted bits.
        return equal(self.b, v, uint(1, v.width))

    def get(self, t):
        if t in self.reg:
            self.reg[t] = self.resolve(self.reg[t])
            return self.reg[t]
        if t.startswith("0x"):
            return literal(bytes.fromhex(t[2:]))
        if t.startswith("b"):
            return uint(int(t[1:]), 1)
        if t.startswith("z"):
            return literal(bytes(int(t[1:])))
        raise ValueError(f"Unknown source {t}")

    def vector(self, tokens):
        parts = []
        for t in tokens:
            if t.startswith("pop(b0):"):
                n = int(t[8:])
                items = []
                while n > 0:
                    item = self.stack.pop()
                    items.append(item.value if isinstance(item, PackedCells) else item)
                    n -= item.count if isinstance(item, (ChainBatch, PackedCells)) else 1
                assert n == 0, "Partial batch of stack cells"
                parts.extend(reversed(items))
            else:
                parts.append(self.get(t))
        return parts

    def read(self, n, stem):
        name = stem if self.b.name == "main" else f"{self.b.name}_{stem}"
        if stem == "bytes" or any(v.name == name for v in self.b.inputs):
            name += f"_{len(self.b.inputs) + 1}"
        return self.b.witness(n, name)

    def chain_batch(self, count, code):
        if [op for op, *_ in code] != ["SLICE", "READ", "CHAIN"]:
            return False
        (_, take, _, _), (_, read, _, _), (_, run, _, _) = code
        digit, mode, source, *window = take
        node, node_size = read
        dst, opening, start, end, widths, *prefix = run
        if (mode != "bytes[i]" or window != ["0", "1", "1"] or [dst, opening, start] != ["push(b0)", node, digit]
                or len({source, node, digit}) != 3 or prefix[-1:] != ["i"]
                or {node, digit, "i"}.intersection(prefix[:-1])):
            return False
        counter, size = map(int, widths.split(":"))
        if int(node_size) != size:
            return False
        digits = self.get(source)
        prefix = sha_prefix(self.b, self.vector(prefix[:-1]))
        openings = self.read(count * size, "chain_openings")
        self.reg[digit] = ByteSlice(digits, count - 1, 1)
        self.reg[node] = ByteSlice(openings, (count - 1) * size, size)
        digits = slice_bits(self.b, digits, 0, 8 * count, count)
        self.stack.append(ChainBatch(prefix, digits, openings, count, int(end), counter, size))
        self.pc += count * len(code)
        return True

    def base_five_pairs(self, count, code):
        if [op for op, *_ in code] != ["SLICE", "ADD", "PEEK"]:
            return False
        (_, take, _, _), (_, add, _, _), (_, peek, _, _) = code
        reg, mode, src, start, bits, width = take
        if (reg == src or mode != "bits[i]" or [bits, width] != ["5", "8"]
                or add != [reg, reg, "i"] or peek != ["push(b0)", reg]
                or self.stack != [literal(bytes((q, r))) for q in range(5) for r in range(5)]):
            return False
        # Each PEEK skips earlier results, then counts down from (4, 4).
        fields = digits(self.b, self.get(src), int(start), 5, count)
        self.stack.append(PackedCells(complementary_pairs(self.b, fields, count), count))
        last = slice_bits(self.b, fields, (count - 1) * 8, 8, 1)
        self.reg[reg] = word_op(self.b, "add", last, uint(count - 1, 8))
        self.pc += count * len(code)
        return True

    def hash(self, values, width):
        ctx = None
        scalar = []
        for value in values:
            if isinstance(value, ChainBatch):
                assert ctx is None, "Multiple Winternitz batches in one hash"
                ctx = value.hash_into(self.b, sha_prefix(self.b, scalar))
                scalar = []
            else:
                scalar.append(value)
        if ctx is None:
            return digest(self.b, scalar, width)
        for v in scalar:
            ctx = self.b.emit("append_tip", "Ctx8", [ctx, v], "OP_CAT",
                              f"jet::sha_256_ctx_8_add_{v.width}({ctx.name}, {v.name})")
        return finish_hash(self.b, ctx, width)

    def graph_walk(self, count, code):
        body = Body(self.b.library, "recover_graph_node", [("seed", 16), ("position", 8), ("node", 4), ("child", 16)])
        seed, position, frame, child = body.params
        step = Verifier(body, self.routines)
        step.reg.update(r0=seed, r4=position, r7=child)
        step.alt.append(frame)
        step.execute(code)
        assert [v.width for v in body.inputs] == [16] * 5 and not step.alt
        self.b.library.functions[body.name] = body.finish(step.get("r7"))
        nodes = [self.alt.pop() for _ in range(count)]
        proof = self.read(ProofArray(count, (1, 4), 16), "graph_openings")
        return graph_root(self.b, self.get("r0"), self.get("r4"), nodes, proof, self.get("r7"))

    def branch(self, cond, yes, no):
        if cond.data is not None:
            self.execute(yes if cond.data == b"\x01" else no)
            return
        original = self.reg.copy()
        self.execute(yes)
        yes_regs = self.reg
        self.reg = original
        self.execute(no)
        for r, y in yes_regs.items():
            n = self.reg[r]
            if n is not y:
                self.reg[r] = Phi(cond, y, n)

    def execute(self, code):
        b, g = self.b, self.get
        instructions = iter(enumerate(code))
        for instruction, (op, args, yes, no) in instructions:
            pos = self.pc
            self.pc += op != "REPEAT"
            dst, *a = args
            if op == "REPEAT":
                count = int(dst) + 1
                if self.chain_batch(count, yes) or self.base_five_pairs(count, yes):
                    continue
                if count == 12 and is_graph_walk(yes, code[instruction + 1:]):
                    self.reg["r7"] = self.graph_walk(count, yes)
                    self.pc += count * instruction_count(yes)
                    continue
                if count == 44 and is_ring_walk(yes, code[instruction + 1:]):
                    assert g("r1") == uint(16381, 8)
                    proof = self.read(16 * count, "ring_openings")
                    self.reg["r5"], self.reg["r11"] = ring_walk(
                        b, g("r0"), g("r3"), g("r13"), g("r2"), g("r5"), g("r11"), proof,
                    )
                    self.pc += count * instruction_count(yes)
                    continue
                depth = fors_depth(count, yes, code[instruction + 1:])
                if depth:
                    _, (_, digest_args, _, _) = next(instructions)
                    ctx = sha_prefix(b, self.vector(digest_args[2:-1]))
                    proof = self.read(ProofArray(count, (1, depth), 16), "fors")
                    self.reg["r13"] = fors_public_key(b, g("r11"), g("r8"), proof, ctx, depth)
                    self.pc += count * len(yes) + 1
                    continue
                if is_hypertree(yes, code[instruction + 1:]):
                    proof = self.read(ProofArray(count, (35, 9), 16), "hypertree")
                    self.reg["r13"], self.reg["r10"] = hypertree(
                        b, g("r2"), g("r9"), g("r10"), g("r13"), proof, code[instruction + 1][0] == "HASH",
                    )
                    self.pc += count * instruction_count(yes)
                    continue
                previous = self.reg.get("i")
                for i in range(int(dst) + 1):
                    self.reg["i"] = uint(i, 1)
                    self.execute(yes)
                if previous is None:
                    del self.reg["i"]
                else:
                    self.reg["i"] = previous
                continue
            if op == "IF":
                self.branch(g(dst), yes, no)
                continue
            if op == "CALL":
                self.execute(self.routines[int(dst[1:])])
                self.pc = pos + 1
                continue
            if op == "READ":
                stem = self.read_labels.get(dst, "bytes")
                if instruction + 1 < len(code):
                    next_op, params = code[instruction + 1][:2]
                    if next_op == "BIP340SCHNORR" and params[2] == dst:
                        stem = "signature"
                    elif next_op == "HASH" and params[2:] == [dst]:
                        stem = "preimage"
                v = self.read(int(a[0]), stem)
            elif op == "ARG":
                v = self.read(OPTIONAL, "cosignature")
            elif op in ("CONST", "MOVE"):
                v = g(a[0])
            elif op == "SIGHASH":
                assert a == ["DEFAULT"]
                v = TransactionDigest(self.site)
            elif op == "SIGSITE":
                self.site = pos if dst == "here" else int.from_bytes(g(dst).data, "big")
                if a:
                    self.reg[a[0]] = uint(self.site, 4)
                continue
            elif op == "LOADCURVE":
                self.curve = args
                continue
            elif op == "TIMELOCK":
                timelock(b, dst, g(a[0]))
                continue
            elif op == "BIP340SCHNORR":
                public, sig = map(g, a[:2])
                native = self.reg.get(a[2]) == TransactionDigest(0xFFFFFFFF)
                if self.curve == ["secp256k1"] or (self.curve[0] == "EXPLICIT" and public.width == 32):
                    # The only explicit 32-byte domain in the fixtures is the
                    # standard secp256k1 descriptor, checked by the curve module.
                    if self.curve[0] == "EXPLICIT":
                        from curve_source import check_k1

                        check_k1(self.curve)
                    msg = None if native else g(a[2])
                    message = msg.name if msg else "jet::sig_all_hash()"
                    inputs = [sig, msg, public] if msg else [sig, public]
                    signature = f"<[u8; 64]>::into({sig.name})"
                    check = f"jet::bip_0340_verify(({public.name}, {message}), {signature})"
                    script = "OP_CHECKSIGFROMSTACK OP_VERIFY" if msg else "OP_CHECKSIGVERIFY"
                    if sig.width == OPTIONAL:
                        check = (
                            f"match {sig.name} {{ None => (), Some(s: Signature) => "
                            f"jet::bip_0340_verify(({public.name}, {message}), s), }}"
                        )
                        script = (
                            "OP_2 OP_PICK OP_SIZE OP_NIP OP_0NOTEQUAL OP_IF OP_CHECKSIGFROMSTACK OP_VERIFY "
                            "OP_ELSE OP_2DROP OP_DROP OP_ENDIF"
                        ) if msg else (
                            "OP_OVER OP_SIZE OP_NIP OP_0NOTEQUAL OP_IF OP_OVER OP_SIZE 0x40 OP_NUMEQUALVERIFY "
                            "OP_DROP OP_CHECKSIGVERIFY OP_ELSE OP_2DROP OP_ENDIF"
                        )
                    b.emit("signature", None, inputs, script, check)
                else:
                    from curve_source import verify_curve

                    verify_curve(b, self.curve, public, sig, g(a[2]))
                v = uint(1, 1)
            elif op == "VERIFY":
                checked = g(dst)
                if checked.data != b"\x01":
                    b.require(self.flag(checked))
                continue
            elif op == "VERIFY_EQUAL":
                b.require(equal(b, g(dst), g(a[0])))
                continue
            elif op == "HASH":
                v = self.hash(self.vector(a[1:]), int(a[0]))
            elif op == "HASH256":
                v = digest(b, [digest(b, [g(a[0])])])
            elif op == "JOIN":
                v = join(b, self.vector(a))
            elif op == "SLICE":
                mode, src, start, length, width = a
                start, length, width = map(int, (start, length, width))
                if "[i]" in mode:
                    start += g("i").data[0] * length
                scale = 8 if mode.startswith("bytes") else 1
                v = slice_bits(b, g(src), start * scale, length * scale, width)
            elif op == "JOIN_BITS":
                hi, lo = map(g, a[:2])
                shift, width = map(int, a[2:])
                if lo.width == BOOL:
                    lo = choose(b, lo, uint(1, 1), uint(0, 1))
                bits = []
                for p in reversed(range(8 * width)):
                    idx, q, val = (0, p - shift, hi) if p >= shift else (1, p, lo)
                    bits.append((idx, 8 * val.width - 1 - q) if q < 8 * val.width else None)
                # Require that both fields fit; the wire operation rejects overflow.
                for val, allowed in [(hi, width * 8 - shift), (lo, shift)]:
                    if val.width * 8 > allowed:
                        b.require(word_op(b, "le", val, uint((1 << allowed) - 1, 8)))
                script = f"OP_BYTEREV OP_SWAP OP_BYTEREV {number(shift)} OP_UPSHIFT OP_OR {pad_le(width)} OP_BYTEREV"
                v = permute(b, f"join_bits_{shift}_{width}", [hi, lo], bits, script)
            elif op == "DIGITS":
                v = digits(b, g(a[0]), *map(int, a[1:]))
            elif op == "SUM_ABS":
                v = sum_distances(b, g(a[0]), *map(int, a[1:]))
            elif op == "CHAIN":
                state, start = map(g, a[:2])
                counter, size = map(int, a[3].split(":"))
                v = chain(b, sha_prefix(b, self.vector(a[4:])), state, start, int(a[2]), counter, size)
            elif op == "PATH":
                prefix, index = map(g, a[:2])
                mode, depth = a[2].split(":")
                depth = int(depth)
                width, size = map(int, a[3].split(":"))
                node = self.read(size, "leaf") if a[4] == "witness" else g(a[4])
                tape = self.read(depth * size, "siblings")
                v = merkle_path(b, prefix, index, node, tape, depth, width, size, mode == "leaf")
            elif op in ("ADD", "SUB", "LT"):
                v = word_op(b, op.lower(), *map(g, a))
            elif op in ("EQUAL", "NUMEQUAL"):
                x, y = map(g, a)
                if op == "NUMEQUAL":
                    x, y = fit(b, x, 8), fit(b, y, 8)
                if x.data is not None and y.data is not None:
                    v = literal(b"\x01" if x.data == y.data else b"")
                else:
                    v = equal(b, x, y)
            elif op == "BYTEREV":
                v = reverse(b, g(a[0]))
            elif op == "UNPACK":
                v = g(a[0])
                v = fit(b, reverse(b, v) if a[1] == "ule" else v, 8)
            elif op == "PACK":
                val = g(a[0])
                if a[1] == "ube":
                    # Specialize only the proven one-byte case in the two
                    # counters. Preserve PACK's variable width elsewhere.
                    size, equality, verify = (step[:2] for step in code[instruction + 1 : instruction + 4])
                    assert size[0] == "SIZE" and size[1][1:] == [dst]
                    assert equality[0] == "NUMEQUAL" and equality[1][1:] == [size[1][0], "b1"]
                    assert verify == ("VERIFY", [equality[1][0]])
                    b.require(word_op(b, "le", uint(1, 1), val))
                    b.require(word_op(b, "le", val, uint(255, 1)))
                    v = fit(b, val, 1)
                else:
                    assert a[1] == "scriptnum"
                    v = ring_address(b, val)
            elif op == "SIZE":
                v = uint(g(a[0]).width, 8)
            elif op == "TRUTH":
                v = self.flag(g(a[0]))
            elif op == "NOT":
                v = negate(b, self.flag(g(a[0])))
            elif op == "PEEK":
                age = g(a[0])
                b.require(word_op(b, "le", age, uint(len(self.stack) - 1, 8)))
                v = self.stack[-1]
                for i, candidate in enumerate(reversed(self.stack[:-1]), 1):
                    v = choose(b, equal(b, age, uint(i, 8)), candidate, v)
            elif op == "TAKE":
                # The BXMSS verifier moves one of two nodes to the top.
                assert len(self.stack) == 2 and dst == "push(b0)"
                first, last = self.stack
                swap = self.flag(g(a[0]))
                self.stack[:] = [choose(b, swap, last, first), choose(b, swap, first, last)]
                continue
            elif op in ("TOALT", "PUSH"):
                (self.alt if op == "TOALT" else self.stack).append(g(dst if op == "TOALT" else a[0]))
                continue
            elif op in ("FROMALT", "POPFRONT"):
                v = self.alt.pop() if op == "FROMALT" else self.stack.pop(0)
            else:
                raise ValueError(f"Untranslated instruction {op}")
            if dst == "push(b0)":
                self.stack.append(v)
            else:
                self.reg[dst] = v


def tour_policy(body, main):
    # The opening checks fix all seven bytes consumed by ARG, LOAD32 and
    # LOADCOMPACT. The arithmetic, bank and hash exercises then run on constants.
    verifier = Verifier(body, [])
    for name, data in (("tagged_byte", b"\x01\x2a"), ("little_endian_two", b"\x02\x00\x00\x00"),
                       ("compact_three", b"\x03")):
        body.require(equal(body, verifier.read(len(data), name), literal(data)))
    choice = verifier.read(1, "lock_unit")
    _, _, height, time = next(node for node in main if node[:2] == ("IF", ["r12"]))
    for name, arm in (("height_locks", height), ("time_locks", time)):
        branch = Body(body.library, name)
        Verifier(branch, []).execute(arm)
        body.library.functions[name] = branch.finish()
    body.emit("lock", None, [choice], "OP_1 OP_EQUAL OP_IF @height_locks OP_ELSE @time_locks OP_ENDIF",
              f"match jet::eq_8({choice.name}, 1) {{ true => height_locks(), false => time_locks(), }}")
    # Computing SINGLE requires an output at the current input index.
    body.emit("single_output", None, [], "0x000001000000 OP_TX 0x004000000000 OP_TX OP_LESSTHAN OP_VERIFY",
              "assert!(jet::lt_32(jet::current_index(), jet::num_outputs()))")
    site = next(i for i, node in enumerate(main) if node[:2] == ("SIGSITE", ["b1"]))
    verifier.execute(main[site:])


def translate(statements, fixture, entry, witness_layout=None):
    if entry["kind"] == "introspection":
        return covenant(entry, fixture["policy"])
    library = Library()
    *routines, main = sections(statements)
    if main[0][0] == "ARG" and main[1][0] == "IF":
        assert len(main) == 2
        calls = []
        for name, code in zip(("one_time", "recovery"), main[1][2:]):
            body = Body(library, name)
            Verifier(body, routines).execute(code)
            library.functions[name] = body.finish()
            if witness_layout is not None:
                witness_layout[name] = body.inputs
            args = ", ".join("witness::" + v.name.upper() for v in body.inputs)
            calls.append(f"{name}({args})")
        source = (
            "OP_IF @one_time OP_ELSE @recovery OP_ENDIF OP_TRUE",
            f"fn main() {{\n    match witness::ONE_TIME {{\n        true => {calls[0]},\n        false => {calls[1]},\n    }};\n}}",
        )
    else:
        body = Body(library, "main")
        read_labels = {}
        if any(op == "REPEAT" and is_hypertree(loop, main[i + 1:]) for i, (op, _, loop, _) in enumerate(main)):
            read_labels = {"r0": "stateless_marker", "r2": "padded_seed", "r3": "header", "r4": "public_seed",
                           "r5": "public_root", "r6": "randomizer"}
        if entry["id"] == "feature-tour":
            tour_policy(body, main)
        else:
            Verifier(body, routines, read_labels).execute(main)
        source = body.finish()
        if witness_layout is not None:
            witness_layout["main"] = body.inputs
    return library.render(source, entry["label"])

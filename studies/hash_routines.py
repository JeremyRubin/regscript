"""Compile SHA2-128s with the routine table and experimental SHA-256 continuation."""
from argparse import ArgumentParser
from dataclasses import dataclass
from functools import partial
from hashlib import sha256
import json
from pathlib import Path
import sys
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "demo"))
import indexed_hash
import register_vm as vm
from fips205_spend import make_p2mr_transaction
from register_fips205 import (BYTE_UNITS, INDEX_BY_ITERATION, ITERATION, Reg as R,
                              _metadata, byte, emit, stack_program, static_repeat, zeros)
from register_policy import PolicyOp as P
from register_stream import witness_stream
from register_vm import Op, STACK_DEST, hash_widths, policy_const, policy_if, policy_op, stack_items
from script_vm import ScriptFailure, serialize_witness
from hash_midstate import Transcript

CTX = R.ROOTS  # The stack holds the collected roots in this ISA.
H = R.HEADER  # PATH height or WOTS lane address.
FLAG = R.INNER
INDEX = R.METADATA
ADDR = R.SIGHASH
N = R.NODE
S = STACK_DEST
I = ITERATION
U = BYTE_UNITS
J = INDEX_BY_ITERATION


def leb(n):
    out = bytearray()
    while n > 127:
        out.append(128 | (n & 127))
        n >>= 7
    out.append(n)
    return bytes(out)


def vec(op, dst, *sources):
    return emit(op, dst, len(sources), *sources)


def join(dst, *sources):
    return vec(Op.JOIN, dst, *sources)


def move(dst, src):
    return policy_op(P.MOVE, dst, src)


def word_slice(dst, src, off, size, width):
    return emit(Op.SLICE, dst, src, off, size, width)


@dataclass(frozen=True)
class Variant:
    name: str
    chain: str   # native, guard, chunks
    path: str    # native, inline, shared
    midstate: bool = True
    table: bool = True


VARIANTS = (
    Variant("flat_baseline", "native", "native", False, False),
    Variant("table_baseline", "native", "native", False),
    Variant("table_baseline_midstate", "native", "native"),
    Variant("path_inline", "native", "inline"),
    Variant("path_shared", "native", "shared"),
    Variant("chain_guard", "guard", "native"),
    Variant("chain_chunks", "chunks", "native"),
    Variant("both_guard", "guard", "inline"),
    Variant("both_inline", "chunks", "inline"),
    Variant("both_shared", "chunks", "shared"),
    Variant("shared_schedule", "guard", "phases"),
    Variant("chain_range", "range", "native"),
    Variant("both_range", "range", "inline"),
    Variant("range_schedule", "range", "phases"),
    Variant("both_shared_plain", "chunks", "shared", False),
)


class Compiler:
    def __init__(self, variant, semantic_twin):
        self.v = variant
        self.twin = semantic_twin
        self.defs = []

    def definition(self, body):
        self.defs.append(body)
        return leb(len(self.defs) + 1)

    def digest(self, dst, *tail, width=16):
        if not self.v.midstate:
            return emit(Op.HASH, dst, width, len(tail) + 1, R.PADDED_SEED, *tail)
        if self.twin:
            return emit(Op.HASH, dst, width, len(tail) + 1, CTX, *tail)
        return emit(8, dst, CTX, width, len(tail), *tail)

    def init(self, key):
        metadata = _metadata(key, True)
        if self.v.midstate:
            # Compute the shared context as soon as the 64-byte seed is
            # read. The metadata commitment covers the very same block.
            first_hash = emit(Op.HASH, R.INNER, 32, 2, R.PADDED_SEED, R.HEADER)
            offset = len(emit(Op.READ, R.PADDED_SEED, 64) + emit(Op.READ, R.HEADER, 64))
            assert metadata[offset:offset + len(first_hash)] == first_hash
            metadata = (metadata[:offset] + vec(Op.JOIN if self.twin else 2, CTX, R.PADDED_SEED)
                        + self.digest(R.INNER, R.HEADER, width=32) + metadata[offset + len(first_hash):])
        code = (metadata + emit(Op.READ, R.R, 16) + emit(Op.SIGHASH, R.SIGHASH, 0)
                + emit(Op.HASH, R.INNER, 32, 3, R.R, R.HEADER, R.SIGHASH)
                + emit(Op.HASH, R.DIGEST, 30, 4, R.R, R.SEED, R.INNER, zeros(4))
                + word_slice(R.TREE, R.DIGEST, 170, 54, 8)
                + word_slice(R.KEYPAIR, R.DIGEST, 231, 9, 4))
        return code

    def path_prefix(self, *address):
        head = (R.PADDED_SEED,) if self.v.path == "native" else ()
        return join(R.PREFIX, *head, *address)

    def fold(self, count, *, shared):
        # Stack the node and its sibling. TAKE bit(index,0) orders them.
        state = (move(S, N) + emit(Op.READ, S, 16) + word_slice(FLAG, INDEX, 31, 1, 8)
                 + policy_op(P.TAKE, S, FLAG) + word_slice(INDEX, INDEX, 0, 31, 4))
        if shared:
            state += policy_op(P.ADD, H, H, byte(1)) + emit(Op.JOIN_BITS, ADDR, H, INDEX, 32, 8)
            state += self.digest(N, R.PREFIX, ADDR, stack_items(2))
        else:
            # Packed constants 1..12. One indexed 4-bit slice yields BE32(height).
            state += word_slice(H, J | R.PUBLIC_ROOT, 0, 4, 4)
            state += self.digest(N, R.PREFIX, H, INDEX, stack_items(2))
        return static_repeat(count, state)

    def fors_start(self):
        return self.path_prefix(byte(0), R.TREE, byte(3), R.KEYPAIR)

    def fors_index(self, dst):
        return (word_slice(R.INDICES, J | R.DIGEST, 0, 12, 2)
                + emit(Op.JOIN_BITS, dst, I, R.INDICES, 12, 4))

    def fors_leaf(self):
        return emit(Op.READ, N, 16) + self.digest(N, R.PREFIX, zeros(4), INDEX, N)

    def fors_roots(self):
        return self.digest(N, byte(0), R.TREE, byte(4), R.KEYPAIR, zeros(8), stack_items(14))

    def layer(self, layer_number=I):
        native = self.v.chain == "native"
        base = (R.PADDED_SEED,) if native else ()
        lane_padding = () if self.v.chain == "chunks" else (zeros(3),)
        code = join(R.PREFIX, *base, layer_number, R.TREE, byte(0), R.KEYPAIR, *lane_padding)
        code += (emit(Op.DIGITS, R.INDICES, N, 0, 4, 32) + emit(Op.SUM_ABS, INDEX, R.INDICES, 15, 2)
                 + emit(Op.DIGITS, INDEX, INDEX, 4, 4, 3) + join(R.INDICES, R.INDICES, INDEX))
        chain = (word_slice(INDEX, U | J | R.INDICES, 0, 1, 1 if native else 8)
                 + emit(Op.READ, R.R, 16))
        if native:
            chain += emit(Op.CHAIN, S, R.R, INDEX, 15, hash_widths(4, 16), 2, R.PREFIX, I)
        elif self.v.chain in ("guard", "range"):
            chain += join(H, R.PREFIX, I, zeros(3))
            step = self.digest(R.R, H, I, R.R)
            if self.v.chain == "range":
                from hash_routines_range import for_range
                chain += for_range(INDEX, 15, step)
            else:
                test = policy_op(P.LT, FLAG, I, INDEX)
                chain += static_repeat(15, test, policy_if(FLAG, b"", step))
            chain += move(S, R.R)
        else:
            # The four low bits of (15 - start) complement the digit's bits.
            # Run its 8/4/2/1 groups in order. INDEX holds the original digit
            # throughout; ADDR combines the BE32 lane and live BE32 round.
            chain += emit(Op.JOIN_BITS, ADDR, I, INDEX, 32, 8)
            for bit in range(4):
                count = 8 >> bit
                chain += word_slice(FLAG, INDEX, 60 + bit, 1, 1) + policy_op(P.TRUTH, FLAG, FLAG)
                step = self.digest(R.R, R.PREFIX, ADDR, R.R)
                if count > 1:
                    step = static_repeat(count, step, policy_op(P.ADD, ADDR, ADDR, byte(1)))
                chain += policy_if(FLAG, b"", step)
            chain += move(S, R.R)
        code += static_repeat(35, chain)
        code += self.digest(N, layer_number, R.TREE, byte(1), R.KEYPAIR, zeros(8), stack_items(35))
        return code + self.path_prefix(layer_number, R.TREE, byte(2), zeros(4))

    def phased_schedule(self, key):
        # In visits 0..13 fold one FORS tree; in 14..20 fold one XMSS tree.
        # The full-program table stores one copy of the Merkle step.
        start = self.definition(self.init(key) + self.fors_start())
        phase = R.SEED
        layer = R.DIGEST
        prepare_fors = self.fors_index(INDEX) + self.fors_leaf()
        prepare_xmss = (policy_op(P.EQUAL, FLAG, I, byte(14)) + policy_if(FLAG, self.fors_roots())
                        + policy_op(P.SUB, layer, I, byte(14)) + word_slice(layer, U | layer, 7, 1, 1)
                        + self.layer(layer) + move(INDEX, R.KEYPAIR))
        prepare = self.definition(policy_op(P.LT, phase, I, byte(14)) + policy_if(phase, prepare_fors, prepare_xmss)
                                  + move(H, zeros(8)))
        # H counts completed levels. The first nine execute for both schemes.
        # Only FORS executes the last three.
        group = (policy_op(P.LT, FLAG, H, byte(9)) + policy_op(P.BOOLOR, FLAG, FLAG, phase)
                 + policy_if(FLAG, self.fold(3, shared=True)))
        fold = self.definition(static_repeat(4, group))
        leave_xmss = (word_slice(R.KEYPAIR, R.TREE, 55, 9, 4) + word_slice(R.TREE, R.TREE, 0, 55, 8)
                      + policy_op(P.EQUAL, FLAG, layer, byte(6))
                      + policy_if(FLAG, emit(Op.VERIFY_EQUAL, N, R.PUBLIC_ROOT)))
        finish = self.definition(policy_if(phase, move(S, N), leave_xmss))
        return start + bytes((0, 21)) + prepare + fold + finish

    def run(self, key):
        v = self.v
        if not v.table:
            return stack_program(key)
        if v.name == "table_baseline":
            schedule = self.definition(stack_program(key))
        elif v.path == "phases":
            schedule = self.phased_schedule(key)
        else:
            init = self.init(key) + self.fors_start()
            # The inline paths share a 12-nibble height table. The original
            # root is stored on the alternate stack until the final comparison.
            if v.path == "inline":
                init += policy_op(P.TOALT, 0, R.PUBLIC_ROOT) + policy_const(R.PUBLIC_ROOT, bytes.fromhex("123456789abc"))
            if v.path == "shared":
                init += static_repeat(14, self.fors_index(S))
                init_call = self.definition(init)
                start = policy_op(P.TAKE, INDEX, byte(13)) + self.fors_leaf() + move(H, zeros(8))
                start_call = self.definition(start)
                fold_call = self.definition(self.fold(3, shared=True))
                push_call = self.definition(move(S, N))
                schedule = init_call + 14 * (start_call + 4 * fold_call + push_call)
                schedule += self.definition(self.fors_roots())
            else:
                fors = self.fors_index(INDEX)
                if v.path == "native":
                    fors += emit(Op.PATH, S, R.PREFIX, INDEX, 140, hash_widths(4, 16), 255)
                else:
                    fors += self.fors_leaf() + self.fold(12, shared=False) + move(S, N)
                init += static_repeat(14, fors) + self.fors_roots()
                schedule = self.definition(init)
            layer = self.layer()
            tail = word_slice(R.KEYPAIR, R.TREE, 55, 9, 4) + word_slice(R.TREE, R.TREE, 0, 55, 8)
            check = emit(Op.VERIFY_EQUAL, N, R.PUBLIC_ROOT)
            if v.path == "inline":
                check = policy_op(P.FROMALT, R.PUBLIC_ROOT) + check
            if v.path == "shared":
                layer_call = self.definition(layer + move(INDEX, R.KEYPAIR) + move(H, zeros(8)))
                # Only the schedule can invoke the common three-level fold.
                # The final check must run once on the last layer.
                end_layer = policy_op(P.EQUAL, FLAG, I, byte(6)) + policy_if(FLAG, check)
                tail_call = self.definition(tail + end_layer)
                schedule += bytes([0, 7]) + layer_call + 3 * fold_call + tail_call
            else:
                if v.path == "native":
                    layer += emit(Op.PATH, N, R.PREFIX, R.KEYPAIR, 9, hash_widths(4, 16), N)
                else:
                    layer += move(INDEX, R.KEYPAIR) + self.fold(9, shared=False)
                # The layer loop has one textual WOTS chain. Inline the
                # outer seven visits when their encoded body fits REPEAT.
                if len(layer + tail) <= 255:
                    schedule += self.definition(static_repeat(7, layer + tail) + check)
                else:
                    end_layer = policy_op(P.EQUAL, FLAG, I, byte(6)) + policy_if(FLAG, check)
                    schedule += bytes([0, 7]) + self.definition(layer + tail + end_layer)
        return leb(len(self.defs)) + b"".join(bytes(2) + leb(len(body)) + body for body in self.defs) + schedule


def compile_program(key, name, *, semantic_twin=False):
    variant = next(v for v in VARIANTS if v.name == name)
    version = vm.ROUTINE_LEAF_VERSION if variant.table else vm.STACK_LEAF_VERSION
    return version, Compiler(variant, semantic_twin).run(key)


def sample():
    record = json.loads((ROOT / "demo/vectors/fips205_scalar_199_spend.json").read_bytes())
    key = bytes.fromhex(record["unpadded"]["public_key_hex"])
    msg = bytes.fromhex(record["unpadded"]["sighash_hex"])
    signature = bytes.fromhex(record["unpadded"]["signature_hex"])
    return key, msg, witness_stream(key, signature)


def reference(key, msg, data, name, *, messages=None):
    """Replay a length-matched ordinary-SHA program to check every full preimage.

    The lowered program never inspects the state bytes. Substituting their
    originating prefix and concatenating it at HASH gives the exact observable
    messages. The native experimental build separately executes compact states.
    """
    version, experimental = compile_program(key, name)
    _, twin = compile_program(key, name, semantic_twin=True)
    assert len(twin) == len(experimental)
    engine = vm
    if next(v.chain for v in VARIANTS if v.name == name) == "range":
        from hash_routines_range import range_vm
        engine = range_vm()
    tx = make_p2mr_transaction(twin, leaf_version=version)
    witness = serialize_witness([data, twin, tx.control_block])
    machine = engine._Machine([data], tx.context, tx.context.tapleaf_hash(twin), None,
                          vm.register_work_budget(len(witness)), research=False)
    # Corrections between the ordinary-SHA semantic twin's meter and the
    # cheaper prefix block and shorter vectors actually consumed by FINAL.
    work_saved = 0
    state_ops = final_ops = 0
    consumed = machine.segments
    continued = next(v.midstate for v in VARIANTS if v.name == name)

    def count_segments(reader, iteration):
        nonlocal work_saved, state_ops, final_ops
        pos = reader.pos
        selectors = reader.data[pos]
        parts = consumed(reader, iteration)
        if not continued:
            return parts
        if (reader.data[pos - 1] == (0x60 | CTX) and selectors == 1
                and reader.data[pos + 1] == R.PADDED_SEED):
            # JOIN copies 64 bytes (8 units); MIDSTATE charges one block
            # and one eight-segment group. Both pay identical traversal.
            state_ops += 1
            work_saved += 6
        elif (pos >= 2 and reader.data[pos - 2] >> 4 == Op.HASH and reader.data[pos - 1] in (16, 32)
              and reader.data[pos + 1] == CTX):
            # HASH traverses one more selector and one more expanded
            # segment, copies one more segment and compresses one more block.
            final_ops += 1
            work_saved += 1 + (selectors % 8 == 1) + 2 * (len(parts) % 8 == 1)
        return parts

    messages = [] if messages is None else messages
    traced = partial(Transcript, messages)
    with (patch.object(machine.auth, "digest", lambda flag: msg),
          patch.object(machine, "segments", count_segments),
          patch.object(engine, "sha256", traced), patch.object(indexed_hash, "sha256", traced)):
        if version == vm.ROUTINE_LEAF_VERSION:
            engine._run_routines(machine, twin, len(witness))
        else:
            if engine._scan_success(twin, 0, len(twin)):
                raise ValueError("unexpected success marker in reference")
            machine.run(twin, 0, len(twin))
        machine.finish()
    assert not continued or state_ops == 1
    remaining = machine.budget + work_saved
    return dict(bytes=len(experimental), dispatches=machine.dispatched, hash_calls=machine.calls,
                logical_blocks=machine.blocks, continuations=final_ops,
                work=vm.register_work_budget(len(witness)) - remaining,
                remaining=remaining, witness_bytes=len(witness))


def measurements():
    key, msg, data = sample()
    expected = None
    rows, fixtures = {}, {}
    for v in VARIANTS:
        messages = []
        row = reference(key, msg, data, v.name, messages=messages)
        if expected is None:
            expected = messages
        if messages != expected or row["hash_calls"] != len(expected):
            raise ValueError(f"{v.name} changed the SHA-256 transcript")
        for i in (128, len(data) - 1):
            changed = data[:i] + bytes([data[i] ^ 1]) + data[i+1:]
            try:
                reference(key, msg, changed, v.name)
            except ScriptFailure as error:
                if str(error) != "register equality failed":
                    raise
            else:
                raise ValueError(f"{v.name} accepted modified signature")
        version, code = compile_program(key, v.name)
        tx = make_p2mr_transaction(code, leaf_version=version)
        fixtures[v.name] = "\n".join([code.hex(), data.hex(), tx.control_block.hex(), "", msg.hex(),
                                      "2", "0", "4294967295", "normal", str(row["remaining"]), ""]).encode()
        rows[v.name] = row
    return rows, fixtures


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--4h", dest="four_h", action="store_true", help="round-trip and size the external ForHALF streams")
    args = parser.parse_args()
    rows, _ = measurements()
    if args.four_h:
        from tempfile import TemporaryDirectory
        sys.path.insert(0, str(ROOT / "studies" / "stark"))
        from ladder.parse import build_parser, encode
        from ladder.wire import decode
        key, _, _ = sample()
        with TemporaryDirectory() as tmp:
            encoder = build_parser(tmp)
            for name, row in rows.items():
                _, program = compile_program(key, name)
                stream = encode(program, encoder)
                if decode(stream) != program:
                    raise ValueError(f"{name} failed the external ForHALF round trip")
                row["four_h_bytes"] = len(stream)
    print(json.dumps(rows, indent=2))

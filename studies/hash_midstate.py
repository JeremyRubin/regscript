"""Compare the frozen CHAIN and PATH verifier to explicit HASH loops."""
from argparse import ArgumentParser
from collections import Counter
from contextlib import ExitStack
from functools import partial
from hashlib import sha256
from pathlib import Path
from subprocess import check_output, run
from tempfile import TemporaryDirectory, TemporaryFile
from time import process_time_ns
from unittest.mock import patch
import ctypes
import json
import statistics
import sys
import tarfile

BASELINE = "e93dc658776461b385918cf1ee5e535a7bd10746"
ROOT = Path(__file__).resolve().parents[1]


class Transcript:
    """Capture complete messages from both hashlib-style SHA interfaces."""

    def __init__(self, messages, data=b""):
        self.messages = messages
        self.data = data

    def copy(self):
        return Transcript(self.messages, self.data)

    def update(self, data):
        self.data += data

    def digest(self):
        self.messages.append(self.data)
        return sha256(self.data).digest()


def lower(op, dst, *args, emit, chains, paths, stateful):
    from register_fips205 import ITERATION, Reg as R, byte, static_repeat, zeros
    from register_vm import Op, PolicyOp as P, STACK_DEST, policy_if, policy_op, stack_items

    if op == Op.CHAIN and chains:
        state, digit, end, widths, n, prefix, lane = args
        if (end, widths, n, lane) != (15, 111, 2, ITERATION):
            raise ValueError("unexpected WOTS chain layout")
        lane_reg, skip = (3, 0) if stateful else (R.HEADER, R.INNER)
        return (policy_op(P.MOVE, lane_reg, ITERATION) +
                static_repeat(end, policy_op(P.LT, skip, ITERATION, digit),
                              policy_if(skip, b"", emit(Op.HASH, state, 16, 5, prefix,
                                                       lane_reg, zeros(3), ITERATION, state))) +
                policy_op(P.MOVE, dst, state))

    if op == Op.PATH and paths:
        prefix, source, mode, widths, node = args
        if widths != 111:
            raise ValueError("unexpected Merkle address or digest width")
        idx, height, side = R.METADATA, R.HEADER, R.INNER
        setup = policy_op(P.MOVE, idx, source)
        if node == 255:
            node = R.NODE
            setup += emit(Op.READ, node, 16)
        if mode & 128:
            setup += emit(Op.HASH, node, 16, 4, prefix, zeros(4), idx, node)
        fold = static_repeat(mode & 127,
            policy_op(P.MOVE, STACK_DEST, node), emit(Op.READ, STACK_DEST, 16),
            emit(Op.SLICE, side, idx, 31, 1, 1), policy_op(P.TAKE, STACK_DEST, side),
            emit(Op.SLICE, idx, idx, 0, 31, 4), policy_op(P.ADD, height, ITERATION, byte(1)),
            emit(Op.HASH, node, 16, 5, prefix, zeros(3), height, idx, stack_items(2)))
        return setup + fold + (policy_op(P.MOVE, dst, node) if dst != node else b"")
    return emit(op, dst, *args)


class Message(ctypes.Structure):
    _fields_ = [("data", ctypes.c_char_p), ("digest", ctypes.c_char_p),
                ("length", ctypes.c_size_t), ("chain_prefix", ctypes.c_size_t),
                ("shared_slot", ctypes.c_size_t), ("first_round", ctypes.c_bool)]


def prefix_benchmark(directory, iterations):
    binary = directory / "prefix_bench.so"
    flags = check_output(["pkg-config", "--cflags", "--libs", "libcrypto"], text=True).split()
    run(["cc", "-std=c11", "-O2", "-fPIC", "-shared", str(ROOT / "studies/hash_midstate_bench.c"),
         *flags, "-o", str(binary)], check=True)
    replay = ctypes.CDLL(str(binary)).replay_hashes
    replay.argtypes = [ctypes.POINTER(Message), ctypes.c_size_t, ctypes.c_char_p,
                       ctypes.c_size_t, ctypes.c_uint, ctypes.c_uint, ctypes.c_bool]

    def measure(messages, chains):
        # Only the first complete block is eligible. Keep the plan fixed for every timed run.
        counts = Counter(m[:64] for m in messages if len(m) >= 64)
        blocks = [block for block, count in counts.items() if count > 1]
        slots = {block: i + 1 for i, block in enumerate(blocks)}
        chain_info = [(0, False)] * len(messages)
        for start, end, prefix in chains:
            for i in range(start, end):
                if not messages[i].startswith(prefix):
                    raise ValueError("CHAIN prefix does not match its recorded preimage")
                chain_info[i] = (len(prefix), i == start)
        rows = (Message * len(messages))(*(
            Message(m, sha256(m).digest(), len(m), n, slots.get(m[:64], 0), first)
            for m, (n, first) in zip(messages, chain_info, strict=True)))
        args = rows, len(rows), b"".join(blocks), len(blocks)
        names = ("ordinary", "per_chain", "shared_block", "combined")
        times = [[] for _ in names]
        result = {"messages": len(rows), "distinct_shared_blocks": len(blocks),
                  "messages_with_shared_block": sum(bool(row.shared_slot) for row in rows)}
        for mode, name in enumerate(names):
            if not replay(*args, mode, 1, True):
                raise ValueError(f"{name} produced an incorrect SHA-256 digest")
            per_chain, shared = bool(mode & 1), bool(mode & 2)
            nblocks = len(blocks) if shared else 0
            for row in rows:
                nblocks += (row.length + 72) // 64
                if per_chain and row.chain_prefix and not row.first_round:
                    nblocks -= row.chain_prefix // 64
                elif shared and row.shared_slot and (not per_chain or not row.chain_prefix
                                                     or row.chain_prefix >= 64):
                    nblocks -= 1
            result[name] = {"blocks": nblocks}
        for batch in range(9):
            for step in range(len(names)):
                mode = (batch + step) % len(names)
                before = process_time_ns()
                if not replay(*args, mode, iterations, False):
                    raise ValueError("native hash loop failed")
                times[mode].append((process_time_ns() - before) / iterations / 1000)
        for name, samples in zip(names, times, strict=True):
            result[name]["median_us"] = round(statistics.median(samples), 2)
        return result
    return measure


def capture_chains(vm, messages, chains):
    chain = vm.chain

    def capture(prefix, *args, **kwargs):
        start = len(messages)
        result = chain(prefix, *args, **kwargs)
        if result.calls != len(messages) - start:
            raise ValueError("CHAIN transcript length differs from its round count")
        chains.append((start, len(messages), b"".join(prefix)))
        return result

    return patch.object(vm, "chain", capture)


def compare(source, native_iterations, prefix_iterations):
    sys.path.insert(0, str(source / "demo"))
    import indexed_hash
    import register_fips205
    import register_vm
    import shrincs_gsr
    from register_stream import witness_stream
    from fips205_spend import make_p2mr_transaction
    from script_vm import serialize_witness

    binary = source / "interpreter/build/regscript_bench"
    if native_iterations:
        run(["make", "-C", str(binary.parents[1]), "bench"], check=True, stdout=sys.stderr)

    measure_prefix = prefix_benchmark(source, prefix_iterations) if prefix_iterations else None
    rows = {}
    fixtures = {}
    for label, vector, module, compiler_name, sample_name in (
        ("slh", "fips205_scalar_199_spend", register_fips205, "stack_program", "unpadded"),
        ("shrincs_sf", "shrincs_spend", shrincs_gsr, "stateful_program", "stateful"),
        ("shrincs_sl", "shrincs_spend", shrincs_gsr, "stateless_program", "stateless"),
    ):
        record = json.loads((source / "demo/vectors" / f"{vector}.json").read_bytes())
        sample = record[sample_name]
        key = bytes.fromhex(sample.get("public_key_hex", record["public_key_hex"]))
        signature = bytes.fromhex(sample["signature_hex"])
        message = bytes.fromhex(sample["sighash_hex"])
        data = witness_stream(key, signature) if label == "slh" else signature
        compiler = getattr(module, compiler_name)
        original = None
        for variant, chains, paths in (("original", False, False), ("explicit_chain", True, False),
                                       ("explicit_path", False, True), ("both", True, True)):
            replacement = partial(lower, emit=register_fips205.emit, chains=chains,
                                  paths=paths, stateful=label == "shrincs_sf")
            with patch.object(module, "emit", replacement):
                program = compiler(key)

            control = bytes.fromhex(sample.get("control_block_hex", ""))
            if not control:
                control = make_p2mr_transaction(program, leaf_version=register_vm.STACK_LEAF_VERSION).control_block
            witness = serialize_witness([data, program, control])
            budget = register_vm.register_work_budget(len(witness))
            tx = make_p2mr_transaction(program, leaf_version=register_vm.STACK_LEAF_VERSION)
            machine = register_vm._Machine([data], tx.context, tx.context.tapleaf_hash(program), None,
                                           budget, research=False)
            if register_vm._scan_success(program, 0, len(program)):
                raise ValueError("success marker in generated program")
            messages, chain_spans = [], []
            with ExitStack() as scope:
                if measure_prefix and variant == "original":
                    scope.enter_context(capture_chains(register_vm, messages, chain_spans))
                scope.enter_context(patch.object(machine.auth, "digest", lambda flag: message))
                for implementation in (register_vm, indexed_hash):
                    scope.enter_context(patch.object(implementation, "sha256", partial(Transcript, messages)))
                machine.run(program, 0, len(program))
                machine.finish()
            if original is None:
                original = messages
            if messages != original or len(messages) != machine.calls:
                raise ValueError("SHA-256 transcript changed")
            name = f"{label}/{variant}"
            rows[name] = dict(program_bytes=len(program), dispatches=machine.dispatched, work=budget-machine.budget,
                              hash_calls=machine.calls, full_message_blocks=machine.blocks,
                              seeded_messages=sum(m.startswith(key[:16] + bytes(48)) for m in messages))
            if measure_prefix and variant == "original":
                rows[name]["prefix_replay"] = measure_prefix(messages, chain_spans)
            fixtures[name] = "\n".join([program.hex(), data.hex(), control.hex(), "", message.hex(),
                                        "2", "0", "4294967295", "normal", str(machine.budget), ""]).encode()

    if measure_prefix:
        import layered_ring
        import wct_compact

        for label, module in (("ring", layered_ring), ("wct", wct_compact)):
            record = json.loads((source / "demo/vectors" / module.VECTOR).read_bytes())
            messages, chain_spans = [], []
            with ExitStack() as scope:
                scope.enter_context(capture_chains(register_vm, messages, chain_spans))
                for implementation in (register_vm, indexed_hash):
                    scope.enter_context(patch.object(implementation, "sha256", partial(Transcript, messages)))
                spend = module.replay(record)
            if spend["wtxid"] != record["wtxid"] or len(messages) != spend["measurements"]["hash_calls"]:
                raise ValueError(f"{label} transcript differs from its signed vector")
            rows[label + "/original"] = {"prefix_replay": measure_prefix(messages, chain_spans)}

    if native_iterations:
        samples = {k: [] for k in fixtures}
        names = list(samples)
        for batch in range(7):
            for name in names[batch:] + names[:batch]:
                elapsed = int(check_output([str(binary), str(native_iterations)], input=fixtures[name]))
                samples[name].append(elapsed / native_iterations / 1000)
        for name, times in samples.items():
            rows[name]["median_native_us"] = round(statistics.median(times), 2)
    return rows


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--native-iterations", type=int, default=0,
                        help="also build the OpenSSL C bench and run seven rotating batches")
    parser.add_argument("--prefix-iterations", type=int, default=0,
                        help="benchmark OpenSSL continuation against complete frozen messages")
    args = parser.parse_args()
    if min(args.native_iterations, args.prefix_iterations) < 0:
        parser.error("benchmark iteration counts must be nonnegative")
    with TemporaryDirectory() as tmp, TemporaryFile() as archive:
        run(["git", "archive", BASELINE, "demo", "interpreter"], cwd=ROOT, stdout=archive, check=True)
        archive.seek(0)
        with tarfile.open(fileobj=archive) as tar:
            tar.extractall(tmp, filter="data")
        print(json.dumps(compare(Path(tmp), args.native_iterations, args.prefix_iterations), indent=2))

"""Compare the frozen CHAIN and PATH verifier to explicit HASH loops."""
from argparse import ArgumentParser
from contextlib import ExitStack
from functools import partial
from hashlib import sha256
from pathlib import Path
from subprocess import check_output, run
from tempfile import TemporaryDirectory, TemporaryFile
from unittest.mock import patch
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


def compare(source, native_iterations):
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
            messages = []
            with ExitStack() as scope:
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
            fixtures[name] = "\n".join([program.hex(), data.hex(), control.hex(), "", message.hex(),
                                        "2", "0", "4294967295", "normal", str(machine.budget), ""]).encode()

    if native_iterations:
        samples = {k: [] for k in rows}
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
    args = parser.parse_args()
    with TemporaryDirectory() as tmp, TemporaryFile() as archive:
        run(["git", "archive", BASELINE, "demo", "interpreter"], cwd=ROOT, stdout=archive, check=True)
        archive.seek(0)
        with tarfile.open(fileobj=archive) as tar:
            tar.extractall(tmp, filter="data")
        print(json.dumps(compare(Path(tmp), args.native_iterations), indent=2))

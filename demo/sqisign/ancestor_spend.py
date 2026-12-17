"""Sign an ancestor of 256 pruned SQIsign leaves and run the selected leaf."""

import argparse
from dataclasses import replace
from hashlib import sha256
import json
from pathlib import Path
import struct
import subprocess
from tempfile import TemporaryDirectory

from ancestor_checkpoint import checkpoints
from benchmark import export_listing
from rv_image import build, check_revision
from rv_leaf import compile_leaf, compile_template
from rv_runner import build_runner, replace_once
from rv_vector import kat_key, sign
from fips205_spend import make_p2mr_transaction
from p2mr_transport import encode_program
from register_policy import PolicyOp
from register_validation import RegisterInput
from register_vm import DEQUE_LEAF_VERSION, policy_op
from script_vm import serialize_witness, tagged_hash

HERE = Path(__file__).resolve().parent
DEPTH = 8
SITE = 0xffffffff


def branch(a, b):
    return tagged_hash(b"TapBranch", b"".join(sorted((a, b))))


def tree(hashes):
    levels = [hashes]
    while len(hashes) > 1:
        hashes = [branch(a, b) for a, b in zip(hashes[::2], hashes[1::2])]
        levels.append(hashes)
    return levels


def control_for(levels, index, other):
    path = bytearray([DEQUE_LEAF_VERSION | 1])
    for level in levels[:-1]:
        path.extend(level[index ^ 1])
        index //= 2
    return bytes(path) + other


def context_bytes(tx):
    ctx = tx.context
    return (struct.pack("<II", ctx.version, ctx.lock_time) + ctx.input_sequence + ctx.input_outpoint
            + struct.pack("<Q", ctx.input_amount) + ctx.input_scriptpubkey + tx.serialized_output)


def run(runner, work, code, signature, tx, ticks, label, accepted, *, exhausted=False):
    files = [work / filename for filename in ("program.bin", "signature.bin", "context.bin", "control.bin")]
    for path, data in zip(files, (code, signature, context_bytes(tx), tx.control_block)):
        path.write_bytes(data)
    result = subprocess.run([runner, *files[:2], "--tx", *files[2:], str(ticks)],
                            stdout=subprocess.PIPE, text=True)
    if result.returncode not in (0, 1):
        raise RuntimeError(f"{label}: runner exited {result.returncode}")
    receipt = json.loads(result.stdout)
    print(f"{label}: {result.stdout.strip()}", flush=True)
    if (receipt["accepted"] != accepted or result.returncode != int(not accepted)
            or receipt["exhausted"] != exhausted or receipt["stream_bytes_read"] != len(signature)):
        raise ValueError(f"unexpected result for {label}")
    return receipt


def specialized_source(checkout, work):
    src = checkout / "src/verification/ref/lvlx/verify.c"
    original = src.read_text()
    start = original.index("static int\ncompute_challenge_verify")
    end = original.index("// same as matrix_application_even_basis", start)
    code = (HERE / "ancestor_challenge.inc").read_text()
    path = work / "verify.c"
    path.write_text(replace_once(original[:start] + code + "\n" + original[end:],
                                 "compute_challenge_verify(&E_chall, sig, &pk->curve, pk->hint_pk)",
                                 "resume_challenge(&E_chall, sig, (const uint8_t *)(uintptr_t)(0x100 + 83 + 200 + 32))"))
    return path


def replay(checkout, work, build_dir, ticks, export, checks, compare):
    check_revision(checkout)
    subprocess.run(["git", "-C", checkout, "diff", "--quiet", "HEAD", "--", "src", "include", "KAT"],
                   check=True)
    key, _ = kat_key(checkout)
    image = work / "ancestor.elf"
    build(checkout, image, verification_source=specialized_source(checkout, work))
    digest_op = policy_op(PolicyOp.SIGHASH_ANCESTOR_DEPTH_N, 0, DEPTH)
    states = list(checkpoints(key))
    specialize = compile_template(image, key, digest_op)
    tx = make_p2mr_transaction(specialize(states[0]), leaf_version=DEQUE_LEAF_VERSION, sibling_hash=None)
    # Keep the tree and checkpoints, not 256 copies of the translated program.
    hashes = [tx.context.tapleaf_hash(specialize(state)) for state in states]
    first, second = tree(hashes), tree(hashes[1:] + hashes[:1])
    scope, alternate = first[-1][0], second[-1][0]
    if scope == alternate:
        raise ValueError("expected two distinct subtree commitments")
    root = branch(scope, alternate)
    spent = b"\x52\x20" + root
    ctx = replace(tx.context, input_scriptpubkey=spent, sha_scriptpubkeys=sha256(b"\x22" + spent).digest())
    tx = replace(tx, context=ctx, output_program=root)

    def digest(code, control):
        leaf = ctx.authenticate_leaf(code, control)
        return ctx.ancestor_digest(leaf, control, DEPTH, SITE)

    # Sign before choosing a prefix. Every leaf under the first root produces this digest.
    msg = digest(specialize(states[0]), control_for(first, 0, alternate))
    signature = sign(checkout, build_dir / "signer", msg)
    if len(signature) != 200:
        raise ValueError("unexpected p324_3 signature length")
    subprocess.run(["cmake", "--build", build_dir / "signer", "--target", "ancestor_differential",
                    "--parallel", "2"], check=True, stdout=subprocess.DEVNULL)
    subprocess.run([build_dir / "signer/ancestor_differential"],
                   input=key + signature + b"".join(states), check=True)
    prefix = signature[182]
    sibling = prefix ^ 1
    selected = control_for(first, prefix, alternate)
    neighbor = control_for(first, sibling, alternate)
    outside = control_for(second, (prefix - 1) % 256, scope)
    code = specialize(states[prefix])
    wrong_code = specialize(states[sibling])
    if digest(code, selected) != msg or digest(wrong_code, neighbor) != msg or digest(code, outside) == msg:
        raise ValueError("subtree scoping mismatch")
    item = encode_program(code)
    witness = (signature, item, selected)
    size, decoded = RegisterInput(ctx, witness).resolve()
    if decoded != code:
        raise ValueError("4HALF program did not resolve to the selected leaf")
    selected_tx = replace(tx, control_block=selected)
    if export:
        export.mkdir(parents=True, exist_ok=True)
        for name, data in (("sqisign.tx", selected_tx.serialize(serialize_witness(witness))),
                           ("program.bin", code), ("program.4h", item), ("signature.bin", signature),
                           ("context.bin", context_bytes(selected_tx)), ("control.bin", selected)):
            (export / name).write_bytes(data)
        export_listing(export / "program.bin", export / "sqisign.reg")
    print(f"ancestor={scope.hex()} digest={msg.hex()} selected=0x{prefix:02x}", flush=True)
    print(f"program={len(code)} tagged_4half={len(item)} signature={len(signature)} "
          f"control={len(selected)} raw_witness={len(serialize_witness((signature, code, selected)))} "
          f"tagged_witness={size} bytes", flush=True)
    runner = build_runner(build_dir)
    selected_result = run(runner, work, code, signature, selected_tx, ticks, "Selected leaf", True)
    run(runner, work, wrong_code, signature, replace(tx, control_block=neighbor),
        ticks, "Sibling leaf with wrong prefix", False)
    if checks:
        run(runner, work, code, signature, selected_tx, 16_000_000, "Block cap", False, exhausted=True)
        run(runner, work, code, signature, replace(tx, control_block=outside),
            ticks, "Same leaf under second subtree", False)
        changed = replace(selected_tx, context=replace(ctx, lock_time=ctx.lock_time + 1))
        run(runner, work, code, signature, changed, ticks, "Changed transaction locktime", False)
    if compare:
        # Supply the *same* signature and digest to the stock verifier so
        # that data-dependent work in the response check is held constant.
        build(checkout, image)
        stock = compile_leaf(image, key)
        (work / "program.bin").write_bytes(stock)
        receipt = subprocess.check_output([runner, work / "program.bin", work / "signature.bin",
                                           msg.hex(), str(ticks)], text=True)
        print(f"Unpruned verifier, same signature and supplied digest: {receipt.strip()}", flush=True)
        stock_ticks = json.loads(receipt)["ticks"]
        saved = stock_ticks - selected_result["ticks"]
        print(f"Saved {saved:,} ticks ({saved / stock_ticks:.2%})")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("checkout", type=Path, help="clean pinned SQIsign nist-v3 checkout")
    cli.add_argument("--build-dir", type=Path, default=HERE.parents[1] / "build/sqisign/ancestor")
    cli.add_argument("--ticks", type=int, default=10_000_000_000)
    cli.add_argument("--export", type=Path, help="write the transaction and native runner inputs")
    cli.add_argument("--checks", action="store_true", help="also check the block cap, wrong subtree and changed locktime")
    cli.add_argument("--compare", action="store_true", help="also time the stock verifier on the same signature")
    opt = cli.parse_args()
    if not 0 < opt.ticks < 1 << 64:
        cli.error("--ticks must be a positive uint64")
    with TemporaryDirectory() as tmp:
        replay(opt.checkout.resolve(), Path(tmp), opt.build_dir.resolve(), opt.ticks,
               opt.export, opt.checks, opt.compare)

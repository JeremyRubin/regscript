"""Stage the candidate prices and replay signed spends in both interpreters."""
from argparse import ArgumentParser
from hashlib import new, sha256
import json
import os
from pathlib import Path
from shutil import copytree, ignore_patterns
from statistics import median
import subprocess
import sys
from tempfile import TemporaryDirectory


def benchmark(binary):
    from compare_fips205 import funding_annex
    from curves.curve_registry import DEFAULT_DOMAIN, NAMED_DOMAINS
    from curves.custom_domain import decode_domain
    from curves.run import HERE, inputs
    from curves.schnorr import equation_cost
    from inline_repeat import compact_size
    from register_fips205 import emit, static_repeat
    from register_policy import hash_work
    from register_vm import REGISTER_WORK_ALLOWANCE, Op, PolicyOp, policy_const, policy_op
    from script_vm import witness_size

    def words(size):
        return (size + 7) // 8

    def repeat(body, work, count):
        if count <= 1:
            return body * count, work * count
        if count <= 255:
            return static_repeat(count, body), 1 + words(len(body)) + count * work
        groups, rest = divmod(count, 255)
        prefix, prefix_work = repeat(*repeat(body, work, 255), groups)
        suffix, suffix_work = repeat(body, work, rest)
        return prefix + suffix, prefix_work + suffix_work

    witness = 3_998_000
    budget = REGISTER_WORK_ALLOWANCE + 4 * witness
    results = {}

    def measure(name, body, price, *, setup=b"", setup_work=0, suffix=b"", suffix_work=0):
        count = (99 * budget // 100 - setup_work - suffix_work) // price
        code, work = repeat(body, price, count)
        work += setup_work + suffix_work
        code = setup + code + suffix
        control = b"\xe9"
        items = [b"", code, control]
        annex = funding_annex(items, witness)
        assert witness_size([*items, annex]) == witness
        fields = (code.hex(), "", control.hex(), annex.hex(), bytes(32).hex(),
                  "2", "0", "4294967295", "normal", str(budget - work))
        fixture = "\n".join(fields) + "\n"
        samples = [int(subprocess.check_output([binary, "1"], input=fixture, text=True)) / 1e9
                   for _ in range(3)]
        results[name] = {"operations": count, "work": work, "seconds": samples, "median": median(samples)}

    def signature(name, selector, operands):
        setup = b""
        debits = []
        if isinstance(selector, bytes):
            domain = decode_domain(selector, debits.append)
            setup = policy_op(PolicyOp.LOADCURVE, 0) + selector
        elif selector is None:
            domain = DEFAULT_DOMAIN
        else:
            domain = NAMED_DOMAINS[selector]
            setup = policy_op(PolicyOp.LOADCURVE, 0) + b"\x00" + compact_size(selector)
        work = bool(setup) + sum(debits) + sum(1 + words(len(value)) for value in operands)
        setup += b"".join(policy_const(i, operand) for i, operand in enumerate(operands))
        measure(name, policy_op(PolicyOp.BIP340SCHNORR, 3, 0, 1, 2), 1 + equation_cost(domain),
                setup=setup, setup_work=work, suffix=policy_op(PolicyOp.VERIFY, 0, 3), suffix_work=2)

    receipts = json.loads((HERE / "receipts.json").read_text())
    receipts.update(json.loads((HERE / "named_receipts.json").read_text()))
    for name in ("named-secp256k1", "default-p521", "explicit-secp256k1", "finney384", "p521"):
        _, _, _, selector, _ = inputs(name)
        signature(name, selector, [bytes.fromhex(receipts[name][k]) for k in ("public_key", "signature", "sighash")])

    # A valid 64-bit signature on y^2 = x^3 - 2x with p = 2^64 - 189.
    p = 2**64 - 189
    small = b"\x08" + b"".join(v.to_bytes(8, "big") for v in (p, p - 2, 0, 2, 2, p + 1))
    signature("explicit-8", small, list(map(bytes.fromhex, (
        "7ca490f765936fa2", "3c527815a782128f8b43e2a3cd3e9a74",
        "b1d50c5f10ca835f2af7139a9da0fc6220d31f6f42bdeeb257a245857cedd763",
    ))))
    measure("explicit-load-8", policy_op(PolicyOp.LOADCURVE, 0) + small, 1 + words(len(small)) + 4)

    payload = b"\x0a" * 520
    for op in (PolicyOp.RIPEMD160, PolicyOp.HASH160):
        calls, blocks = hash_work(op, len(payload))
        ripemd = blocks if op == PolicyOp.RIPEMD160 else 1
        measure(op.name, policy_op(op, 1, 0), 1 + calls + blocks + (ripemd + 3) // 4,
                setup=policy_const(0, payload), setup_work=1 + words(len(payload)))
    measure("SHA256-empty", emit(Op.HASH, 1, 32, 0), 2)
    return results


def replay(library):
    from compare_fips205 import funding_annex
    from conformance import Differential
    from curves.run import inputs, make_spend
    from finney_spend import _work_quote
    from fips205_spend import make_p2mr_transaction
    from register_vm import REGISTER_WORK_ALLOWANCE, STACK_LEAF_VERSION, PolicyOp, policy_const, policy_op
    from script_vm import ScriptFailure, witness_size

    vm = Differential(library, use_openssl=True, native_curve=True)

    def execute(code, tx, args):
        return vm.execute(code, args, tx.control_block, sighash_context=tx.context, annex=tx.context.annex)

    results = {}
    profiles = ("named-secp256k1", "default-p521", "named-p521", "explicit-secp256k1", "p521", "finney384")
    try:
        for name in profiles:
            curve, public, code, _, secret = inputs(name)
            natural, _, _, args = make_spend(curve, public, code, None, secret=secret)
            items = [*args, code, natural.control_block]
            work = _work_quote(code, args, natural)
            target = (work - REGISTER_WORK_ALLOWANCE + 3) // 4
            annex = funding_annex(items, target)
            if annex:
                # Re-sign with a shorter annex to isolate exhaustion of work.
                short, _, _, short_args = make_spend(curve, public, code, annex[:-1] or None, secret=secret)
                try:
                    execute(code, short, short_args)
                except ScriptFailure as error:
                    if str(error) != "register work budget exhausted":
                        raise
                else:
                    raise ValueError(f"{name} accepted a smaller work allowance")
            funded, _, _, args = make_spend(curve, public, code, annex, secret=secret)
            checked = execute(code, funded, args)
            funded_items = [*args, code, funded.control_block]
            if annex:
                funded_items.append(annex)
            physical = witness_size(funded_items)
            if (checked.budget_spent != work
                    or checked.budget_remaining != REGISTER_WORK_ALLOWANCE + 4 * physical - work):
                raise ValueError(f"{name} disagrees with its work quote")
            results[name] = {
                "work": work,
                "work_left": checked.budget_remaining,
                "natural_witness_bytes": witness_size(items),
                "funded_witness_bytes": physical,
                "annex_bytes": len(annex or b""),
                "weight": 4 * len(funded.serialize()) + physical + 2,
            }

        for op in (PolicyOp.RIPEMD160, PolicyOp.HASH160):
            for size in (0, 55, 56, 520):
                payload = bytes([44]) * size
                double = op == PolicyOp.HASH160
                digest = new("ripemd160", sha256(payload).digest() if double else payload).digest()
                code = (policy_const(0, payload) + policy_op(op, 1, 0)
                        + policy_const(2, digest) + b"\xc1\x02")
                spend = make_p2mr_transaction(code, leaf_version=STACK_LEAF_VERSION,
                                              sibling_hash=None, output_scriptpubkey=None)
                checked = execute(code, spend, [b""])
                blocks = (size + 72) // 64
                hashing = blocks + (5 if double else 2 + (blocks + 3) // 4)
                if checked.budget_spent != 9 + (size + 7) // 8 + hashing:
                    raise ValueError(f"incorrect {op.name} charge at {size} bytes")
    finally:
        vm.close()
    return results


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--bench", action="store_true", help="also time near-full-block workloads")
    args = parser.parse_args()
    study = Path(__file__).resolve().parent
    repository = study.parents[1]
    with TemporaryDirectory(prefix="regscript-pricing-") as directory:
        workspace = Path(directory)
        demo, interpreter = workspace / "demo", workspace / "interpreter"
        for target in (demo, interpreter):
            copytree(repository / target.name, target, ignore=ignore_patterns("build", "__pycache__"))
        subprocess.run(["patch", "-s", "-p1", "-i", str(study / "candidate.patch")],
                       cwd=workspace, check=True)
        targets = ["native", "bench"] if args.bench else ["native"]
        subprocess.run(["make", "-C", str(interpreter), *targets], stdout=sys.stderr, check=True)
        env = dict(os.environ, PYTHONPATH=os.pathsep.join(map(str, (demo, interpreter, study))))
        subprocess.run([sys.executable, "-B", "-c",
                        "import sys, json\n"
                        "from pathlib import Path\n"
                        "from replay import benchmark, replay\n"
                        "build = Path(sys.argv[1])\n"
                        "result = {'signed_spends': replay(build / 'libregister_native.so')}\n"
                        "if sys.argv[2] == 'bench':\n"
                        "    result['benchmarks'] = benchmark(build / 'regscript_bench')\n"
                        "print(json.dumps(result, indent=2))",
                        str(interpreter / "build"), targets[-1]], env=env, check=True)


if __name__ == "__main__":
    main()

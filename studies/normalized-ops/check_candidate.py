"""Check forward signature-site indices and the candidate's separate EC charges."""
from argparse import ArgumentParser
from contextlib import closing
from ctypes import byref
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "interpreter"))
from conformance import Authenticate, Differential, Host, Result, Sighash, Span, Verifier
from curves.run import deque_spend
from fips205_spend import make_p2mr_transaction
from register_deque import batch, call_routine, deque_program
from register_fips205 import emit, static_repeat
from register_policy import PolicyOp
from register_vm import Op, policy_const, policy_if, policy_op


def check_sites(vm, condition, expected_sites):
    call = call_routine(0)
    schedule = batch(2, [0], [], [(0, [])])
    save = policy_op(PolicyOp.SIGSITE, 0, 0xfe, 1)
    here = policy_op(PolicyOp.SIGSITE, 0, 0xff)
    digest = emit(Op.SIGHASH, 8, 0)
    check_saved = emit(Op.VERIFY_EQUAL, 1, 0xff, 4) + (19).to_bytes(4, "big")
    # A skipped REPEAT still occupies two positions. Each BATCH occupies
    # one, including the one in the arm skipped when 'condition' is true.
    prefix = call + policy_if(condition, static_repeat(2, policy_const(4, b"")), schedule)
    iteration = policy_if(condition, save + digest, call + here + digest) + schedule
    main = prefix + static_repeat(2, iteration) + save + check_saved + digest
    code = deque_program([], main, routines=[policy_const(3, b"")])
    tx = make_p2mr_transaction(code, leaf_version=0xda)
    host = Host(tx.context)
    sites = []

    def sighash(user, flag, site, out):
        sites.append(site)
        return host.sighash(user, flag, site, out)

    services = Verifier(None, tx.context.version, tx.context.lock_time, 0xffffffff,
                        host.callback(Authenticate, host.authenticate),
                        host.callback(Sighash, sighash), vm.digest, vm.chain, vm.domain, vm.schnorr)
    items = (Span * 3)(*map(Span.of, (b"", code, tx.control_block)))
    assert vm.verify(services, items) and sites == expected_sites, sites
    if host.error:
        raise host.error


def check_ec(vm, profile, expected):
    code, signature, tx = deque_spend(profile)
    host = Host(tx.context)
    services = Verifier(None, tx.context.version, tx.context.lock_time,
                        int.from_bytes(tx.context.input_sequence, "little"),
                        host.callback(Authenticate, host.authenticate),
                        host.callback(Sighash, host.sighash), vm.digest, vm.chain, vm.domain, vm.schnorr)
    wire = [signature, code, tx.control_block]
    if tx.context.annex:
        wire.append(tx.context.annex)
    items = (Span * len(wire))(*map(Span.of, wire))
    result = Result()
    assert vm.verify(services, items, byref(result)) and result.spent == expected, profile
    if host.error:
        raise host.error


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("library_dir", nargs="?", type=Path, default=ROOT / "build/normalized-ops")
    args = parser.parse_args()
    for mode in ("baseline", "candidate"):
        with closing(Differential(args.library_dir / (mode + ".so"), True, True)) as vm:
            check_sites(vm, 0x11, [6, 13, 19])
            check_sites(vm, 0x20, [9, 16, 19])
            if mode == "candidate":
                check_ec(vm, "named-secp256k1", 200)
                check_ec(vm, "explicit-secp256k1", 90 + 9992)
    print("Verified forward SIGSITE indices, named signatures and explicit EC setup charges.")

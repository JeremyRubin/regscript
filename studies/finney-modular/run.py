"""Sign or replay a Finney-384 or P-521 Register Script spend."""

import argparse
import json
from functools import partial
from pathlib import Path
from types import SimpleNamespace

import finney384 as curve
from finney_register import PublicTables, challenge_program
from finney_spend import TEST_SECRET, _receipt, _work_quote
from fips205_spend import make_p2mr_transaction
from compare_fips205 import funding_annex
from inline_repeat import MAX_BLOCK_WEIGHT
from register_vm import STACK_LEAF_VERSION, _scan_success
from script_vm import ScriptFailure
from witness_stream import pack_stream

import affine
import lanes
import projective
import p521
import p521_stock_spend
import signed_windows
import windowed


PROFILES = (
    "windows8", "windows16", "recovered16", "signed8", "signed12", "signed16", "signed17", "signed18",
    "p521-stock16", "p521-signed8", "p521-signed18", "p521-projective", "p521-projective-lift", "p521-projective-y",
    "lanes2", "lanes4", "lanes8", "affine6", "affine8", "projective", "projective-y",
)


def prepare(profile, public):
    domain = p521 if profile.startswith("p521-") else curve
    method = profile.removeprefix("p521-")
    challenge = p521.challenge_program if domain is p521 else challenge_program
    if profile == "p521-stock16":
        tables = p521_stock_spend.PublicTables(public)
        return (p521_stock_spend.program(tables),
                partial(p521_stock_spend.witness_stream, tables), tables.bits)
    if method in ("projective", "projective-y", "projective-lift"):
        supply_y = method == "projective-y"

        def arguments(message, signature):
            return projective.witness_stream(signature, supply_y=supply_y, curve=domain)

        code = projective.program(public, width=8, supply_y=supply_y, curve=domain,
                                  challenge_script=challenge, mersenne_lift=method == "projective-lift")
        return code, arguments, 8
    if profile.startswith("affine"):
        teeth = int(profile.removeprefix("affine"))
        return affine.program(public, teeth), partial(affine.witness_stream, public, teeth=teeth), teeth
    if profile.startswith("lanes"):
        tables = lanes.PublicTables(public, int(profile.removeprefix("lanes")))
        return lanes.program(tables), partial(lanes.witness_stream, tables), tables.bits
    if method.startswith("signed"):
        bits = int(method.removeprefix("signed"))
        tables = signed_windows.PublicTables(public, bits, domain)
        return signed_windows.program(tables, challenge), partial(signed_windows.witness_stream, tables), bits
    reconstruct = profile.startswith("recovered")
    bits = int(profile.removeprefix("recovered" if reconstruct else "windows"))
    tables = PublicTables(public, bits)
    return (windowed.program(tables, reconstruct=reconstruct),
            partial(windowed.witness_stream, tables, reconstruct=reconstruct), bits)


def signed(public, code, arguments, annex_size, signature=None, *, domain=curve):
    annex = b"\x50" + bytes(annex_size - 1) if annex_size else None
    tx = make_p2mr_transaction(code, annex, leaf_version=STACK_LEAF_VERSION, output_scriptpubkey=None)
    digest = tx.context.digest(code, 0xffffffff)
    if signature is None:
        signature = domain.sign(TEST_SECRET, digest)
    if not domain.verify(public, digest, signature):
        raise ValueError("independent Schnorr verifier rejected the signature")
    return tx, digest, signature, pack_stream(arguments(digest, signature))


def measure(profile, record=None):
    domain = p521 if profile.startswith("p521-") else curve
    public = domain.public_key(TEST_SECRET)
    code, arguments, bits = prepare(profile, public)
    if _scan_success(code, 0, len(code)):
        raise ValueError("compiled trial contains SUCCESS; apply vm.patch before running")
    metadata = SimpleNamespace(bits=bits, public=public)
    make_spend = partial(signed, domain=domain)
    receipt = partial(_receipt, metadata, code, profile=domain.PROFILE)
    if record is not None:
        spend = make_spend(public, code, arguments, record["annex_bytes"], bytes.fromhex(record["signature"]))
        result = receipt(*spend)
        if result != record:
            raise ValueError("replayed transaction differs from the receipt")
        return result

    spend = make_spend(public, code, arguments, 0)
    tx, _, _, pages = spend
    work = _work_quote(code, pages, tx)
    annex = funding_annex([*pages, code, tx.control_block], work - 50)
    if annex is None:
        return receipt(*spend)
    size = len(annex)
    while size + len(code) < MAX_BLOCK_WEIGHT:
        spend = make_spend(public, code, arguments, size)
        try:
            return receipt(*spend)
        except ScriptFailure as error:
            if str(error) != "register work budget exhausted":
                raise
            # A different annex changes the signature and may change the trace.
            size += max(128, size // 100)
    raise ValueError("no funded transaction fits within block weight")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("profile", choices=PROFILES)
    parser.add_argument("--generate", action="store_true", help="sign again instead of replaying")
    args = parser.parse_args()
    fixture = Path(__file__).with_name("receipts.json")
    record = None if args.generate else json.loads(fixture.read_text())[args.profile]
    print(json.dumps(measure(args.profile, record), indent=2))

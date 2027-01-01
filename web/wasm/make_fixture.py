"""Build the playground catalog and replay its published transaction witnesses."""

import argparse
import json
from pathlib import Path

from sample_common import DEQUE_LEAF_VERSION, assemble_program, signed_sample, spending_tx, txout
from curves.fixture_signer import bip340

import compact_zstd
from schedule_samples import schedule_samples
import introspection_samples
import lightning_samples
import policy_samples
import scan_samples
import signature_samples
import wct_samples
from delegation_fixture import export as delegation_vector


# Each entry links the spend to the draft that defines it. Order is the
# reading order in the example picker and in each rendered draft.
GROUPS = [
    ("Getting started", [
        ("register-script", [
            ("signed-key-hash", "Signed key hash", "Check that the public key matches a 20-byte hash, then verify its Schnorr signature."),
            ("routine-two-signatures", "Two signatures, one routine", "Step through the same routine twice as it checks signatures for two different public keys."),
            ("signed-key-hash-depth-zero", "Single-leaf signed key hash", "Verify the same spending rule with a one-byte control block and a signature for the single-leaf output."),
        ]),
    ]),
    ("SLH-DSA and certified directories", [
        ("slh-dsa-sha2-128s-script", [
            ("fips", "SLH-DSA-SHA2-128s", "Use the embedded public key and SPECSTR signing context to verify a 7,856-byte signature."),
            ("fips-embedded", "SLH-DSA · literal padded seed", "Read the expanded seed and signing context from the program."),
            ("fips-reconstructed", "SLH-DSA · literal context", "Rebuild the padded seed and read the signing context from the program."),
            ("fips-funded", "SLH-DSA-SHA2-128s with annex", "Verify the same spending rule with a signed annex."),
        ]),
        ("compact-slh-signatures", [
            ("compact-slh", "Certified SLH-DSA directory", "Check a directory proof that lets the wallet spend with a shorter signature."),
        ]),
    ]),
    ("One-time and two-path policies", [
        ("one-time-wots", [
            ("wots", "One-time Winternitz", "Verify a 432-byte signature with 26 radix-32 chains."),
        ]),
        ("p2mr-hybrid-signatures", [
            ("hybrid-wots", "Two-path wallet · one-time spend", "Spend with the wallet’s one-time Winternitz key."),
            ("hybrid-fips", "Two-path wallet · SLH-DSA recovery", "Spend the same output with the wallet’s reusable recovery key."),
        ]),
        ("shrincs-signatures", [
            ("shrincs-stateful", "SHRINCS · BXMSS-8", "Use the bitcoin0 signing context and one of the key’s 256 one-time positions."),
            ("shrincs-stateless", "SHRINCS · stateless fallback", "Use the same bitcoin0 context and key without tracking prior signing positions."),
        ]),
    ]),
    ("Code trees and layered rings", [
        ("yukon-register-signatures", [
            ("wct", "Compact WCT · radix 128", "Verify the compact 2,424-byte code-tree signature."),
            ("wct-radix64", "Compact WCT · radix 64", "Verify the radix-64 profile’s 2,520-byte signature."),
            ("wct5", "WCT5", "Verify five Winternitz code trees and their hypertree."),
            ("yukon-fors", "Yukon-inspired FORS", "Authenticate the FORS opening with the fixed-sum hypertree."),
            ("yukon-graph", "Yukon-inspired guarded graph", "Verify a signed graph opening and its fixed-sum hypertree."),
        ]),
        ("fast-wct-signatures", [
            ("wct-fast", "Grouped WCT · three layers", "Verify the 3,468-byte grouped code-tree signature."),
            ("wct-cold", "Winternitz code trees · five layers", "Verify a signature designed to cost less to produce when the signer has no cached trees."),
        ]),
        ("layered-ring-signatures", [
            ("ring", "Layered RING", "Check a 44-layer ring opening and two Winternitz trees."),
        ]),
    ]),
    ("Timelocks, cosigners and recovery", [
        ("register-script", [
            ("signature-sites", "Two signature positions", "One key signs twice. Each SIGHASH commits to its own byte offset."),
            ("signature-labels", "Two roles, one routine", "Each caller sets a different role byte. The shared routine hashes it with the transaction digest before verifying the signature."),
            ("fips-abs-height", "SLH-DSA · minimum block height", "Require an absolute height of at least 1 before checking SLH-DSA."),
            ("fips-abs-time", "SLH-DSA · minimum timestamp", "Require an absolute time of at least 1,700,000,000 before checking SLH-DSA."),
            ("wots-2-of-3", "Winternitz and two of three cosigners", "Require the height lock, a WOTS signature and exactly two valid Schnorr cosignatures."),
            ("wots-rel-blocks", "Block-delay policy · one-time path", "Use the immediate WOTS branch of the block-delayed recovery policy."),
            ("recovery-rel-blocks", "Block-delay policy · recovery", "Use the two-block delay, hash preimage and Schnorr signature."),
            ("wots-rel-time512", "Time-delay policy · one-time path", "Use the immediate WOTS branch of the time-delayed recovery policy."),
            ("recovery-rel-time512", "Time-delay policy · recovery", "Use the 1,024-second delay, hash preimage and Schnorr signature."),
        ]),
    ]),
    ("Schnorr curve selection", [
        ("register-curves", [
            ("p521", "P-521 · default", "Verify a Schnorr signature with the curve register at its initial value."),
            ("p521-named", "P-521 · registered ID", "Select P-521 by ID before verifying its signature."),
            ("secp256k1", "secp256k1 · registered ID", "Select secp256k1 by ID for BIP 340 verification."),
            ("p521-explicit", "P-521 · explicit parameters", "Load the P-521 parameters from the program and see the work charge for an explicit curve."),
            ("finney384-explicit", "Finney-384 · explicit parameters", "Load Finney-384 from the published descriptor and verify the wide Schnorr signature."),
        ]),
    ]),
    ("Curve conformance", [
        ("register-curves", [
            ("secp256k1-explicit", "secp256k1 · explicit parameters", "Check that RegScript loads the curve parameters from the program and applies the explicit-domain Schnorr rules."),
        ]),
    ]),
    ("secp256-k1 Lightning", [
        ("web/editor/lightning", [
            ("lightning-htlc-success", "Offered HTLC · payment secret", "The receiver reveals the secret that matches the payment hash and signs the claim."),
            ("lightning-htlc-timeout", "Offered HTLC · timeout", "At lock time 900,000, both HTLC keys authorize payment to the delayed output."),
            ("lightning-htlc-revocation", "Offered HTLC · revocation", "The revocation key claims the HTLC directly from a revoked commitment."),
            ("lightning-delayed-sweep", "Timeout output · delayed sweep", "The sender signs a sweep with an input sequence of 144 blocks."),
            ("lightning-timeout-penalty", "Timeout output · revocation", "The revocation key claims output zero of the signed timeout transaction without the 144-block delay."),
        ]),
    ]),
    ("Transaction introspection", [
        ("web/editor/introspection", [
            ("introspection-vault-trigger", "Vault · trigger a withdrawal", "The hot key chooses a payout. The output commits to the delayed withdrawal leaf and the original recovery leaf."),
            ("introspection-vault-withdraw", "Vault · delayed withdrawal", "Spend the trigger output to the chosen payout key after a six-block relative delay."),
            ("introspection-vault-recover", "Vault · immediate recovery", "Move the trigger output to the cold destination without waiting for the withdrawal delay."),
            ("introspection-matt-counter", "Counter · state in the P2MR root", "Check that the spent output commits to 41 and the next output commits to 42."),
            ("introspection-caboose-counter", "Counter · state in an OP_RETURN output", "Check the previous transaction’s counter of 41 and write 42 to the second output."),
        ]),
    ]),
    ("Delegation", [
        ("scoped-authorization-delegation", [
            ("delegation", "Sibling delegation across two inputs", "See how the first input’s spend authorizes the second input."),
        ]),
    ]),
    ("Winternitz parameter study", [
        ("compact-wots-study", [
            ("wots-04", "32 chains · radix 16 · sum 240", "One-time parameter study, profile 0x04."),
            ("wots-05", "26 chains · radix 32 · sum 500", "One-time parameter study, profile 0x05."),
            ("wots-08", "16 chains · radix 256 · sum 2,040", "One-time parameter study, profile 0x08."),
            ("wots-0c", "32 chains · radix 16 · sum 335", "One-time parameter study, profile 0x0c."),
            ("wots-0e", "22 chains · radix 64 · sum 1,141", "One-time parameter study, profile 0x0e."),
            ("wots-27", "27 chains · omit zero digits", "A radix-16 opening with digit sum 276."),
            ("wots-28", "28 chains · omit zero digits", "A radix-16 opening with digit sum 288."),
            ("wots-29", "29 chains · omit zero digits", "A radix-16 opening with digit sum 295."),
        ]),
    ]),
]

EMBEDDED_EXAMPLES = [
    ("deadcode", "aa", "1 · Store a second check", "Step through the program to see why the witness needs only aa. Try appending bb."),
    ("deadcode-active", "aabb", "2 · Activate the second check", "The same five bytes now run in ELSE. Remove bb from the witness and run again."),
    ("deadcode-switch", "aa", "3 · Build the successor", "Step past JOIN and compare r5 with the bytes of the active program."),
    ("data-opaque", "", "4 · Read opaque bytes", "The byte f0 normally signals SUCCESS. Watch SLICE copy it from DATA! into r1."),
    ("deadcode-scanned", "aa", "5 · Toggle a scanned branch", 'Change IF z"" to IF b1 and the witness to aabb. Only one program byte changes.'),
]

# These examples teach the language or exercise a scanner or host rule.
# They are useful in the playground without ranking them as spending policies.
UNRANKED_GROUPS = {"Getting started", "ZSTD-P2", "Embedded programs", "Structural scan vectors", "Delegation", "Curve conformance"}


def write_json(path, data):
    path.write_text(json.dumps(data, indent=2) + "\n")


def feature_tour():
    source = Path(__file__).with_name("feature-tour.reg").read_text()
    program = assemble_program(source)
    tx = spending_tx(program, (), bytes(36), 100000, txout(99000, b"\x51"), lock_time=1, sequence=1)
    signature = bip340.schnorr_sign(tx.context.digest(program, 0xffffffff), (1).to_bytes(32, "big"), bytes(32))
    # Three numbers, a leaf with two siblings, one outer sibling and the signature.
    stream = bytes.fromhex("012a0200000003") + bytes(range(64)) + signature
    return dict(signed_sample({}, program, stream, tx, None), assembly=source)


def timed_hashlock():
    source = Path(__file__).with_name("timed-hashlock.reg").read_text()
    program = assemble_program(source)
    tx = spending_tx(program, (), bytes(36), 100000, txout(99000, b"\x51"), sequence=6)
    return dict(signed_sample({}, program, b"bitcoin", tx, 20), assembly=source)


def build(directory):
    directory.mkdir(parents=True, exist_ok=True)
    fixtures = {}
    for generate in (wct_samples.samples, signature_samples.samples, policy_samples.samples,
                     lightning_samples.samples, introspection_samples.samples):
        for key, data in generate():
            assert key not in fixtures, key
            fixtures[key] = data
    fixtures["delegation"] = delegation_vector()
    write_json(directory / "hashlock.json", dict(
        streamHex="626974636f696e", leafVersion=DEQUE_LEAF_VERSION,
        assembly="MAIN {\n  # Hash the seven-byte preimage from the stream.\n"
                 "  READ r0 7;\n"
                 "  HASH r1 32 r0;\n"
                 "  VERIFY_EQUAL r1 0x6b88c087247aa2f07ee1c5956b8e1a9f4c7f892a70e324f1bb3d161e05ca107b;\n}",
    ))
    write_json(directory / "feature-tour.json", feature_tour())
    write_json(directory / "fee-limit.json", fixtures.pop("fee-limit"))
    write_json(directory / "timed-hashlock.json", timed_hashlock())
    unroll = Path(__file__).with_name("unroll.reg").read_text()
    write_json(directory / "unroll.json", dict(
        streamHex="", leafVersion=DEQUE_LEAF_VERSION,
        assembly=unroll, scheduling=dict(bodyHex=compact_zstd.encode(assemble_program(unroll)).hex()),
    ))
    entries = [dict(id="feature-tour", group="Getting started", doc="web/editor/reference", kind="signed",
                    label="RegScript feature tour", description="Follow 2a through the instructions, rebuild the program’s TapLeaf hash and verify a signed spend."),
               dict(id="hashlock", group="Getting started", doc="web/editor/reference", kind="local",
                    label="SHA-256 hashlock", description="A three-instruction program that checks the hash of seven bytes."),
               dict(id="timed-hashlock", group="Getting started", doc="web/editor/reference", kind="introspection",
                    regscriptOnly=True, label="Six-block hashlock",
                    description="The input specifies a six-block delay. With “bitcoin” the hash check spends the last tick. Change the first witness byte from 62 to 63 and try again."),
               dict(id="fee-limit", group="Getting started", doc="register-script-introspection", kind="introspection",
                    regscriptOnly=True, label="Signed fee limit",
                    description="Limit the fee to 1% of the total input value and verify the signature. This spend pays exactly 1,000 satoshis on 100,000."),
               dict(id="unroll", group="Getting started", doc="web/editor/reference", kind="local", regscriptOnly=True,
                    label="Unroll 11,000 additions", description="Sum the first 11,000 odd numbers. Open Bytecode to see how UNROLL! expands this short source beyond 128 KiB.")]
    for group, documents in GROUPS:
        if group == "Transaction introspection":
            for key, stream, label, description in EMBEDDED_EXAMPLES:
                source = Path(__file__).with_name(key + ".reg").read_text()
                write_json(directory / (key + ".json"),
                           dict(assembly=source, streamHex=stream, leafVersion=DEQUE_LEAF_VERSION))
                entries.append(dict(id=key, group="Embedded programs", doc="web/editor/reference", kind="local",
                                    label=label, description=description, regscriptOnly=True))
            key = "quine"
            write_json(directory / (key + ".json"), fixtures.pop(key))
            entries.append(dict(id=key, group="Embedded programs", doc="web/editor/reference",
                                kind="introspection", regscriptOnly=True,
                                label="6 · Quine: recreate the output",
                                description="Hash this program and require the next P2MR output to commit to it again."))
            key = "introspection-vault-quine"
            write_json(directory / (key + ".json"), fixtures.pop(key))
            entries.append(dict(id=key, group="Embedded programs", doc="web/editor/introspection",
                                kind="introspection", regscriptOnly=True,
                                label="7 · Build a vault withdrawal",
                                description="Reuse this trigger’s own instructions and embedded code to build its delayed withdrawal leaf."))
        for doc, examples in documents:
            for key, label, description in examples:
                write_json(directory / (key + ".json"), fixtures.pop(key))
                kind = "transaction" if key == "delegation" else "signed"
                if key.startswith("introspection-"):
                    kind = "introspection"
                entries.append(dict(id=key, group=group, doc=doc, label=label, description=description, kind=kind))
    assert not fixtures, f"Missing catalog entries for {list(fixtures)}"
    for key, label, description, data in schedule_samples():
        write_json(directory / (key + ".json"), data)
        entries.append(dict(id=key, group="ZSTD-P2", doc="web/editor/reference", kind="local",
                            regscriptOnly=True, label=label, description=description))
    for key, data in scan_samples.samples():
        entries.append(dict(id=key, group="Structural scan vectors", doc="register-script", kind="scan",
                            label=data["label"], description=data["description"]))
        write_json(directory / (key + ".json"), data)
    assert len({row["id"] for row in entries}) == len(entries)
    for entry in entries:
        entry["comparisonEligible"] = entry["group"] not in UNRANKED_GROUPS
        if entry["group"] == "Curve conformance":
            entry["regscriptOnly"] = True
    write_json(directory / "examples.json", entries)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    build(parser.parse_args().output)

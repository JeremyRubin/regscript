"""Replay the delegation BIP's signed transaction and scope cases."""

from hashlib import sha256
from pathlib import Path
import re
import unittest

from curves.fixture_signer import bip340
from delegation import check_delegations, input_authorization
from inline_repeat import compact_size, read_compact_size
from script_vm import ScriptFailure, SighashContext, tagged_hash


VERSION = 0xea  # Used only in the delegation draft's test vectors.
P2MR = b"\x52\x20"


def leaf(version, script):
    return tagged_hash(b"TapLeaf", bytes([version]) + compact_size(len(script)) + script)


def branch(left, right):
    return tagged_hash(b"TapBranch", b"".join(sorted((left, right))))


def selected(version, script, *siblings):
    root = leaf(version, script)
    for sibling in siblings:
        root = branch(root, sibling)
    witness = [script, bytes([version | 1]) + b"".join(siblings)]
    return input_authorization(P2MR + root, witness, VERSION)


def digest(data):
    return sha256(data).digest()


def published_vector():
    draft = (Path(__file__).resolve().parents[1] / "scoped-authorization-delegation.md").read_text()
    section = draft.split("## Test Vectors\n", 1)[1]
    raw = bytes.fromhex(section.split("```text\n", 1)[1].split("```", 1)[0])
    spent = [bytes.fromhex(item) for item in re.findall(r"\| Spent output .*? \| `([0-9a-f]+)` \|", section)]
    expected = bytes.fromhex(re.search(r"Source TapSighash digest \| `([0-9a-f]+)`", section).group(1))
    return raw, spent, expected


def parse_fixture(raw):
    """Decode the two native inputs, one output and witness vectors in the example."""
    pos = 0

    def take(size):
        nonlocal pos
        value = raw[pos:pos + size]
        if len(value) != size:
            raise ValueError("truncated transaction fixture")
        pos += size
        return value

    def size():
        nonlocal pos
        n, pos = read_compact_size(raw, pos, len(raw))
        return n

    version = int.from_bytes(take(4), "little")
    if take(2) != b"\x00\x01" or size() != 2:
        raise ValueError("expected two witness inputs")
    prevouts, sequences = [], []
    for _ in range(2):
        prevouts.append(take(36))
        if size() != 0:
            raise ValueError("native P2MR requires an empty scriptSig")
        sequences.append(take(4))
    if size() != 1:
        raise ValueError("expected one output")
    output_start = pos
    take(8)
    take(size())
    output = raw[output_start:pos]
    witnesses = [[take(size()) for _ in range(size())] for _ in range(2)]
    lock_time = int.from_bytes(take(4), "little")
    if pos != len(raw):
        raise ValueError("trailing transaction data")
    return version, lock_time, prevouts, sequences, output, witnesses


class DelegationTest(unittest.TestCase):
    def test_signed_transaction_from_draft(self):
        raw, spent, expected = published_vector()
        version, lock_time, prevouts, sequences, output, witnesses = parse_fixture(raw)
        self.assertEqual([out[8:11] for out in spent], [b"\x22" + P2MR] * 2)
        self.assertEqual([len(out) for out in spent], [43, 43])
        context = SighashContext(
            version, lock_time, digest(b"".join(prevouts)), digest(b"".join(out[:8] for out in spent)),
            digest(b"".join(out[8:] for out in spent)), digest(b"".join(sequences)), digest(output), 0, 0xc0,
        )

        def verify(witnesses):
            check_delegations([input_authorization(out[9:], witness, VERSION)
                               for out, witness in zip(spent, witnesses, strict=True)])
            # The host validates this vector's exact source tapscript (PUSH32 x; CHECKSIG).
            signature, script, control = witnesses[0]
            self.assertEqual((len(script), script[:1], script[-1:], control), (34, b"\x20", b"\xac", b"\xc1"))
            message = context.digest(script, 0xffffffff)
            self.assertEqual(message, expected)
            if not bip340.schnorr_verify(message, script[1:-1], signature):
                raise ScriptFailure("invalid source signature")

        verify(witnesses)
        source, delegate = witnesses
        changed_signature = bytes([source[0][0] ^ 1]) + source[0][1:]
        with self.assertRaisesRegex(ScriptFailure, "source signature"):
            verify([[changed_signature, *source[1:]], delegate])
        changed_control = delegate[-1][:-1] + bytes([delegate[-1][-1] ^ 1])
        for mutation, reason in (([b"", *delegate], "only"), ([*delegate, b"\x50"], "only"),
                                 ([delegate[0], changed_control], "root mismatch")):
            with self.subTest(reason=reason), self.assertRaisesRegex(ScriptFailure, reason):
                verify([source, mutation])

    def test_export_scope_and_order(self):
        _, _, _, _, _, witnesses = parse_fixture(published_vector()[0])
        source_script = witnesses[0][1]
        b = leaf(0xc0, source_script)
        d, a = leaf(VERSION, b"\x00"), leaf(VERSION, b"\x01")
        t = leaf(0xc0, b"\x51")
        r = branch(d, b)

        signer = selected(0xc0, source_script)
        deleg = selected(VERSION, b"\x00", b)
        self.assertEqual((deleg.exports, deleg.target), ((r,), b))
        check_delegations([signer, deleg, selected(VERSION, b"\x00", r)])
        check_delegations([signer, deleg, deleg])
        check_delegations([selected(0xc0, source_script, a), selected(VERSION, b"\x01", b, t)])
        for inputs in ([signer, selected(VERSION, b"\x00", r)], [deleg, signer],
                       [selected(0xc0, b"\x51", b), deleg],
                       [signer, deleg, selected(VERSION, b"\x00", d)]):
            with self.subTest(inputs=inputs), self.assertRaisesRegex(ScriptFailure, "earlier source"):
                check_delegations(inputs)
        for selector in (0, 1, 128):
            with self.subTest(selector=selector), self.assertRaisesRegex(ScriptFailure, "depth"):
                selected(VERSION, bytes([selector]))

        # A suffix changes the commitment and leaves the first byte's rule intact.
        with_suffix = selected(VERSION, b"\x00additional", b)
        self.assertEqual(with_suffix.target, deleg.target)
        self.assertNotEqual(with_suffix.exports, deleg.exports)
        check_delegations([signer, with_suffix])

    def test_empty_program_requests_sibling(self):
        *_, witnesses = parse_fixture(published_vector()[0])
        script = witnesses[0][1]
        b, e, t = leaf(0xc0, script), leaf(VERSION, b""), leaf(0xc0, b"\x51")
        empty = selected(VERSION, b"", b, t)
        explicit = selected(VERSION, b"\x00", b, t)
        parent = branch(e, b)
        self.assertEqual(empty.target, b)
        self.assertEqual(empty.exports, (parent, branch(parent, t)))
        self.assertNotEqual(empty.exports, explicit.exports)
        check_delegations([selected(0xc0, script, e), empty])
        with self.assertRaisesRegex(ScriptFailure, "earlier source"):
            check_delegations([selected(0xc0, b"\x51", b), empty])
        with self.assertRaisesRegex(ScriptFailure, "positive depth"):
            selected(VERSION, b"")

    def test_root_selector_follows_outer_root(self):
        *_, witnesses = parse_fixture(published_vector()[0])
        script = witnesses[0][1]
        b, t = leaf(0xc0, script), leaf(0xc0, b"\x51")
        for program in (b"\xff", b"\xff\x42"):
            with self.subTest(program=program):
                f = leaf(VERSION, program)
                root = branch(branch(f, b), t)
                delegate = selected(VERSION, program, b, t)
                self.assertEqual((delegate.exports, delegate.target), ((root,), root))
                check_delegations([selected(0xc0, script, f, t), delegate])
                with self.assertRaisesRegex(ScriptFailure, "earlier source"):
                    check_delegations([selected(0xc0, script, f), delegate])
                with self.assertRaisesRegex(ScriptFailure, "earlier source"):
                    check_delegations([selected(VERSION, program)])

    def test_reserved_selectors_export_the_leaf(self):
        for reserved in (b"\x81reserved", b"\xfe"):
            with self.subTest(reserved=reserved):
                rh = leaf(VERSION, reserved)
                witness = [b"argument", reserved, b"\xeb", b"\x50"]
                source = input_authorization(P2MR + rh, witness, VERSION)
                self.assertEqual((source.exports, source.target), ((rh,), None))
                check_delegations([source, selected(VERSION, b"\x00", rh)])
                with self.assertRaisesRegex(ScriptFailure, "root mismatch"):
                    input_authorization(P2MR + bytes(32), witness, VERSION)

"""Check the public offset schedule and signed layered-ring P2MR spends."""

from hashlib import sha256
from pathlib import Path
import re
from unittest import TestCase

from deque_signatures import replay as replay_packed, transport_report
from fixtures import load_vector
from register_deque import deque_program
from layered_ring import PROFILES, VECTOR, replay
from layered_ring_program import CHALLENGE_DOMAIN, DEPTH, RING_OFFSETS, WIDTH, ring_domain
from layered_ring_packed import program
from layered_ring_signer import _decode_challenge
from register_vm import register_work_budget
from script_vm import ScriptFailure


class LayeredRingTest(TestCase):
    def test_verification_order(self):
        # At bottom-up height h the offset inverts 2^(43-h) in the ring.
        self.assertEqual(len(RING_OFFSETS), DEPTH)
        for height, offset in enumerate(RING_OFFSETS):
            self.assertTrue(0 < offset < WIDTH)
            self.assertEqual((offset << (DEPTH - 1 - height)) % WIDTH, 1)

    def test_bip_template(self):
        draft = Path(__file__).resolve().parents[1] / "layered-ring-signatures.md"
        listing, = (block for block in re.findall(r"```text\n(.*?)\n```", draft.read_text(), re.S)
                    if "<ring_seed>" in block)
        record = load_vector(VECTOR)
        for ring_seed, upper_seed, upper_root in (
                tuple(bytes.fromhex(record[k]) for k in ("ring_seed_hex", "upper_seed_hex", "upper_root_hex")),
                (bytes(range(16)), bytes(range(16, 32)), bytes(range(32, 48)))):
            with self.subTest(ring_seed=ring_seed):
                literals = {"<ring_seed>": ring_seed, "<ring_domain>": ring_domain(ring_seed),
                            "<upper_seed>": upper_seed, "<upper_root>": upper_root}
                script = listing
                for field, value in literals.items():
                    self.assertEqual(script.count(field), 1)
                    script = script.replace(field, value.hex())
                self.assertEqual(bytes.fromhex(script), program(ring_seed, upper_seed, upper_root))

    def test_bip_signed_spend(self):
        record = load_vector(VECTOR)
        body = program(*(bytes.fromhex(record[k]) for k in ("ring_seed_hex", "upper_seed_hex", "upper_root_hex")))
        code, stream, tx, result = replay_packed(load_vector("deque/ring.json"))
        self.assertEqual(code, deque_program([(536, 43), (5, 1)], body))
        self.assertEqual((len(code), len(stream), result.budget_spent), (561, 2526, 3385))
        self.assertEqual(transport_report(code, stream, tx, result), ("zstd", 537, 3104))

    def test_flat_signed_spend(self):
        record = load_vector(VECTOR)
        result = replay(record)
        self.assertEqual(result, {key: record[key] for key in result})
        measured = result["measurements"]
        self.assertEqual((measured["program_bytes"], measured["signature_bytes"], measured["witness_bytes"],
                          measured["consumed_work"], measured["remaining_work"]), (590, 2526, 3157, 3262, 10022))
        # The terminal hint, challenge randomizer and both upper openings are independently bound.
        for offset in (20, 0, 966, 1754):
            with self.subTest(offset=offset):
                signature = bytearray.fromhex(record["signature_hex"])
                signature[offset] ^= 1
                with self.assertRaises(ScriptFailure):
                    replay({**record, "signature_hex": signature.hex()})

    def test_reference_spend(self):
        tree, vector, _ = PROFILES["reference"]
        record = load_vector(vector)
        result = replay(record, tree)
        self.assertEqual(result, {key: record[key] for key in result})

    def test_annex_free_profiles_fund_all_routes(self):
        for name, fixed_work, witness_size in (("bip", 3242, 3157), ("radix16", 3858, 3760),
                                               ("two-layer", 3374, 3259)):
            with self.subTest(profile=name):
                tree, vector, _ = PROFILES[name]
                record = load_vector(vector)
                self.assertEqual(record["annex_hex"], "")
                result = replay(record, tree)
                self.assertEqual(result, {key: record[key] for key in result})
                signature = bytes.fromhex(record["signature_hex"])
                digest = sha256(CHALLENGE_DOMAIN + bytes.fromhex(record["ring_seed_hex"])
                                + signature[:20] + bytes.fromhex(result["sighash_hex"])).digest()
                _, parent, directions, _ = _decode_challenge(digest)
                work = fixed_work
                for direction, offset in zip(directions, reversed(RING_OFFSETS), strict=True):
                    # A wrap adds one arithmetic dispatch. Parent zero saves one hash block.
                    work += int(parent + offset >= WIDTH) - int(parent == 0)
                    parent = (parent + direction * offset) % WIDTH
                measured = result["measurements"]
                self.assertEqual((measured["witness_bytes"], measured["consumed_work"]), (witness_size, work))
                self.assertLessEqual(fixed_work + DEPTH, register_work_budget(witness_size))

                # The final Merkle sibling must bind the opening to the committed root.
                corrupted = signature[:-1] + bytes([signature[-1] ^ 1])
                with self.assertRaises(ScriptFailure):
                    replay({**record, "signature_hex": corrupted.hex()}, tree)

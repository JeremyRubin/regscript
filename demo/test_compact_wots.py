"""Check the compact WOTS spends against independently derived chain values."""

from concurrent.futures import ThreadPoolExecutor
from copy import copy
from dataclasses import replace
from hashlib import sha256
from pathlib import Path
import re
import unittest

import compact_wots as wots
from fips205_spend import make_p2mr_transaction
from fixtures import WOTS_VECTOR_RECOVERY_KEY, load_vector
from p2mr_hybrid_signatures import tapleaf
from register_fips205 import stack_program
from register_vm import REGISTER_WORK_ALLOWANCE, STACK_LEAF_VERSION, execute_register
from script_vm import ScriptFailure, serialize_witness
from witness_stream import pack_stream


# Profile maps to digit width, chain count and required digit sum.
PROFILES = {4: (4, 32, 240), 5: (5, 26, 500), 8: (8, 16, 2040),
            12: (4, 32, 335), 13: (5, 26, 543), 14: (6, 22, 1141)}


def digits(profile, seed, randomizer, digest):
    encoded = sha256(bytes((2, profile)) + seed + randomizer + digest).digest()
    value = int.from_bytes(encoded, "big")
    width, lanes, _ = PROFILES[profile]
    mask = (1 << width) - 1
    return [(value >> (256 - width * (i + 1))) & mask for i in range(lanes)]


def chain(profile, seed, lane, state, start, stop):
    for step in range(start, stop):
        state = sha256(bytes((0, profile)) + seed + bytes((lane, step)) + state).digest()[:16]
    return state


def commitment(profile, seed, endpoints):
    return sha256(bytes((1, profile)) + seed + b"".join(endpoints)).digest()


def vector_annex(vector):
    size = vector["annex_bytes"]
    return b"\x50" + bytes(size - 1) if size else None


def transaction(code, annex, vector):
    return make_p2mr_transaction(code, annex, leaf_version=STACK_LEAF_VERSION,
                                 sibling_hash=bytes.fromhex(vector["sibling_hex"]))


class CompactWotsTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.vectors = load_vector("compact_wots_spends.json")

    def test_exact_bip_script_and_signed_spend(self):
        draft = (Path(__file__).resolve().parents[1] / "one-time-wots.md").read_text()
        section = draft.split("\n### Script\n", 1)[1].split("\n### ", 1)[0]
        listing, = re.findall(r"(?ms)^```text\n(.*?)^```$", section)
        code = bytes.fromhex(" ".join(line.partition("#")[0] for line in listing.splitlines()))
        v = self.vectors[str(wots.P2MR_PROFILE)]
        self.assertEqual(code.hex(), v["program_hex"])
        self.assertEqual(code[61:], bytes.fromhex(v["commitment_hex"]))
        self.assertEqual(wots.program(wots.P2MR_PROFILE, bytes(32)), code[:61] + bytes(32))
        for field in ("public_seed_hex", "sighash_hex", "witness_sha256"):
            self.assertIn(v[field], draft)
        self.assertIn(WOTS_VECTOR_RECOVERY_KEY.hex(), draft)
        result = wots.replay(v)
        self.assertEqual((result["program_bytes"], result["signature_bytes"], result["witness_bytes"],
                          result["annex_bytes"], result["work"], result["rounds"]),
                         (93, 432, 580, 0, 592, 263))

    def test_single_leaf_vector_round_trip(self):
        vector = wots.make_vector(4, sibling_hash=None)
        self.assertEqual(vector["sibling_hex"], "")
        self.assertEqual(wots.replay(vector), vector["measurements"])

    def test_signed_spends_and_chain_encoding(self):
        fips = stack_program(WOTS_VECTOR_RECOVERY_KEY)
        sibling = tapleaf(fips)
        for profile, (width, lanes, target) in PROFILES.items():
            with self.subTest(profile=profile):
                v = self.vectors[str(profile)]
                self.assertEqual(bytes.fromhex(v["sibling_hex"]), sibling)
                seed = bytes.fromhex(v["public_seed_hex"])
                sig = bytes.fromhex(v["signature_hex"])
                code = bytes.fromhex(v["program_hex"])
                annex = vector_annex(v)
                tx = transaction(code, annex, v)
                digest = tx.context.digest(code, 0xffffffff)
                self.assertEqual(digest.hex(), v["sighash_hex"])
                starts = digits(profile, seed, sig[:16], digest)
                stop = (1 << width) - 1
                self.assertEqual(sum(starts), target)
                self.assertEqual(v["measurements"]["rounds"], lanes * stop - target)
                self.assertEqual(len(sig), 16 + 16 * len(starts))
                endpoints = [chain(profile, seed, i, sig[16*(i+1):16*(i+2)], d, stop)
                             for i, d in enumerate(starts)]
                self.assertEqual(commitment(profile, seed, endpoints).hex(), v["commitment_hex"])
                args = pack_stream(seed + sig)
                witness = serialize_witness([*args, code, tx.control_block] + ([annex] if annex else []))
                self.assertEqual(sha256(witness).hexdigest(), v["witness_sha256"])
                result = execute_register(code, args, tx.control_block,
                                          sighash_context=tx.context, annex=annex)
                self.assertEqual(result.budget_spent, wots.required_work(profile))
                self.assertLessEqual(result.budget_spent, REGISTER_WORK_ALLOWANCE + len(witness))
                self.assertEqual(wots.replay(v), v["measurements"])
                self.assertEqual(annex is None, profile in (12, 13, 14))
                fresh = wots.funded_transaction(profile, bytes.fromhex(v["commitment_hex"]),
                                                bytes.fromhex(v["sibling_hex"]))
                self.assertEqual(len(fresh.context.annex or b""), 1259 if profile == 8 else 0)

    def test_vm_binds_signature_seed_and_transaction(self):
        for profile in PROFILES:
            v = self.vectors[str(profile)]
            seed = bytes.fromhex(v["public_seed_hex"])
            sig = bytes.fromhex(v["signature_hex"])
            code = bytes.fromhex(v["program_hex"])
            annex = vector_annex(v)
            tx = transaction(code, annex, v)
            for name, index in (("seed", 0), ("randomizer", 16), ("first state", 32),
                                ("last state", len(seed + sig) - 1)):
                with self.subTest(profile=profile, field=name):
                    raw = bytearray(seed + sig)
                    raw[index] ^= 1
                    with self.assertRaisesRegex(ScriptFailure, "equality"):
                        execute_register(code, pack_stream(bytes(raw)), tx.control_block,
                                         sighash_context=tx.context, annex=annex)
            args = pack_stream(seed + sig)
            with self.subTest(profile=profile, field="outputs"):
                changed = replace(tx.context, sha_outputs=bytes(32))
                with self.assertRaisesRegex(ScriptFailure, "equality"):
                    execute_register(code, args, tx.control_block, sighash_context=changed, annex=annex)
            if annex:
                with self.subTest(profile=profile, field="annex"):
                    changed_annex = annex[:-1] + b"\x01"
                    changed = replace(tx.context, annex=changed_annex)
                    with self.assertRaisesRegex(ScriptFailure, "equality"):
                        execute_register(code, args, tx.control_block, sighash_context=changed,
                                         annex=changed_annex)
            with self.subTest(profile=profile, field="trailing witness bytes"):
                with self.assertRaisesRegex(ValueError, "unconsumed"):
                    execute_register(code, pack_stream(seed + sig + b"\x00"), tx.control_block,
                                     sighash_context=tx.context, annex=annex)

    def test_one_reservation_across_threads_and_handles(self):
        key = wots.CompactKey(wots.P2MR_PROFILE)
        digests = [bytes(32), bytes([1]) * 32]
        with ThreadPoolExecutor(max_workers=2) as pool:
            futures = [pool.submit(handle.sign_once, digest)
                       for handle, digest in zip((key, copy(key)), digests)]
        signed = [i for i, future in enumerate(futures) if future.exception() is None]
        self.assertEqual(len(signed), 1)
        i, = signed
        sig = futures[i].result()
        self.assertTrue(wots.verify(wots.P2MR_PROFILE, key.public_seed, key.commitment, digests[i], sig))
        with self.assertRaisesRegex(ValueError, "already retired"):
            futures[1 - i].result()

    def test_fixed_sum_and_exact_funding_are_independent_checks(self):
        for profile, (width, lanes, target) in PROFILES.items():
            for invalid_sum in ((False, True) if profile == 8 else (True,)):
                with self.subTest(profile=profile, invalid_sum=invalid_sum):
                    # Each case gets a distinct, disposable key and signs its own annex.
                    salt = bytes((profile, invalid_sum))
                    seed = sha256(b"test public seed" + salt).digest()[:16]
                    stop = (1 << width) - 1
                    secrets = [sha256(b"test secret" + salt + bytes([i])).digest()[:16]
                               for i in range(lanes)]
                    ends = [chain(profile, seed, i, x, 0, stop) for i, x in enumerate(secrets)]
                    key = commitment(profile, seed, ends)
                    code = wots.program(profile, key)
                    v = self.vectors[str(profile)]
                    # One byte below the valid boundary, or ample work for a malformed sum.
                    funded = wots.funded_transaction(profile, key, bytes.fromhex(v["sibling_hex"]))
                    length = 8192 if invalid_sum else len(funded.context.annex) - 1
                    annex = b"\x50" + bytes(length - 1)
                    tx = transaction(code, annex, v)
                    digest = tx.context.digest(code, 0xffffffff)
                    for counter in range(1 << 16):
                        randomizer = counter.to_bytes(16, "big")
                        starts = digits(profile, seed, randomizer, digest)
                        if (sum(starts) != target) == invalid_sum:
                            break
                    else:
                        self.fail("no matching test representative")
                    # Both signatures reconstruct Q; only one has admissible digits.
                    sig = randomizer + b"".join(chain(profile, seed, i, x, 0, d)
                                                for i, (x, d) in enumerate(zip(secrets, starts)))
                    self.assertEqual(wots.verify(profile, seed, key, digest, sig), not invalid_sum)
                    message = "equality" if invalid_sum else "work budget exhausted"
                    with self.assertRaisesRegex(ScriptFailure, message):
                        execute_register(code, pack_stream(seed + sig), tx.control_block,
                                         sighash_context=tx.context, annex=annex)


if __name__ == "__main__":
    unittest.main()

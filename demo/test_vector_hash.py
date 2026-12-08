from hashlib import sha256
import unittest
from unittest.mock import patch

from fips205_reference import FORS_HEIGHT, FORS_TREES, WOTS_CHAINS, XMSS_HEIGHT, trace_verify
from fixtures import load_vector
from indexed_hash import IndexedHashError, chain, chainset
from vector_hash import map_chains, map_hashes


class VectorHashTests(unittest.TestCase):
    def test_scalar_chain_prefix_charge(self):
        state = bytes(range(16))
        for prefix_bytes in (0, 35, 36, 63, 64, 65, 82, 127, 128):
            prefix = (bytes(prefix_bytes // 2), bytes(prefix_bytes - prefix_bytes // 2))
            for rounds in (0, 1, 3, 255):
                with self.subTest(prefix_bytes=prefix_bytes, rounds=rounds):
                    charged = []
                    result = chain(prefix, state, 0, rounds, 4, 16,
                                   debit=charged.append, prepared_prefix=True)
                    full, tail = divmod(prefix_bytes, 64)
                    suffix_blocks = (tail + 4 + 16 + 72) // 64
                    expected = 2 + (full if rounds else 0) + rounds * suffix_blocks
                    self.assertEqual(charged, [expected])
                    original = chain(prefix, state, 0, rounds, 4, 16)
                    self.assertEqual((result.values, result.blocks), (original.values, original.blocks))
                    self.assertEqual(result.work, expected)

    def test_prefix_segments_are_charged_once_per_chain(self):
        # Both vectors produce the same 64-byte prefix with different setup costs.
        one = chain([bytes(64)], bytes(16), 2, 15, 4, 16, prepared_prefix=True)
        many = chain([bytes(4)] * 16, bytes(16), 2, 15, 4, 16, prepared_prefix=True)
        self.assertEqual((one.values, one.blocks), (many.values, many.blocks))
        self.assertEqual((one.work, many.work), (16, 18))

    def test_scalar_chain_reserves_prefix_and_rounds_before_hashing(self):
        def reject(work):
            self.assertEqual(work, 6)  # Setup 2 + one full prefix block + three suffix blocks.
            raise ValueError("budget exhausted")

        with patch("indexed_hash.sha256", side_effect=AssertionError("hash before debit")):
            with self.assertRaisesRegex(ValueError, "budget exhausted"):
                chain((bytes(64),), bytes(16), 0, 3, 4, 16, debit=reject, prepared_prefix=True)

    def test_every_lane_of_a_signed_fips_spend(self):
        vector = load_vector("studies/compact_fips205_hints_spend.json")
        key = bytes.fromhex(vector["public_key_hex"])
        trace = trace_verify(key, bytes.fromhex(vector["sighash_hex"]), bytes.fromhex(vector["signature_hex"]))
        self.assertTrue(trace.valid)
        offset = 1 + FORS_TREES * (1 + FORS_HEIGHT)
        for layer, starts in enumerate(trace.wots_digits):
            prefix = (key[:16] + bytes(48), bytes([layer]), trace.tree_addresses[layer],
                      b"\x00", trace.keypair_addresses[layer])
            states = trace.signature_parts[offset:offset + WOTS_CHAINS]
            batch = map_chains(prefix, starts, states, 15, 4, 16)
            self.assertEqual(batch, chainset(prefix, starts, states, 15, 4, 16))
            for lane, (state, start) in enumerate(zip(states, starts)):
                single = chain((*prefix, lane.to_bytes(4, "big")), state, start, 15, 4, 16)
                self.assertEqual(batch.values[lane], single.values[0])
            offset += WOTS_CHAINS + XMSS_HEIGHT

    def test_vector_hash_supports_unequal_item_lengths(self):
        prefix = (b"record", b"")
        items = (b"", bytes(48), bytes(520))
        charged = []
        result = map_hashes(prefix, items, 2, 20, debit=charged.append)
        messages = [b"record" + i.to_bytes(2, "big") + x for i, x in enumerate(items)]
        self.assertEqual(result.values, tuple(sha256(m).digest()[:20] for m in messages))
        blocks = sum((len(m) + 72) // 64 for m in messages)
        self.assertEqual((result.calls, result.blocks), (len(items), blocks))
        self.assertEqual(charged, [result.work])
        self.assertEqual(result.work, 2 + blocks + len(items))

    def test_validate_and_reserve_all_lanes_before_hashing(self):
        def reject(_):
            raise ValueError("budget exhausted")

        with patch("vector_hash.sha256", side_effect=AssertionError("hashed before reserve")):
            with self.assertRaisesRegex(ValueError, "budget exhausted"):
                map_chains((), (0, 0), (b"a", b"b"), 256, 1, 1, debit=reject)
            with self.assertRaises(IndexedHashError):
                map_chains((), (0, 0), (b"a", b""), 256, 1, 1, debit=reject)
            with self.assertRaises(IndexedHashError):
                map_hashes((bytes(510),), (bytes(16), bytes(520)), 1, 4, debit=reject)
            skipped = map_chains((), (256,), (b"x",), 256, 1, 1)
            self.assertEqual((skipped.values, skipped.calls, skipped.work), ((b"x",), 0, 2))

    def test_map_uses_the_scalar_preimage_limits(self):
        self.assertEqual(map_hashes([b""] * 62, [b"x"] * 64, 1, 32).calls, 64)
        self.assertEqual(map_chains([b""] * 61, [0], [b"x"], 256, 1, 1).calls, 256)
        for invoke in (lambda: map_hashes([b""] * 63, [b"x"], 1, 16),
                       lambda: map_chains([b""] * 62, [0], [b"x"], 1, 1, 1),
                       lambda: map_chains([], [0], [b"x"], 257, 2, 1),
                       lambda: map_chains([], [0], [b"x"], 257, 1, 1),
                       lambda: map_hashes([], [b"x"] * 65, 1, 16)):
            with self.assertRaises(IndexedHashError):
                invoke()

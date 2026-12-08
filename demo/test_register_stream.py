"""Check signed SHA2-128s spends with a canonical read-only witness stream."""

import unittest

from fips205_reference import trace_verify
from fips205_spend import make_p2mr_transaction
from fixtures import load_vector
from register_fips205 import program
from register_stream import replay, witness_stream
from register_vm import LEAF_VERSION, PAGE_PRICED_LEAF_VERSION, STREAM_LEAF_VERSION, execute_register
from witness_stream import pack_pages


class RegisterStreamSpendTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.vector = load_vector("studies/register_stream_spends.json")
        cls.key = bytes.fromhex(cls.vector["public_key_hex"])
        cls.code = program(cls.key)
        cls.signature = bytes.fromhex(cls.vector["natural"]["signature_hex"])
        cls.tx = make_p2mr_transaction(cls.code, leaf_version=STREAM_LEAF_VERSION)
        cls.pages = pack_pages(witness_stream(cls.key, cls.signature))

    def execute(self, pages):
        return execute_register(self.code, pages, self.tx.control_block, research=True, sighash_context=self.tx.context)

    def test_signed_spends_and_work_bound(self):
        for name in ("natural", "funded"):
            with self.subTest(vector=name):
                sample = self.vector[name]
                report = replay(self.key, sample)
                for field in ("rounds", "work", "witness_bytes"):
                    self.assertEqual(report[field], sample[field])
                self.assertEqual(report["program_bytes"], 199)
                self.assertEqual(report["work"], 3354 + 3 * report["rounds"])
                if name == "funded":
                    self.assertEqual(report["work"] + 3 * (3570 - report["rounds"]),
                                     50 + report["witness_bytes"])

    def test_stream_has_one_wire_encoding(self):
        alternate = [self.pages[0][:-1], self.pages[0][-1:] + self.pages[1], *self.pages[2:]]
        self.assertEqual(b"".join(alternate), b"".join(self.pages))
        with self.assertRaisesRegex(ValueError, "noncanonical"):
            self.execute(alternate)
        data = b"".join(self.pages)
        with self.assertRaisesRegex(ValueError, "exhausted"):
            self.execute(pack_pages(data[:-1]))
        with self.assertRaisesRegex(ValueError, "unconsumed"):
            self.execute(pack_pages(data + b"\x00"))

    def test_page_priced_signed_spends(self):
        vector = load_vector("studies/register_page_priced_spends.json")
        key = bytes.fromhex(vector["public_key_hex"])
        for name in ("natural", "funded"):
            with self.subTest(vector=name):
                sample = vector[name]
                result = replay(key, sample, leaf_version=PAGE_PRICED_LEAF_VERSION)
                self.assertEqual(result["work"], 2367 + result["witness_pages"] + 3 * result["rounds"])
                self.assertEqual(result["witness_bytes"], 8253 if name == "natural" else 13061)
                self.assertEqual(result["program_bytes"], 199)
                if name == "funded":
                    self.assertEqual(result["work"] + 3 * (3570 - result["rounds"]),
                                     50 + result["witness_bytes"])
                with self.assertRaisesRegex(ValueError, "invalid signed"):
                    replay(key, sample, leaf_version=STREAM_LEAF_VERSION)

    def test_program_authenticates_metadata_and_signature(self):
        data = b"".join(self.pages)
        for offset in (0, 128, len(data) - 1):
            with self.subTest(offset=offset):
                changed = data[:offset] + bytes((data[offset] ^ 1,)) + data[offset + 1:]
                with self.assertRaises(ValueError):
                    self.execute(pack_pages(changed))

    def test_signature_binds_new_leaf_version(self):
        original = make_p2mr_transaction(self.code, leaf_version=LEAF_VERSION)
        message = original.context.digest(self.code, 0xffffffff)
        self.assertFalse(trace_verify(self.key, message, self.signature).valid)
        with self.assertRaisesRegex(ValueError, "version"):
            execute_register(self.code, self.pages, original.control_block, research=True, sighash_context=self.tx.context)


if __name__ == "__main__":
    unittest.main()

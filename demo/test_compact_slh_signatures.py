"""Full-size subtree directory enrollment, wire expansion and VM rejection tests."""

from pathlib import Path
import unittest

from compact_slh_signatures import (
    BODY_BYTES, CERT_BYTES, COMPACT_BYTES, Directory, execute_compact, expand_signature, replay,
)
from deque_signatures import replay as replay_packed
from register_fips205 import declared_verifier
from fixtures import VECTOR_DIR, load_vector
from register_vm import register_work_budget
from script_vm import ScriptFailure


class CompactSlhTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.fixture = load_vector("compact_slh_spend.json")
        cls.pk = bytes.fromhex(cls.fixture["public_key_hex"])
        cls.root = bytes.fromhex(cls.fixture["directory_root_hex"])
        cls.compact = bytes.fromhex(cls.fixture["compact_signature_hex"])
        cls.certificate = bytes.fromhex(cls.fixture["top_certificate_hex"])
        cls.message = bytes.fromhex(cls.fixture["sighash_hex"])
        length = cls.fixture["annex_bytes"]
        cls.annex = b"\x50" + bytes(length - 1) if length else None
        raw = (VECTOR_DIR / "compact_slh_catalog.bin").read_bytes()
        record_bytes = 16 + CERT_BYTES
        cls.records = tuple((raw[i:i+16], raw[i+16:i+record_bytes])
                            for i in range(0, len(raw), record_bytes))

    def test_literal_script_and_signed_replay(self):
        draft = (Path(__file__).parent.parent / "compact-slh-signatures.md").read_text()
        section = draft.split("### Exact program\n")[1].split("\n## ")[0]
        code = bytes.fromhex(section.split("```text\n")[1].split("\n```")[0])
        program, stream, _, receipt = replay_packed(load_vector("deque/compact-slh.json"))
        self.assertEqual(code, program)
        self.assertEqual(code, declared_verifier(stream[64:96], opening="witness", directory_root=code[-32:]))
        self.assertEqual(receipt.budget_spent, 7672)

    def test_historical_signed_replay(self):
        result = replay(self.fixture)
        self.assertEqual((result["program_bytes"], result["signature_bytes"],
                          result["expanded_signature_bytes"], result["witness_bytes"]),
                         (239, 7440, 7856, 7846))
        self.assertEqual(result["work"], 3473 + result["rounds"] + result["active_chains"])
        self.assertLessEqual(result["max_work"], register_work_budget(result["natural_witness_bytes"]))

    def test_all_certificates_and_exact_round_trip(self):
        directory = Directory.checked(self.pk, self.records)
        self.assertEqual(directory.root, self.root)
        full = expand_signature(self.pk, self.message, self.root, self.compact, self.certificate)
        self.assertEqual(directory.compress(self.message, full), self.compact)
        self.assertEqual(full[-CERT_BYTES:], self.records[self.fixture["subtree_index"]][1])
        with self.assertRaisesRegex(ValueError, "certificate directory"):
            Directory.checked(self.pk, (self.records[1], self.records[0], *self.records[2:]))

    def test_vm_rejects_changed_lower_opening_or_directory_path(self):
        # Change a bottom FORS opening, the first WOTS state, and both ends of the directory path.
        for offset in (16, 16 * (1 + 14 * 13), BODY_BYTES, COMPACT_BYTES - 1):
            corrupted = bytearray(self.compact)
            corrupted[offset] ^= 1
            with self.subTest(offset=offset), self.assertRaisesRegex(ScriptFailure, "equality"):
                execute_compact(self.pk, self.root, bytes(corrupted), self.annex)

    def test_expansion_requires_correct_archive_entry_and_opening(self):
        with self.assertRaisesRegex(ValueError, "expanded FIPS"):
            expand_signature(self.pk, self.message, self.root, self.compact, self.records[0][1])
        with self.assertRaisesRegex(ValueError, "directory proof"):
            expand_signature(self.pk, self.message, bytes(32), self.compact, self.certificate)


if __name__ == "__main__":
    unittest.main()

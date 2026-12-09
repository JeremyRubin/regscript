"""Meaningful executable vectors for candidate V_COMPRESSED opcodes."""

import unittest
from dataclasses import replace
from hashlib import sha256

from fips205_spend import make_p2mr_transaction
from inline_repeat import Literal, Repeat, compact_size, encode
from script_vm import (
    CostSchedule,
    ScriptFailure,
    SighashContext,
    decode_script,
    decode_script_num,
    encode_script,
    encode_script_num,
    execute,
    execute_compressed,
    serialize_witness,
    witness_size,
)


CONTROL = bytes([0xC3]) + bytes(32)


def context(annex=None, *, program=None):
    spent = b"\x52\x20" + bytes.fromhex("77" * 32)
    if program is not None:
        spent = make_p2mr_transaction(program, annex, sibling_hash=CONTROL[1:]).context.input_scriptpubkey
    return SighashContext(
        version=2,
        lock_time=500,
        sha_prevouts=bytes.fromhex("11" * 32),
        sha_amounts=bytes.fromhex("22" * 32),
        sha_scriptpubkeys=bytes.fromhex("33" * 32),
        sha_sequences=bytes.fromhex("44" * 32),
        sha_outputs=bytes.fromhex("55" * 32),
        input_index=3,
        annex=annex,
        input_outpoint=bytes(range(36)),
        input_amount=123_456,
        input_scriptpubkey=spent,
        input_sequence=bytes.fromhex("feffffff"),
        sha_single_output=bytes.fromhex("66" * 32),
    )


def independent_sighash(encoded_script, codesep_pos, annex=None, hash_type=0):
    """Construct the BIP 341/342 preimage without VM helpers."""
    leaf_tag = sha256(b"TapLeaf").digest()
    leaf_message = (
        b"\xc2" + compact_size(len(encoded_script)) + encoded_script
    )
    leaf = sha256(leaf_tag + leaf_tag + leaf_message).digest()
    sigmsg = (
        bytes([hash_type])
        + (2).to_bytes(4, "little")
        + (500).to_bytes(4, "little")
    )
    if not hash_type & 0x80:
        sigmsg += (bytes.fromhex("11" * 32) + bytes.fromhex("22" * 32)
                   + bytes.fromhex("33" * 32) + bytes.fromhex("44" * 32))
    if hash_type & 3 not in (2, 3):
        sigmsg += bytes.fromhex("55" * 32)
    sigmsg += bytes([2 + int(annex is not None)])
    if hash_type & 0x80:
        sigmsg += (bytes(range(36)) + (123_456).to_bytes(8, "little")
                   + b"\x22\x52\x20" + bytes.fromhex("77" * 32)
                   + bytes.fromhex("feffffff"))
    else:
        sigmsg += (3).to_bytes(4, "little")
    if annex is not None:
        sigmsg += sha256(compact_size(len(annex)) + annex).digest()
    if hash_type & 3 == 3:
        sigmsg += bytes.fromhex("66" * 32)
    preimage = b"\x00" + sigmsg + leaf + b"\x00" + codesep_pos.to_bytes(4, "little")
    sighash_tag = sha256(b"TapSighash").digest()
    return sha256(sighash_tag + sighash_tag + preimage).digest()


def simple_run(instructions, initial_stack=(), *, require_cleanstack=False, **kwargs):
    script = encode_script(instructions)
    return execute(
        script,
        initial_stack,
        witness_items=[*initial_stack, script, CONTROL],
        require_cleanstack=require_cleanstack,
        **kwargs,
    )


class ScriptNumberAndWitnessTests(unittest.TestCase):
    def test_signed_magnitude_boundaries_and_nonminimal_values(self):
        expected = {
            -255: "ff80", -128: "8080", -1: "81", 0: "",
            127: "7f", 128: "8000", 255: "ff00", 256: "0001",
        }
        for value, encoded in expected.items():
            self.assertEqual(encode_script_num(value).hex(), encoded)
            self.assertEqual(decode_script_num(bytes.fromhex(encoded)), value)
        for encoded in ("00", "80", "0000", "0080", "0100"):
            with self.subTest(encoded=encoded), self.assertRaises(ScriptFailure):
                decode_script_num(bytes.fromhex(encoded))

    def test_witness_serialization_counts_item_and_length_prefixes(self):
        items = [b"", b"a" * 252, b"b" * 253]
        physical = serialize_witness(items)
        self.assertEqual(physical[:3], b"\x03\x00\xfc")
        self.assertEqual(physical[255:258], b"\xfd\xfd\x00")
        self.assertEqual(witness_size(items), 1 + 1 + 1 + 252 + 3 + 253)

    def test_large_repeated_script_respects_physical_position_budget(self):
        encoded = encode((
            Repeat(200, (Literal(b"\xab" * 250),)),
            Literal(b"\x51"),
        ))
        result = execute_compressed(
            encoded, (), bytes([0xC3]) + bytes(32),
            annex=b"\x50" + bytes(50_000),
        )
        self.assertEqual(result.stack, (b"\x01",))
        self.assertEqual(result.decoded_positions, 50_001)
        self.assertEqual(result.codesep_pos, 49_999)

    def test_bytecode_pushes_have_one_logical_position(self):
        script = encode_script([
            b"x" * 80, 1, 16, "SHA256V"
        ])
        self.assertEqual(script[0], 0x4C)
        self.assertEqual(len(decode_script(script)), 4)

    def test_legacy_numbers_allow_nonminimal_encodings(self):
        self.assertEqual(
            simple_run([b"\x00\x00", 1, "ADD", 1, "NUMEQUAL"]).stack,
            (b"\x01",),
        )
        self.assertEqual(
            simple_run([b"\x01", b"\x00\x00", "PICK", "EQUAL"]).stack,
            (b"\x01",),
        )
        self.assertEqual(
            simple_run([b"\x01", b"\x02", b"\x01\x00", "ROLL"]).stack,
            (b"\x02", b"\x01"),
        )


class CryptographicOpcodeTests(unittest.TestCase):

    def test_less_than_or_equal_for_wots_chain_control(self):
        for left, right, expected in ((0, 0, b"\x01"),
                                      (0, 1, b"\x01"),
                                      (1, 0, b""),
                                      (15, 15, b"\x01")):
            with self.subTest(left=left, right=right):
                self.assertEqual(
                    simple_run([left, right, "LESSTHANOREQUAL"]).stack,
                    (expected,),
                )

    def test_existing_hashes_share_budget(self):
        result = simple_run([b"abc", "SHA256", "HASH256"])
        self.assertEqual(
            result.stack,
            (sha256(sha256(sha256(b"abc").digest()).digest()).digest(),),
        )
        self.assertEqual(result.budget_spent, 3)
        self.assertEqual(result.hash_compression_blocks, 3)

class SighashPushTests(unittest.TestCase):
    def test_sighash_push_matches_independent_bip341_digest(self):
        script = encode_script([0, "PUSHSIGHASH"])
        result = simple_run([0, "PUSHSIGHASH"], sighash_context=context())
        self.assertEqual(result.stack, (independent_sighash(script, 0xFFFFFFFF),))
        self.assertEqual(result.budget_spent, 25)


class SighashContextTests(unittest.TestCase):
    def test_default_preimage_fields_and_annex_commitment(self):
        encoded = b"encoded"
        no_annex = context()
        self.assertEqual(len(no_annex.preimage(encoded, 0xFFFFFFFF)), 212)
        self.assertEqual(no_annex.sigmsg()[0], 0)
        self.assertEqual(no_annex.sigmsg()[-5], 2)
        annex = b"\x50annex"
        with_annex = context(annex)
        self.assertEqual(len(with_annex.preimage(encoded, 0xFFFFFFFF)), 244)
        self.assertEqual(with_annex.sigmsg()[-32:],
                         sha256(b"\x06" + annex).digest())
        self.assertNotEqual(no_annex.digest(encoded, 0xFFFFFFFF),
                            with_annex.digest(encoded, 0xFFFFFFFF))

    def test_push_matches_independent_sighash_for_all_hash_types(self):
        for hash_type in (0, 1, 2, 3, 0x81, 0x82, 0x83):
            with self.subTest(hash_type=hash_type):
                script = encode_script([hash_type, "PUSHSIGHASH"])
                result = simple_run([hash_type, "PUSHSIGHASH"],
                                    sighash_context=context())
                self.assertEqual(result.stack, (
                    independent_sighash(script, 0xFFFFFFFF,
                                        hash_type=hash_type),
                ))
                self.assertEqual(result.budget_spent, 25)

    def test_hash_type_selects_transaction_commitments(self):
        script = encode_script([0, "PUSHSIGHASH"])
        base = context()
        changed_outputs = replace(base, sha_outputs=bytes.fromhex("aa" * 32))
        for hash_type in (0, 1, 0x81):
            self.assertNotEqual(
                base.digest(script, 0xFFFFFFFF, hash_type),
                changed_outputs.digest(script, 0xFFFFFFFF, hash_type),
            )
        for hash_type in (2, 3, 0x82, 0x83):
            self.assertEqual(
                base.digest(script, 0xFFFFFFFF, hash_type),
                changed_outputs.digest(script, 0xFFFFFFFF, hash_type),
            )
        changed_prevouts = replace(base, sha_prevouts=bytes.fromhex("aa" * 32))
        self.assertNotEqual(base.digest(script, 0xFFFFFFFF),
                            changed_prevouts.digest(script, 0xFFFFFFFF))
        for hash_type in (0x81, 0x82, 0x83):
            self.assertEqual(
                base.digest(script, 0xFFFFFFFF, hash_type),
                changed_prevouts.digest(script, 0xFFFFFFFF, hash_type),
            )

    def test_push_rejects_invalid_flags_and_missing_context(self):
        for flag in (4, 0x80, -1):
            with self.subTest(flag=flag), self.assertRaises(ScriptFailure):
                simple_run([flag, "PUSHSIGHASH"],
                           sighash_context=context())
        with self.assertRaisesRegex(ScriptFailure, "transaction context"):
            simple_run([0, "PUSHSIGHASH"])
        with self.assertRaisesRegex(ScriptFailure, "corresponding output"):
            simple_run([3, "PUSHSIGHASH"],
                       sighash_context=replace(context(),
                                               sha_single_output=None))
        with self.assertRaisesRegex(ScriptFailure, "current input data"):
            simple_run([0x81, "PUSHSIGHASH"],
                       sighash_context=replace(context(),
                                               input_outpoint=None))

    def test_encoded_leaf_and_expanded_codeseparator_positions(self):
        body = encode_script(["CODESEPARATOR"])
        push = encode_script([0, "PUSHSIGHASH"])
        encoded = encode([Repeat(2, (Literal(body),)), Literal(push)])
        result = execute_compressed(
            encoded, [], CONTROL, sighash_context=context(program=encoded),
        )
        self.assertEqual(result.codesep_pos, 1)
        self.assertEqual(result.decoded_positions, 4)
        self.assertEqual(result.stack, (independent_sighash(encoded, 1),))
        other = encode([Literal(body + body + push)])
        self.assertNotEqual(context().tapleaf_hash(encoded),
                            context().tapleaf_hash(other))
        self.assertNotEqual(context().digest(encoded, 1),
                            context().digest(other, 1))

    def test_skipped_separator_and_annex_match_witness(self):
        script = encode_script([
            0, "IF", "CODESEPARATOR", "ENDIF", 0, "PUSHSIGHASH",
        ])
        encoded = encode([Literal(script)])
        annex = b"\x50x"
        result = execute_compressed(
            encoded, [], CONTROL, annex=annex,
            sighash_context=context(annex, program=encoded),
        )
        self.assertEqual(result.codesep_pos, 0xFFFFFFFF)
        self.assertEqual(result.stack,
                         (independent_sighash(encoded, 0xFFFFFFFF, annex),))
        with self.assertRaisesRegex(ScriptFailure, "annex differs"):
            execute_compressed(encoded, [], CONTROL, annex=annex,
                               sighash_context=context(program=encoded))

    def test_each_push_tracks_latest_separator(self):
        script = encode_script([
            0, "PUSHSIGHASH", "CODESEPARATOR", 0, "PUSHSIGHASH",
        ])
        encoded = encode([Literal(script)])
        result = execute_compressed(
            encoded, [], CONTROL, sighash_context=context(program=encoded),
            require_cleanstack=False,
        )
        self.assertEqual(result.stack, (
            independent_sighash(encoded, 0xFFFFFFFF),
            independent_sighash(encoded, 2),
        ))
        self.assertEqual(result.budget_spent, 50)
        self.assertEqual(result.codesep_pos, 2)

    def test_no_fake_checksig_and_op_success_short_circuit(self):
        with self.assertRaisesRegex(ScriptFailure, "signature and verifier"):
            simple_run([bytes(64), bytes(32), "CHECKSIG"], sighash_context=context())
        checksig_script = encode_script([bytes(64), bytes(32), "CHECKSIG"])
        result = simple_run(
            [bytes(64), bytes(32), "CHECKSIG"], sighash_context=context(),
            checksig=lambda sig, pubkey, digest: (
                sig == bytes(64) and pubkey == bytes(32)
                and digest == independent_sighash(checksig_script, 0xFFFFFFFF)
            ),
        )
        self.assertEqual(result.stack, (b"\x01",))
        # OP_SUCCESSx succeeds even in a skipped branch and before malformed
        # trailing pushdata, as BIP 342 specifies for unassigned bytes.
        result = simple_run([0, "IF"] + ["ENDIF"], require_cleanstack=False)
        self.assertEqual(result.stack, ())
        raw = b"\x00\x63\x50\x4c"
        success = execute(raw, [], witness_items=[raw, CONTROL])
        self.assertTrue(success.success_by_op_success)
        self.assertEqual(success.decoded_positions, 3)

    def test_nested_skipped_branches_use_outer_execution_state(self):
        result = simple_run(
            [0, "IF", 0, "IF", 1, "ELSE", 1, "ENDIF", "ELSE", 1, "ENDIF"],
            require_cleanstack=True,
        )
        self.assertEqual(result.stack, (b"\x01",))


if __name__ == "__main__":
    unittest.main()

from dataclasses import replace
from hashlib import sha256
import unittest

from curves.fixture_signer import bip340
from fips205_spend import SIBLING_HASH, make_p2mr_transaction
from inline_repeat import compact_size
from register_auth import RegisterAuth
from register_fips205 import byte, emit
from register_policy import PolicyOp, TimelockMode
from register_vm import Op, STACK_LEAF_VERSION, execute_register, policy_const, policy_op
from script_vm import ScriptFailure


class RegisterAuthTest(unittest.TestCase):
    def setUp(self):
        self.program = b"register program"
        self.annex = b"\x50annex"
        self.tx = make_p2mr_transaction(self.program, self.annex, leaf_version=STACK_LEAF_VERSION)

    def checker(self, **fields):
        ctx = replace(self.tx.context, **fields)
        annex_hash = None if ctx.annex is None else sha256(compact_size(len(ctx.annex)) + ctx.annex).digest()
        return RegisterAuth(ctx, ctx.tapleaf_hash(self.program), annex_hash)

    def test_schnorr_spends_with_all_transaction_hash_types(self):
        secret = (3).to_bytes(32, "big")
        key, signature, message, valid = range(4)
        prefix = policy_op(PolicyOp.LOADCURVE, 0) + bytes((0, 0))  # secp256k1
        prefix += policy_const(key, bip340.pubkey_gen(secret)) + emit(Op.READ, signature, 64)
        site = 7
        cases = [(flag, SIBLING_HASH) for flag in (0, 1, 2, 3, 0x81, 0x82, 0x83)]
        for flag, sibling in [*cases, (0, None)]:
            with self.subTest(flag=flag, sibling=sibling):
                code = b"".join((
                    prefix, policy_op(PolicyOp.SIGSITE, 0, byte(site)), emit(Op.SIGHASH, message, flag),
                    policy_op(PolicyOp.BIP340SCHNORR, valid, key, signature, message),
                    policy_op(PolicyOp.VERIFY, 0, valid),
                ))
                tx = make_p2mr_transaction(code, self.annex, leaf_version=STACK_LEAF_VERSION,
                                           sibling_hash=sibling)
                digest = tx.context.digest(code, site, flag)
                sig = bip340.schnorr_sign(digest, secret, bytes(32))
                result = execute_register(code, [sig], tx.control_block, sighash_context=tx.context,
                                          annex=self.annex)
                self.assertEqual(result.budget_spent, 236)
                if sibling is None:
                    self.assertEqual(tx.control_block, b"\xe9")
                    self.assertEqual(tx.output_program, tx.context.tapleaf_hash(code))
                    with self.assertRaises(ScriptFailure):
                        execute_register(code, [b""], tx.control_block, sighash_context=tx.context,
                                         annex=self.annex)
                # Every hash type commits to the annex.
                annex = self.annex + bytes(1)
                with self.assertRaisesRegex(ScriptFailure, "verification failed"):
                    execute_register(code, [sig], tx.control_block,
                                     sighash_context=replace(tx.context, annex=annex), annex=annex)

    def test_signature_sites(self):
        checker = self.checker()
        flag, site = 0x81, 257
        for position in (0xffffffff, site, 12, site):
            with self.subTest(position=position):
                checker.select_site(position)
                self.assertEqual(checker.digest(flag), self.tx.context.digest(self.program, position, flag))
        for invalid in (-1, 1 << 32):
            with self.assertRaises(ScriptFailure):
                checker.select_site(invalid)

    def test_invalid_transaction_hash_types_and_missing_single_output(self):
        for flag in (0x04, 0x80, 0xff):
            with self.subTest(flag=flag), self.assertRaisesRegex(ScriptFailure, "undefined BIP 341 hash type"):
                self.checker().digest(flag)
        for flag in (0x03, 0x83):
            with self.subTest(flag=flag), self.assertRaisesRegex(ScriptFailure, "no corresponding output"):
                self.checker(sha_single_output=None).digest(flag)

    def test_absolute_locks(self):
        height, timestamp = TimelockMode.ABS_HEIGHT, TimelockMode.ABS_TIME
        by_height = self.checker(lock_time=499_999_999)
        by_time = self.checker(lock_time=500_000_000)
        self.assertTrue(by_height.check_timelock(height, 499_999_999))
        self.assertTrue(by_time.check_timelock(timestamp, 500_000_000))
        self.assertFalse(by_height.check_timelock(timestamp, 499_999_999))
        self.assertFalse(by_time.check_timelock(height, 500_000_000))
        self.assertFalse(by_time.check_timelock(height, 499_999_999))
        self.assertFalse(by_time.check_timelock(timestamp, 499_999_999))
        self.assertFalse(by_time.check_timelock(timestamp, 500_000_001))
        self.assertFalse(by_height.check_timelock(height, -1))
        for sequence in (None, bytes([255]) * 4):
            self.assertFalse(self.checker(lock_time=100, input_sequence=sequence).check_timelock(height, 1))

    def test_relative_locks(self):
        blocks, time512 = TimelockMode.REL_BLOCKS, TimelockMode.REL_TIME512
        # BIP 68 ignores bit 21 in the transaction's sequence.
        sequence = ((1 << 22) | (1 << 21) | 19).to_bytes(4, "little")
        by_time = self.checker(input_sequence=sequence)
        self.assertTrue(by_time.check_timelock(time512, 19))
        self.assertFalse(by_time.check_timelock(time512, 20))
        self.assertFalse(by_time.check_timelock(blocks, 19))
        by_blocks = self.checker(input_sequence=(0xffff).to_bytes(4, "little"))
        self.assertTrue(by_blocks.check_timelock(blocks, 0xffff))
        self.assertFalse(by_blocks.check_timelock(time512, 19))
        for count in (-1, 1 << 16, 1 << 22, 1 << 31):
            with self.subTest(count=count):
                self.assertFalse(by_blocks.check_timelock(blocks, count))
        self.assertTrue(self.checker(version=0x80000000, input_sequence=bytes(4)).check_timelock(blocks, 0))
        self.assertFalse(by_time.check_timelock(blocks, 0))
        self.assertFalse(self.checker(version=1, input_sequence=sequence).check_timelock(time512, 0))
        self.assertFalse(self.checker(input_sequence=None).check_timelock(blocks, 0))
        disabled = ((1 << 31) | 19).to_bytes(4, "little")
        self.assertFalse(self.checker(input_sequence=disabled).check_timelock(blocks, 0))

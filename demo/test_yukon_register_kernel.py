"""Conformance of the isolated register kernel to the signed P2MR trace."""

from hashlib import sha256
from unittest import TestCase

from script_vm import ScriptFailure
from witness_stream import pack_stream
from yukon_register_kernel import ENDPOINT, FIRST_REQUEST, STEPS, _execute, compare, register_chain


class YukonRegisterKernelTest(TestCase):
    def test_p2mr_chain(self):
        request = bytearray(FIRST_REQUEST)
        for _ in range(STEPS):
            digest = sha256(request).digest()
            request[16:32] = digest[:15] + bytes([digest[15] & 7])
            request[48] = int.from_bytes(digest[16:], 'little') % 35
            request[4] += 1
        self.assertEqual(bytes(request[16:32]) + request[48:49], ENDPOINT)
        for name, metrics in compare().items():
            with self.subTest(kernel=name):
                self.assertEqual((metrics['sha256_calls'], metrics['sha256_blocks']), (17, 34))
                self.assertEqual(metrics['work_units'], {'yukon_wots_step': 2222, 'ordinary_chain': 45}[name])

    def test_endpoint_and_budget(self):
        arguments = pack_stream(FIRST_REQUEST[:32] + FIRST_REQUEST[48:49])
        with self.assertRaisesRegex(ScriptFailure, 'budget'):
            _execute(register_chain(), arguments, None)
        altered = bytes([ENDPOINT[0] ^ 1]) + ENDPOINT[1:]
        with self.assertRaisesRegex(ScriptFailure, 'equality'):
            _execute(register_chain(altered), arguments, b'\x50' + bytes(3000))

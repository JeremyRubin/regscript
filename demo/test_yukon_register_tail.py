from unittest import TestCase

from fixtures import VECTOR_DIR
from register_fips205 import LITERAL, emit
from register_vm import Op
from script_vm import ScriptFailure
from yukon_register_kernel import measure
from yukon_register_tail import register_tail, repack
from yukon_shrincs import QUINT_MODULUS, _decode


class YukonRegisterTailTest(TestCase):
    def test_source_vector_roundtrip(self):
        signature = (VECTOR_DIR / "studies/yukon_2844.sig").read_bytes()
        original = int.from_bytes(signature[-140:], "little")
        decoded = _decode(signature)
        digits = bytes([node >> 123 for node in decoded.chains]
                       + [node >> 122 for node in decoded.merkle])
        header = original // QUINT_MODULUS
        self.assertEqual(sum(d * 35**i for i, d in enumerate(digits)) + header * QUINT_MODULUS,
                         original)
        packed = repack(signature[-140:])
        self.assertEqual(len(packed), 159)
        check = (emit(Op.VERIFY_EQUAL, 3, LITERAL, len(digits)) + digits
                 + emit(Op.VERIFY_EQUAL, 4, LITERAL, 27) + header.to_bytes(27, "big"))
        measure(register_tail() + check, packed)

    def test_canonical_range(self):
        first_invalid = QUINT_MODULUS << 210
        with self.assertRaisesRegex(ValueError, "noncanonical"):
            repack(first_invalid.to_bytes(140, "little"))
        with self.assertRaisesRegex(ValueError, "140-byte"):
            repack(bytes(139))
        last_valid = repack((first_invalid - 1).to_bytes(140, "little"))
        program = register_tail()
        measure(program, last_valid)
        for position in (0, 64, 128, 176):
            with self.subTest(position=position):
                # Change the maximum valid digit from 34 to 35.
                bad = int.from_bytes(last_valid, "big") | (1 << (210 + (176 - position) * 6))
                with self.assertRaises(ScriptFailure):
                    measure(program, bad.to_bytes(159, "big"))

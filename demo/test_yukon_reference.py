"""Differential vector from the promoted SHRINCSPL-US RV64 verifier."""

from collections import Counter
from hashlib import sha256
from pathlib import Path
from unittest import TestCase
from unittest.mock import patch

from replay_yukon_images import bitcoin_digest
import yukon_shrincs as source


class YukonSourceVector(TestCase):
    def test_pinned_image_transcript(self):
        public_key = bytes.fromhex("0b1862d3d9c1a6b6955d4e7683bb2f80")
        message = bitcoin_digest(public_key)
        signature = (Path(__file__).parent / "vectors/studies/yukon_2844.sig").read_bytes()
        self.assertEqual(sha256(signature).hexdigest(),
                         "fdef4e837b9140f2088164d3f2bbb8ed11ec0d250d3c4fc7d8e40f17e566a408")
        transcript = sha256()
        request_sizes = Counter()

        def record(request):
            request_sizes[len(request)] += 1
            transcript.update(len(request).to_bytes(4, "little"))
            transcript.update(request)
            return int.from_bytes(sha256(request).digest(), "little")

        with patch.object(source, "_hash", record):
            self.assertTrue(source.verify(public_key, message, signature))
        self.assertEqual(request_sizes, {64: 2308, 384: 4})
        self.assertEqual(transcript.hexdigest(),
                         "8a0b2d405c10795b6e81e2ffb9850ac41a53b9358c3d2164d637d8559397964b")
        self.assertFalse(source.verify(public_key, sha256(message).digest(), signature))
        self.assertFalse(source.verify(bytes(16), message, signature))
        self.assertFalse(source.verify(public_key, message, signature[:-1]))
        self.assertFalse(source.verify(public_key, message, signature + b"\x00"))
        self.assertFalse(source.verify(public_key, message, signature[:2704] + b"\xff" * 140))

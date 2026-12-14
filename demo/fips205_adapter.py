"""Reference adapter for exact FIPS 205 SLH-DSA-SHA2-128s verification.

OpenSSL performs the FIPS 205 pure sign/verify operation. The Bitcoin
profile signs a 32-byte TapSighash under one fixed context and transports
the standard 7,856-byte signature in the register leaf's witness stream.
"""

from __future__ import annotations

from pathlib import Path
from shutil import which
from tempfile import TemporaryDirectory
import subprocess


ALGORITHM = "SLH-DSA-SHA2-128s"
CONTEXT = b"Bitcoin/P2MR/SLH-DSA-SHA2-128s"
PUBLIC_KEY_BYTES = 32
SIG_BYTES = 7_856

# SubjectPublicKeyInfo for id-slh-dsa-sha2-128s, followed by PK.seed||PK.root.
_PUBLIC_KEY_DER_PREFIX = bytes.fromhex(
    "3030300b0609608648016503040314032100"
)


def has_slh_dsa() -> bool:
    """Whether the installed OpenSSL CLI advertises the required signature algorithm."""
    executable = which("openssl")
    if executable is None:
        return False
    result = subprocess.run(
        [executable, "list", "-signature-algorithms"], capture_output=True, text=True,
    )
    return result.returncode == 0 and ALGORITHM in result.stdout


def _context_option(context: bytes) -> list[str]:
    if len(context) > 255:
        raise ValueError("FIPS 205 context exceeds 255 bytes")
    if not context:
        return []
    return ["-pkeyopt", "hexcontext-string:" + context.hex()]


def public_key_from_private(private_key_pem: bytes) -> bytes:
    """Extract the raw 32-byte FIPS public key from an OpenSSL PEM key."""
    result = subprocess.run(
        ["openssl", "pkey", "-pubout", "-outform", "DER"],
        input=private_key_pem, capture_output=True, check=True,
    )
    der = result.stdout
    if not der.startswith(_PUBLIC_KEY_DER_PREFIX) or len(der) != 50:
        raise ValueError("key is not an SLH-DSA-SHA2-128s public key")
    return der[len(_PUBLIC_KEY_DER_PREFIX):]


def generate_keypair() -> tuple[bytes, bytes]:
    """Generate a test key; callers must never commit the private PEM."""
    result = subprocess.run(
        ["openssl", "genpkey", "-algorithm", ALGORITHM],
        capture_output=True, check=True,
    )
    private_key_pem = result.stdout
    return private_key_pem, public_key_from_private(private_key_pem)


def randomizer_key(private_key_pem: bytes, public_key: bytes) -> bytes:
    """Extract SK.prf from the OpenSSL PKCS#8 encoding of this SHA2-128s key."""
    der = subprocess.run(["openssl", "pkey", "-outform", "DER"], input=private_key_pem,
                         capture_output=True, check=True).stdout
    prefix = bytes.fromhex("3052020100300b06096086480165030403140440")
    if len(der) != len(prefix) + 64 or not der.startswith(prefix) or der[-32:] != public_key:
        raise ValueError("invalid OpenSSL SHA2-128s private key")
    return der[-48:-32]


def sign(
    private_key_pem: bytes, message: bytes, *, context: bytes = CONTEXT,
    additional_randomness: bytes | None = None,
) -> bytes:
    """Sign a message using FIPS 205's pure external interface."""
    options = _context_option(context)
    if additional_randomness is not None:
        if len(additional_randomness) != 16:
            raise ValueError("SHA2-128s additional randomness must be 16 bytes")
        options += ["-pkeyopt", "hextest-entropy:" + additional_randomness.hex()]
    with TemporaryDirectory() as directory:
        path = Path(directory)
        (path / "private.pem").write_bytes(private_key_pem)
        (path / "message").write_bytes(message)
        result = subprocess.run(
            ["openssl", "pkeyutl", "-sign", "-inkey", str(path / "private.pem"),
             "-in", str(path / "message"), "-out", str(path / "signature"),
             *options],
            capture_output=True,
        )
        if result.returncode != 0:
            raise ValueError("OpenSSL SLH-DSA signing failed: "
                             + result.stderr.decode(errors="replace"))
        signature = (path / "signature").read_bytes()
    if len(signature) != SIG_BYTES:
        raise ValueError("OpenSSL returned a nonstandard signature length")
    return signature


def verify(
    public_key: bytes, message: bytes, signature: bytes, *,
    context: bytes = CONTEXT,
) -> bool:
    """Verify a pure FIPS 205 signature; message length is unrestricted."""
    if len(public_key) != PUBLIC_KEY_BYTES or len(signature) != SIG_BYTES:
        return False
    options = _context_option(context)
    with TemporaryDirectory() as directory:
        path = Path(directory)
        (path / "public.der").write_bytes(_PUBLIC_KEY_DER_PREFIX + public_key)
        (path / "message").write_bytes(message)
        (path / "signature").write_bytes(signature)
        result = subprocess.run(
            ["openssl", "pkeyutl", "-verify", "-pubin", "-keyform", "DER",
             "-inkey", str(path / "public.der"), "-in", str(path / "message"),
             "-sigfile", str(path / "signature"), *options],
            capture_output=True,
        )
    return result.returncode == 0

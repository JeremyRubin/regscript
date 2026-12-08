import RegScript.Model

namespace RegScript

/-- `LOADCURVE 0; READ r0 32; READ r1 64; HASH160 r2 r0;
VERIFY_EQUAL r2 <digest>; SIGHASH DEFAULT r3;
BIP340SCHNORR r4 r0 r1 r3; VERIFY r4`. -/
def keyHashSignaturePrefix : Bytes :=
  [0xb0, 0x23, 0x00, 0x00, 0x00, 0x20, 0x01, 0x40,
   0xb2, 0x0f, 0x00, 0xc2, 0xff, 0x14]

def keyHashSignatureSuffix : Bytes :=
  [0xd3, 0x00, 0xb4, 0x24, 0x00, 0x01, 0x03, 0xb0, 0x13, 0x04]

def encodeKeyHashSignature (digest : Bytes) : Bytes :=
  keyHashSignaturePrefix ++ digest ++ keyHashSignatureSuffix

end RegScript

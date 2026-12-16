# Freestanding Level I verifier

The RV64 image supplies the end-to-end compatibility baseline. To inspect
the same signature’s challenge ladder lowered directly from C field calls
to RegScript, run `python3 demo/sqisign/native_ladder.py --export build/sqisign/ladder`
from the repository root. [Native RegScript and ISA measurements](../cost.md#native-regscript-and-the-instruction-set)

The executable contains the official SQIsign `nist-v3` verification code
and SHAKE implementation. It starts at address `0x1000` with 448 KiB of
zeroed RAM. Starting at `0x100`, it reads the 83-byte public key, 200-byte
signature, and 32-byte digest. It stops at `EBREAK` and leaves the result
in register `a0`.

Use LLVM Clang with its RISC-V backend and LLD. Build from the repository
root, setting `SQI` to a checkout of the official `nist-v3` tag.

```sh
python3 demo/sqisign/rv_image.py "$SQI" /tmp/sqisign.elf
python3 demo/sqisign/rv_image_check.py /tmp/sqisign.elf
```

The independent replay uses the optional Python package `unicorn==2.1.4`.
It compares the public fixture and bit flips in the digest and signature.

`rv_vector.py "$SQI"` prints the KAT-0 public key. Supply a 32-byte hex
digest to sign it with the published test key. The signer uses the
upstream KAT random generator seeded by the digest followed by sixteen
zero bytes. Its build requires CMake and a native C toolchain. The
guest image contains only the verification path.

[Upstream source at the pinned revision](https://github.com/SQISign/the-sqisign/tree/6d017708db403bf83977fa70770fc4f7f9e9ff21)

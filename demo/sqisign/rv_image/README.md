# Freestanding Level I verifier

The RV64 image supplies the end-to-end compatibility baseline. To inspect
the same signature’s challenge ladder lowered directly from C field calls
to RegScript, run `python3 demo/sqisign/native_ladder.py --export build/sqisign/ladder`
from the repository root. [Native RegScript and ISA measurements](../cost.md#native-regscript-and-the-instruction-set)

The ELF contains the official SQIsign `nist-v3` verification path and
SHAKE implementation. The guest enters at 0x1000 with 448 KiB of zeroed
RAM, loads its public key, detached signature and digest from 0x100
(83, 200 and 32 bytes), and halts at EBREAK with a Boolean in a0.
The fixed input lengths are part of this calling convention.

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

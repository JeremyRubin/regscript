"""Differential smoke test for a freshly built SQIsign guest (Unicorn 2.1.4)."""

import argparse
import json
from pathlib import Path
from struct import unpack_from

from unicorn import UC_ARCH_RISCV, UC_MODE_RISCV64, Uc
from unicorn.riscv_const import UC_RISCV_REG_A0, UC_RISCV_REG_PC


def verify(image, key, signature, digest):
    vm = Uc(UC_ARCH_RISCV, UC_MODE_RISCV64)
    vm.mem_map(0, 0x70000)
    (offset,) = unpack_from("<Q", image, 32)
    width, count = unpack_from("<HH", image, 54)
    for i in range(count):
        typ, _, start, address, _, size, _, _ = unpack_from("<II6Q", image, offset + width*i)
        if typ == 1 and size:
            vm.mem_write(address, image[start:start+size])
    vm.mem_write(0x100, key + signature + digest)
    vm.emu_start(0x1000, 0x100c, count=1_000_000_000)
    if vm.reg_read(UC_RISCV_REG_PC) != 0x100c or bytes(vm.mem_read(0x100c, 4)) != bytes.fromhex("73001000"):
        raise RuntimeError("guest failed to reach its EBREAK")
    return vm.reg_read(UC_RISCV_REG_A0)


def flip(data, byte):
    return data[:byte] + bytes([data[byte] ^ 1]) + data[byte+1:]


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("image", type=Path)
    elf = cli.parse_args().image.read_bytes()
    vector = json.loads(Path(__file__).with_name("rv_vector.json").read_text())
    key, sig, message = (bytes.fromhex(vector[k]) for k in ("public_key", "signature", "digest"))
    for signature, digest, expected in ((sig, message, 1), (sig, flip(message, 0), 0),
                                        (flip(sig, 82), message, 0)):
        if verify(elf, key, signature, digest) != expected:
            raise ValueError("guest disagrees with the fixture")
    print("RV64IM accepted the SQIsign signature and rejected changed digest and matrix.")

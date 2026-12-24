"""Absolute program bytes for each independently authenticated signed example."""

from compression import zstd
import csv
from itertools import chain
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "web" / "wasm"))

from introspection_samples import samples as introspection
from lightning_samples import samples as lightning
from policy_samples import samples as policy
from signature_samples import samples as signatures
from wct_samples import samples as wct
from compact_zstd import stock
from p2mr_transport import decode_program, encode_program
from register_vm import TICKS_PER_CU, transaction_reservation
from script_vm import witness_size


def sizes(name, sample):
    program = bytes.fromhex(sample["programHex"])
    frame = stock(program)
    if zstd.decompress(frame) != program:
        raise ValueError(f"{name} failed Zstd round trip")
    compact = encode_program(program)
    selected = program
    if compact is not None:
        context = sample["context"]
        witness = [bytes.fromhex(sample["streamHex"]), compact, bytes.fromhex(context["controlHex"])]
        if context["annexHex"]:
            witness.append(bytes.fromhex(context["annexHex"]))
        physical = witness_size(witness)
        if decode_program(compact, physical) != program:
            raise ValueError(f"{name} failed compact round trip")
        ticks = TICKS_PER_CU * transaction_reservation([(physical, program)])
        if len(compact) < len(program) and ticks >= sample["expected"]["spent"]:
            selected = compact
    return len(program), len(frame), len(compact) if compact is not None else "", len(selected)


def main():
    out = csv.writer(sys.stdout, lineterminator="\n")
    out.writerow(["example", "raw_bytes", "zstd20_bytes", "compact_bytes", "selected_bytes"])
    for name, sample in chain(lightning(), policy(), introspection(), signatures(), wct()):
        out.writerow([name, *sizes(name, sample)])


if __name__ == "__main__":
    main()

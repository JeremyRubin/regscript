"""Feed the native test the reference decode of every ALU operand pair."""

from pathlib import Path
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "demo"))

from register_alu import decode_alu


def cases():
    for payload in range(65536):
        try:
            decoded = decode_alu(payload >> 8, payload & 255)
        except ValueError:
            yield bytes((254, 0, 0))  # Invalid on execution.
        else:
            yield bytes(decoded or (255, 0, 0))  # Structural SUCCESS.


if __name__ == "__main__":
    subprocess.run([sys.argv[1]], input=b"".join(cases()), check=True)

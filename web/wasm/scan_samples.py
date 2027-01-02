"""Export the structural scan vectors and their expected behavior from the BIP."""

import re

from sample_common import DEMO, DEQUE_LEAF_VERSION


LABELS = (
    "Success in an unselected branch",
    "Success byte inside a literal",
    "Truncated literal",
    "Success before malformed bytes",
    "Reserved header inside a literal",
    "Hash of an empty vector",
    "Missing selector count",
    "Unassigned selector",
    "Nonminimal selector count",
    "Empty literal comparison",
    "Nonminimal skipped literal",
    "Zero-bit slice",
    "Zero-byte slice",
    "Redundant slice width",
    "Nonminimal slice",
    "Slice a byte constant",
    "Extract a digit",
    "Multiply two words",
    "Maximum multiply-add",
    "Aliased destinations",
    "Invalid high destination",
    "Truncated multiply-add",
    "Truncated multiplication",
    "Missing age byte",
    "Skipped age bytes",
    "Reserved transaction field",
    "Missing transaction index",
    "Missing extended unary source",
    "Nonminimal unary register",
    "Unassigned operation before VERIFY",
    "Short broadcast distance",
    "Nonminimal broadcast distance",
    "Truncated bit count",
    "Missing packed path widths",
    "Missing chain selector",
    "Empty Schnorr registers",
    "Truncated register Schnorr check",
    "Reserved header",
    "Size of a zero vector",
    "Join zero vectors",
    "Zero-vector arithmetic",
    "Inline memory reads",
    "Absolute distance",
    "Reduction output overflow",
    "Unequal reduction lengths",
    "Empty maximum distance",
    "Byte and bit differences",
    "Squared distance and dot product",
    "Reserved reduction mode",
    "Missing reduction mode",
    "Unassigned operation",
    "Two-byte marker without a source",
    "Nonzero branch condition",
    "Short branch condition",
    "Verify a nonzero byte",
    "Equality result",
    "Unsigned comparison",
    "Unassigned family b operation",
    "Invalid memory register",
    "Unassigned curve ID",
    "Nonminimal curve ID",
    "XOR and equality",
    "Two-byte marker",
    "Call without a routine",
    "Reserved timelock mode",
)


def samples():
    draft = (DEMO.parent / "register-script.md").read_text()
    table = draft.split("### Structural scan vectors", 1)[1].split("### Directory and position examples", 1)[0]
    rows = re.findall(r"^\| `([0-9a-f ]+)` \| (.*?) \|$", table, re.M)
    for (program, description), label in zip(rows, LABELS, strict=True):
        state = ("rejected" if description.startswith("Fail") else
                 "reserved" if description.startswith(("Succeed at", "Succeed. The false arm")) else "accepted")
        key = "scan-" + program.replace(" ", "")
        yield key, dict(programHex="00" + program.replace(" ", ""), leafVersion=DEQUE_LEAF_VERSION,
                        streamHex="", expectedState=state,
                        label=label, description=description.replace("`", ""))

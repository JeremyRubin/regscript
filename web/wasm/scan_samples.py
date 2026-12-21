"""Export the structural scan vectors and their expected behavior from the BIP."""

import re

from sample_common import DEMO, DEQUE_LEAF_VERSION


LABELS = (
    "Success in an unselected branch",
    "Success byte inside a literal",
    "Truncated literal",
    "Success before malformed bytes",
    "Reserved operation byte 0x0f",
    "Reserved header inside a literal",
    "Unassigned policy byte before a failing VERIFY",
    "Reserved operation byte 0x10",
    "Reserved operation byte 0x21",
    "Missing multiplication operands",
    "Reserved LOADCURVE destination",
    "Unassigned curve ID",
    "Nonminimal curve ID",
    "Missing XOR operand",
    "XOR and equality",
    "Missing operation byte",
    "Reserved REPEAT header",
    "Reserved VERIFY destination",
    "Reserved timelock mode",
)


def samples():
    draft = (DEMO.parent / "register-script.md").read_text()
    table = draft.split("These scan vectors assume", 1)[1].split("From the repository root", 1)[0]
    rows = re.findall(r"^\| `([0-9a-f ]+)` \| (.*?) \|$", table, re.M)
    for (program, description), label in zip(rows, LABELS, strict=True):
        state = ("rejected" if description.startswith("Fail") else
                 "accepted" if description.startswith("Succeed after execution") else "reserved")
        key = "scan-" + program.replace(" ", "")
        yield key, dict(programHex="0000" + program.replace(" ", ""), leafVersion=DEQUE_LEAF_VERSION,
                        streamHex="", expectedState=state,
                        label=label, description=description.replace("`", ""))

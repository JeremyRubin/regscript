"""Measure the translated challenge ladder inside the shipped signed RegScript execution."""

from hashlib import sha256
import json
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

from rv_runner import HERE, INCLUDES, INTERPRETER, SOURCES, replace_once

sys.path.insert(0, str(HERE.parent))
from p2mr_transport import wire

DECODED_SHA256 = "87751ffc0c71fdc617fe016c7fb047dc07d9cd4facea7710821c92431744df2d"

# Addresses in the freestanding ELF matching the decoded leaf. RegScript r14
# holds the guest PC at the beginning and end of each f0 dispatcher call.
SNAPSHOT = """
static uint64_t guest_pc(Machine *m)
{
    RsSpan word;
    if (!rs_source(m, 14, &word) || word.len != 8) abort();
    uint64_t pc = 0;
    for (size_t i = 0; i < word.len; ++i) pc = (pc << 8) | word.data[i];
    return pc;
}

static bool in_ladder;
static unsigned iterations, entries;
static uint64_t entry_ticks, entry_dispatches, first_ticks, first_dispatches;
static uint64_t prefix_ticks, prefix_dispatches;

static void before_dispatch(Machine *m)
{
    uint64_t pc = guest_pc(m);
    if (pc == 0x5d24) {
        if (++entries != 1) abort();
        in_ladder = true;
        // CALL f0 for this entry block has just been charged.
        entry_ticks = m->result.spent - 1;
        entry_dispatches = m->result.dispatches - 1;
    }
    if (in_ladder && pc == 0x5de0) {
        if (++iterations == 1) {
            first_ticks = m->result.spent;
            first_dispatches = m->result.dispatches;
        } else if (iterations == 129) {
            prefix_ticks = m->result.spent - first_ticks;
            prefix_dispatches = m->result.dispatches - first_dispatches;
        }
    }
}

static void after_dispatch(Machine *m)
{
    // The return JALR installs the caller's continuation in r14. Stop
    // before executing the caller's loop guard, dispatcher or next block.
    if (in_ladder && guest_pc(m) == 0xac84) {
        in_ladder = false;
        printf("{\\"ladder_ticks\\":%" PRIu64 ",\\"ladder_dispatches\\":%" PRIu64
               ",\\"first_128_loop_ticks\\":%" PRIu64 ",\\"first_128_loop_dispatches\\":%" PRIu64
               ",\\"iterations\\":%u}\\n",
               m->result.spent - entry_ticks, m->result.dispatches - entry_dispatches,
               prefix_ticks, prefix_dispatches, iterations);
    }
}
"""


def profile(directory):
    # Use an isolated copy of the existing benchmark builder and interpreter.
    # The profile probes observe counter values without debiting the VM.
    driver = directory / "demo/sqisign"
    interpreter = directory / "interpreter"
    driver.mkdir(parents=True)
    interpreter.mkdir()
    for name in ("rv_runner.py", "rv_runner.c"):
        shutil.copyfile(HERE / name, driver / name)
    for name in (*INCLUDES, *SOURCES):
        shutil.copyfile(INTERPRETER / name, interpreter / name)
    deque = interpreter / "deque_program.inc"
    text = replace_once(deque.read_text(), "    WalkState s;\n    start_walk(&s, def->body);\n    s.definition = true;\n    s.depth",
                        "    before_dispatch(m);\n    WalkState s;\n    start_walk(&s, def->body);\n    s.definition = true;\n    s.depth")
    text = replace_once(text, "    return true;\n}\n\n/* Each operand", "    after_dispatch(m);\n    return true;\n}\n\n/* Each operand")
    deque.write_text(SNAPSHOT + text)

    fixture = json.loads((HERE / "rv_fixture/spend.json").read_text())
    code = wire.decode(bytes.fromhex(fixture["program_item_hex"])[1:])
    if sha256(code).hexdigest() != DECODED_SHA256:
        raise ValueError("guest PC mapping belongs to a different program")
    program, stream = directory / "program.bin", directory / "signature.bin"
    program.write_bytes(code)
    stream.write_bytes(bytes.fromhex(fixture["signature_hex"]))
    output = subprocess.check_output([sys.executable, driver / "rv_runner.py", program, stream,
                                      fixture["sighash_hex"], "--ticks", "10000000000"], text=True)
    ladder, full = map(json.loads, output.splitlines())
    if (ladder["iterations"] != 384 or not full["accepted"] or full["ticks"] != 4_072_609_971
            or full["dispatches"] != 2_200_453_208):
        raise ValueError("profile diverges from the published execution")
    return {"ladder": ladder, "full": full}


if __name__ == "__main__":
    with TemporaryDirectory() as temporary:
        print(json.dumps(profile(Path(temporary)), indent=2))

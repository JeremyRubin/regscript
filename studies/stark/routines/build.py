"""Stage the experimental routine leaf over the ordinary RegScript evaluator."""
from shutil import copy2
import subprocess

from wide_replay import change, stage_interpreter


def build_routines(study, workspace):
    interpreter = stage_interpreter(study, workspace, repeat_mode="wide", compressed=False)
    copy2(study / "transport/codec.h", interpreter)
    for name in ("reader.h", "invoke.inc"):
        copy2(study / "routines" / name, interpreter)
    for patch in ("transport/auth.patch", "routines/eval.patch"):
        subprocess.run(["patch", "-s", "-p1", "-i", str(study / patch)], cwd=workspace, check=True)
    change(workspace / "demo/register_vm.py", "STACK_LEAF_VERSION = 0xEA", "STACK_LEAF_VERSION = 0xF6")
    subprocess.run(["make", "-C", str(interpreter), "build/libregister.so"], check=True)
    return interpreter / "build/libregister.so"

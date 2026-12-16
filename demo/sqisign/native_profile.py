"""Profile the pinned Level I reference verifier on the signed RegScript fixture."""

import argparse
import json
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

from rv_image import REVISION, check_revision
from rv_vector import kat_key

HERE = Path(__file__).resolve().parent
# Take a snapshot between phases. Each field operation has returned at these points.
PHASES = {
    "curve_checks": "if (!check_canonical_basis_change_matrix(sig))",
    "challenge_curve": "if (!compute_challenge_verify(&E_chall, sig, &pk->curve, pk->hint_pk))",
    "response_bases": "if (!challenge_and_aux_basis_verify(&B_chall_can, &B_aux_can, &E_chall, &E_aux, sig))",
    "theta_chain": "if (!compute_commitment_curve_verify(&E_com, &B_chall_can, &B_aux_can, &E_chall, &E_aux))",
    "challenge_hash": "hash_to_challenge(&chk_chall, pk, &E_com, m, l);",
}
MEASURE = ("modmul", "modsqr", "modadd", "modsub", "fp2_mul", "fp2_sqr",
           "fp2_add", "fp2_sub", "fp2_inv", "fp2_sqrt")


def instrument(path, capture_ladder):
    text = path.read_text()
    for phase, marker in PHASES.items():
        if text.count(marker) != 1:
            raise ValueError(f"missing profile boundary for {phase}")
        text = text.replace(marker, f'start_phase("{phase}.profraw");\n    ' + marker)
    if capture_ladder:
        # Export on a second verification run so fp2_encode cannot inflate the profile.
        marker = "    // Compute the codomain"
        pairs = {"p": "bas_EA.P", "q": "bas_EA.Q", "pmq": "bas_EA.PmQ",
                 "a24": "phi_chall.curve.A24", "r": "phi_chall.kernel"}
        lines = ['    if (getenv("SQISIGN_CAPTURE_LADDER")) {', '        uint8_t buf[FP2_ENCODED_BYTES];']
        for key, point in pairs.items():
            for coord in ("x", "z"):
                lines += [f'        fp2_encode(buf, &{point}.{coord});',
                          f'        printf("{key}{coord} ");',
                          '        for (size_t i = 0; i < sizeof(buf); ++i) printf("%02x", buf[i]);',
                          '        puts("");']
        lines.append("    }")
        if text.count(marker) != 1:
            raise ValueError("missing challenge ladder return")
        text = text.replace(marker, "\n".join(lines) + "\n" + marker)
    path.write_text("""#include <stdio.h>
#include <stdlib.h>
extern int __llvm_profile_write_file(void);
extern void __llvm_profile_set_filename(const char *);
extern void __llvm_profile_reset_counters(void);
static void start_phase(const char *file) {
    if (__llvm_profile_write_file()) abort();
    __llvm_profile_reset_counters();
    __llvm_profile_set_filename(file);
}
""" + text)


def instrument_theta_calls(path):
    # Split the caller's profile by the same boolean it passes to the point map.
    marker = "static int\ntheta_chain_compute_impl("
    text = path.read_text()
    if text.count(marker) != 1:
        raise ValueError("missing generic theta-chain loop")
    hooks = """
static void count_ordinary_point_image(void) {}
static void count_dual_point_image(void) {}
#define theta_isogeny_eval(out, phi, P, dual) \\
    ((dual ? count_dual_point_image : count_ordinary_point_image)(), theta_isogeny_eval(out, phi, P, dual))

"""
    path.write_text(text.replace(marker, hooks + marker))


def counts(profile):
    tool = os.getenv("LLVM_PROFDATA", "llvm-profdata")
    report = subprocess.check_output([tool, "show", "--all-functions", "--counts", profile], text=True)
    entries = dict(re.findall(r"^  (\S+):\n    Hash: [^\n]+\n    Counters: \d+\n    Function count: (\d+)",
                              report, re.MULTILINE))
    ops = {op: int(entries[("fp_p324_3.c:" if op.startswith("mod") else "sqisign_p324_3_ref_") + op])
            for op in MEASURE}
    for mode in ("ordinary", "dual"):
        ops[mode + "_point_images"] = int(entries[f"theta_isogenies.c:count_{mode}_point_image"])
    observed = int(entries["theta_isogenies.c:theta_isogeny_eval"])
    if observed != ops["ordinary_point_images"] + ops["dual_point_images"]:
        raise ValueError("theta call sites and evaluated point images disagree")
    return ops


def run(checkout, fixture, directory, ladder=None):
    check_revision(checkout)
    archive = directory / "source.tar"
    subprocess.run(["git", "-C", checkout, "archive", "--output", archive, REVISION], check=True)
    source = directory / "source"
    source.mkdir()
    subprocess.run(["tar", "-xf", archive, "-C", source], check=True)
    instrument(source / "src/verification/ref/lvlx/verify.c", ladder is not None)
    instrument_theta_calls(source / "src/hd/ref/lvlx/theta_isogenies.c")
    build = directory / "build"
    subprocess.run(["cmake", "-S", source, "-B", build, "-DSQISIGN_BUILD_TYPE=ref", "-DENABLE_SIGN=OFF",
                    "-DCMAKE_BUILD_TYPE=Release", "-DCMAKE_C_COMPILER=" + os.getenv("CLANG", "clang"),
                    "-DCMAKE_C_FLAGS=-fprofile-instr-generate"], check=True, stdout=subprocess.DEVNULL)
    subprocess.run(["cmake", "--build", build, "--target", "sqisign_test_kat_p324_3", "--parallel"],
                   check=True, stdout=subprocess.DEVNULL)

    # The upstream verify-only KAT executable reads ../../KAT from its cwd.
    # Feed the benchmark signature and digest in that harness's public format.
    key, _ = kat_key(checkout)
    sig = bytes.fromhex(fixture["signature_hex"])
    msg = bytes.fromhex(fixture["sighash_hex"])
    if len(sig) != 200 or len(msg) != 32:
        raise ValueError("invalid SQIsign benchmark fixture")
    kats = directory / "KAT"
    kats.mkdir()
    (kats / "PQCsignKAT_270_SQIsign_p324_3.rsp").write_text(
        f"count = 0\nmlen = {len(msg)}\nmsg = {msg.hex()}\npk = {key.hex()}\n"
        f"smlen = {len(sig) + len(msg)}\nsm = {(sig + msg).hex()}\n")
    cwd = build / "test"
    verifier = [cwd / "sqisign_test_kat_p324_3", "0"]
    env = {**os.environ, "LLVM_PROFILE_FILE": "decode.profraw"}
    env.pop("SQISIGN_CAPTURE_LADDER", None)
    subprocess.run(verifier, cwd=cwd, check=True, env=env, stdout=subprocess.DEVNULL)
    phases = {phase: counts(cwd / (phase + ".profraw")) for phase in ("decode", *PHASES)}
    total = {op: sum(row[op] for row in phases.values()) for op in phases["decode"]}
    if ladder:
        report = subprocess.check_output(verifier, cwd=cwd, env={**env, "SQISIGN_CAPTURE_LADDER": "1"}, text=True)
        coordinates = dict(re.findall(r"^(\w+) ([0-9a-f]{164})$", report, re.MULTILINE))
        if len(coordinates) != 10:
            raise ValueError("challenge ladder capture failed")
        coordinates["scalar_le"] = sig[182:198].hex()
        ladder.write_text(json.dumps(coordinates, indent=2) + "\n")
    return {"sighash_hex": msg.hex(), "phases": phases, "total": total}


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("checkout", type=Path, help="pinned NIST v3 source checkout")
    cli.add_argument("--fixture", type=Path, default=HERE / "rv_fixture/spend.json")
    cli.add_argument("--ladder", type=Path, help="also export the signed challenge ladder coordinates as JSON")
    args = cli.parse_args()
    with TemporaryDirectory() as tmp:
        print(json.dumps(run(args.checkout.resolve(), json.loads(args.fixture.read_text()), Path(tmp), args.ladder), indent=2))

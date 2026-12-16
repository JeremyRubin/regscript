"""Replay the signed fixture with the comb's affine challenge kernel in NIST C."""

import argparse
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from comb_basis import affine_x
from rv_image import REVISION, check_revision
from rv_vector import kat_key

HERE = Path(__file__).resolve().parent


def stage_verifier(checkout, work):
    # Use an exact git archive so local edits to the upstream checkout
    # cannot alter the verifier used by this differential.
    archive = work / "source.tar"
    source = work / "source"
    source.mkdir()
    subprocess.run(["git", "-C", checkout, "archive", "--output", archive, REVISION], check=True)
    subprocess.run(["tar", "-xf", archive, "-C", source], check=True)
    verify = source / "src/verification/ref/lvlx/verify.c"
    original = verify.read_text()
    marker = "    // Compute the codomain"
    if original.count(marker) != 1:
        raise ValueError("missing challenge-kernel handoff in pinned verifier")
    # The original ladder and its failure checks still run. Substitute
    # only its projective output immediately before iso_isogeny_2chain.
    handoff = """
    if (getenv("SQISIGN_CHECK_KERNEL")) {
        unsigned char x[FP2_ENCODED_BYTES];
        FILE *f = fopen("kernel.bin", "rb");
        if (!f || fread(x, 1, sizeof(x), f) != sizeof(x) || fgetc(f) != EOF)
            abort();
        fclose(f);
        if (!fp2_decode(&phi_chall.kernel.x, x))
            abort();
        fp2_set_one(&phi_chall.kernel.z);
        puts("Injected affine kernel");
    }
"""
    verify.write_text("#include <stdio.h>\n#include <stdlib.h>\n" + original.replace(marker, handoff + marker))
    build = work / "build"
    subprocess.run(["cmake", "-S", source, "-B", build, "-DENABLE_SIGN=OFF",
                    "-DSQISIGN_BUILD_TYPE=ref", "-DCMAKE_BUILD_TYPE=Release"], check=True,
                   stdout=subprocess.DEVNULL)
    target = "sqisign_test_kat_p324_3"
    subprocess.run(["cmake", "--build", build, "--target", target, "--parallel"],
                   check=True, stdout=subprocess.DEVNULL)
    return build / "test" / target


def check(checkout):
    check_revision(checkout)
    fixture = json.loads((HERE / "rv_fixture/spend.json").read_text())
    vector = json.loads((HERE / "ladder_vector.json").read_text())
    signature = bytes.fromhex(fixture["signature_hex"])
    msg = bytes.fromhex(fixture["sighash_hex"])
    pk, _ = kat_key(checkout)
    if len(signature) != 200 or len(msg) != 32 or signature[182:198].hex() != vector["scalar_le"]:
        raise ValueError("ladder vector disagrees with signed Level I challenge")

    with TemporaryDirectory() as tmp:
        work = Path(tmp)
        verifier = stage_verifier(checkout, work)
        kats = work / "KAT"
        kats.mkdir()
        kat = kats / "PQCsignKAT_270_SQIsign_p324_3.rsp"
        signed_x = affine_x(vector, "r")
        other_x = affine_x(vector, "p")  # Kernel for the zero challenge.
        if signed_x == other_x:
            raise ValueError("changed kernel must be a distinct point")

        for label, kernel, digest, expected in (
            ("Original ladder", None, msg, True),
            ("Signed affine kernel", signed_x, msg, True),
            ("Different full-order kernel", other_x, msg, False),
            ("Changed message", signed_x, bytes([msg[0] ^ 1]) + msg[1:], False),
        ):
            sm = signature + digest
            kat.write_text(f"count = 0\nmlen = {len(digest)}\nmsg = {digest.hex()}\npk = {pk.hex()}\n"
                           f"smlen = {len(sm)}\nsm = {sm.hex()}\n")
            env = os.environ.copy()
            env.pop("SQISIGN_CHECK_KERNEL", None)
            if kernel is not None:
                (verifier.parent / "kernel.bin").write_bytes(
                    b"".join(n.to_bytes(41, "little") for n in kernel))
                env["SQISIGN_CHECK_KERNEL"] = "1"
            result = subprocess.run([verifier, "0"], cwd=verifier.parent, env=env,
                                    stdout=subprocess.PIPE, text=True)
            if result.stdout.count("Injected affine kernel") != int(kernel is not None):
                raise ValueError(f"{label}: unexpected number of kernel substitutions")
            if expected:
                result.check_returncode()
            elif result.returncode != 252 or "crypto_sign_open returned <-1>" not in result.stdout:
                raise ValueError(f"{label}: expected verifier rejection, got {result.returncode}: {result.stdout}")
            print(f"{label}: {'accepted' if expected else 'rejected'}")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("checkout", type=Path)
    check(cli.parse_args().checkout.resolve())

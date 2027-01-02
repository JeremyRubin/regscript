"""Compare local wire layouts on signed examples or decoded program files."""

import argparse
from collections import Counter
from functools import cache
from hashlib import sha256
from itertools import chain
import json
from pathlib import Path
import subprocess
import sys

from alu import direct, grouped
from packing import OPS, REGS, SCALARS, canonical, full_layout, solve

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "demo"))
from p2mr_transport import WHOLE_LIMIT, encode_program
from register_alu import decode_alu
from register_policy import PolicyOp
from register_vm import scan_program


def signed():
    sys.path.insert(0, str(HERE.parent))
    from program_sizes import wct, policy, signatures, lightning, introspection
    from make_fixture import feature_tour

    samples = chain(wct(), policy(), signatures(), lightning(), introspection(),
                    [("feature-tour", feature_tour())])
    return [bytes.fromhex(sample["programHex"]) for _, sample in samples]


def editor(requests):
    result = subprocess.run(["node", HERE / "sites.mjs"], check=True, text=True,
                            input=json.dumps(requests), stdout=subprocess.PIPE)
    return json.loads(result.stdout)


def sites(programs):
    for code in programs:
        if scan_program(code)[2]:
            raise ValueError("structural SUCCESS has no executable instruction stream")
    mapped = editor([[p.hex()] for p in programs])
    for code, spans in zip(programs, mapped, strict=True):
        yield [(op, start, code[start:end]) for op, start, end in spans]


def operands(op, raw):
    """Check the editor's mnemonic against the packed VM's operand decoder."""
    _, x, y = raw
    decoded = decode_alu(x, y)
    if decoded is None or decoded[0] != PolicyOp[op]:
        raise ValueError("unexpected binary ALU operands")
    return decoded[1:]


def wide(op, dst, a, b):
    """Model the earlier four-byte ALU width with the current selectors."""
    return bytes((0xb0 | dst, PolicyOp[op], a, b))


def ordered(code, instructions, only_add):
    result = bytearray(code)
    for op, start, b in instructions:
        if only_add and op != "ADD":
            continue
        if op in OPS and op not in ("SUB", "LT"):
            result[start:start + 3] = grouped(op, b[0] & 15, *sorted(operands(op, b)))
        elif op == "MUL":
            result[start + 2:start + 4] = sorted(b[2:4])
        elif op == "MULADD":
            result[start + 3:start + 5] = sorted(b[3:5])
            result[start + 5:start + 7] = sorted(b[5:7])
        elif op == "REDUCE" and not (b[1] & 128) and b[3] & 128:
            result[start + 1:start + 3] = sorted(b[1:3])
        elif op == "VERIFY_EQUAL" and b[1] in REGS and (b[0] & 15) > b[1]:
            result[start:start + 2] = (0xc0 + b[1], b[0] & 15)
    if len(result) != len(code) or scan_program(result)[2]:
        raise ValueError("ordering changed the layout")
    return bytes(result)


@cache
def smaller_item(code):
    return min(len(code), len(encode_program(code) or code))


def count_sites(instructions):
    demand, hits = Counter(), Counter()
    for op, _, b in instructions:
        if op in OPS:
            demand[op, *operands(op, b)] += 1
        if op in ("MOVE", "MUL", "JOIN_BITS", "MULADD", "PACK", "UNPACK"):
            hits[op] += 1
        elif op == "JOIN" and b[1] == 1 and b[2] in SCALARS:
            hits["JOIN one scalar"] += 1
        elif op == "SIGHASH":
            hits["DEFAULT" if b[1] == 0 else "other SIGHASH"] += 1
        elif op == "BYTEREV" and len(b) == 2 and (b[1] & 15) == (b[0] & 15):
            hits["in-place BYTEREV"] += 1
        elif op == "REDUCE" and b[1] & 128:
            hits["L1 literal under 32"] += 1
        elif op == "DIGITS" and 0x62 <= b[1] < 0x80:
            hits["DIGITS register offset 0"] += 1
        elif op == "BWRITE" and b[2] < 8:
            hits["m0..7 BWRITE"] += 1
        elif op == "BREAD":
            if 0x48 <= b[1] <= 0x4f:
                hits["m8..15 short BREAD"] += 1
            if 0x40 <= b[1] < 0x48 and (b[2] <= 5 or b[2] == 0x40):
                hits["inline BREAD"] += 1
    return demand, hits


def projected(programs, maps, *, arithmetic=False, pair=False, truth=False, encode=None):
    """Rebuild container lengths for hypothetical instructions."""
    offsets = {}
    base = 0
    for form in full_layout(pair=pair, words=pair, share=pair, truth=truth):
        for op in form.ops:
            offsets[op] = (base, form)
        base += form.size

    requests = []
    for program, spans in zip(programs, maps, strict=True):
        edits = {}
        for op, start, b in spans:
            if op not in OPS:
                continue
            dst = b[0] & 15
            lhs, rhs = operands(op, b)
            if encode is not None:
                encoded = encode(op, dst, lhs, rhs)
            elif arithmetic:
                if op in ("ADD", "SUB", "NUMEQUAL", "LT"):
                    mode = PolicyOp[op] - PolicyOp.ADD
                    encoded = bytes([0x80 + dst, lhs | ((mode & 1) << 7), rhs | ((mode >> 1) << 7)])
                else:
                    encoded = wide(op, dst, lhs, rhs)
            else:
                offset, form = offsets[op]
                x, y = (canonical(op, tag, words=pair, truth=truth) for tag in (lhs, rhs))
                family, index = divmod(offset + form.encode(op, x, y), 65536)
                if pair and family:
                    raise ValueError("paired layout overflow")
                encoded = bytes([(0x80, 0xf0)[family] + dst]) + index.to_bytes(2, "big")
            edits[start] = encoded.hex()
        requests.append([program.hex(), edits])
    return [bytes.fromhex(h) for h in editor(requests)]


def report(programs, budgets):
    maps = list(sites(programs))
    print(f"Programs {len(programs)}, unique {len(set(programs))}, bytes {sum(map(len, programs))}")
    if max(map(len, programs)) <= WHOLE_LIMIT:
        sizes = list(map(smaller_item, programs))
        print(f"Raw/compact minimum without funding checks {sum(sizes)}")

        def compare(label, changed):
            delta = [smaller_item(new) - old for new, old in zip(changed, sizes, strict=True)]
            raw = sum(map(len, changed)) - sum(map(len, programs))
            print(label, f"changed {sum(x != y for x, y in zip(changed, programs))}/{len(programs)},"
                  f" raw {raw:+d}, raw/compact {sum(delta):+d},"
                  f" smaller {sum(d < 0 for d in delta)}, larger {sum(d > 0 for d in delta)}")

        for only_add in (True, False):
            changed = [ordered(code, spans, only_add) for code, spans in zip(programs, maps)]
            compare("Sort ADD" if only_add else "Sort all supported pairs", changed)
        compare("Ten four-byte ops", projected(programs, maps, encode=wide))
        compare("Four word ops", projected(programs, maps, arithmetic=True))
        compare("Ten ordered", projected(programs, maps))
        compare("Ten paired", projected(programs, maps, pair=True))
        compare("Ten paired, truth literals", projected(programs, maps, pair=True, truth=True))
        if projected(programs, maps, encode=grouped) != programs:
            raise ValueError("grouped encoding differs from the active ISA")
        compare("Ten direct", projected(programs, maps, encode=direct))
    else:
        print("Skipping compact comparisons above the resident program limit")
    demand, hits = count_sites(chain.from_iterable(maps))
    totals = Counter()
    for (op, _, _), count in demand.items():
        totals[op] += count
    print(f"Binary ALU sites {demand.total()} {dict(totals)}")
    print(f"Other sites {dict(hits)}")
    for budget in budgets:
        gain, forms = solve(demand, 256 * budget)
        labels = ["/".join(f.ops) + f"[{len(f.tags)}]" for f in forms]
        print(f"Secondary slots {budget:3}, three-byte sites {gain:4}"
              f" ({sum(f.size for f in forms)} codes)", *labels)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("files", nargs="*", type=Path,
                        help="raw programs in one corpus (default: signed examples)")
    parser.add_argument("--unique", action="store_true", help="count identical programs once")
    parser.add_argument("--slots", type=int, nargs="+", default=[1, 2, 4, 8, 16, 32],
                        help="secondary opcode budgets")
    args = parser.parse_args()
    if not all(0 <= n <= 120 for n in args.slots):
        parser.error("each budget must be between 0 and 120")
    for label, options in [
        ("Ordered", {}),
        ("Ordered, word zero", dict(words=True)),
        ("Paired, word zero", dict(pair=True, words=True)),
        ("Also share identical diagonals", dict(pair=True, words=True, share=True)),
        ("Also merge truth literals", dict(pair=True, words=True, share=True, truth=True)),
    ]:
        print(f"{label:32} {sum(f.size for f in full_layout(**options)):6} codes")
    if args.files:
        programs = [file.read_bytes() for file in args.files]
        for file, program in zip(args.files, programs):
            print(file, sha256(program).hexdigest())
    else:
        programs = signed()
    report(list(dict.fromkeys(programs)) if args.unique else programs, args.slots)


if __name__ == "__main__":
    main()

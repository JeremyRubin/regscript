"""Measure the built-in listings and their example witness layouts."""
import base64
import json
import os
import re
import subprocess
from tempfile import TemporaryDirectory
from pathlib import Path

from inline_repeat import compact_size, read_compact_size
from source import ProofArray, sim_literal, type_name
from operations import OPTIONAL


def framed(length):
    return len(compact_size(length)) + length


def spend(script, arguments, control, annex=0, *, simplicity=False):
    items = [*arguments, script]
    if simplicity:
        items.append(32)  # Revealed commitment Merkle root.
    items.append(control)
    if annex:
        items.append(annex)
    return dict(script=script, arguments=sum(arguments),
                witness=len(compact_size(len(items))) + sum(map(framed, items)))


def gsr_size(source):
    # Ordinary opcodes occupy one byte. Repeats expand within their current
    # body; a macro call retains its CompactSize index on the wire.
    tokens = iter(re.sub(r"#[^\n]*", "", source).split())
    macros = {}

    def sequence(stop=None):
        size = 0
        for token in tokens:
            if token == stop:
                return size
            if token == "OP_MACRO":
                name = next(tokens)
                if next(tokens, None) != "{":
                    raise ValueError("Expected GSR macro body")
                body = sequence("}")
                macros[name] = len(macros)
                size += 1 + framed(body)
            elif token == "OP_CALLMACRO":
                size += 1 + len(compact_size(macros[next(tokens)]))
            elif token.isdecimal():
                if (next(tokens, None), next(tokens, None)) != ("*", "["):
                    raise ValueError("Expected a repeated GSR instruction group")
                size += int(token) * sequence("]")
            elif token.startswith("0x"):
                data = bytes.fromhex(token[2:])
                n = len(data)
                if not n or (n == 1 and 1 <= data[0] <= 16):
                    size += 1
                else:
                    size += n + (1 if n <= 75 else 2 if n <= 255 else 3 if n <= 65535 else 5)
            elif token.startswith("OP_"):
                size += 1
            else:
                raise ValueError(f"Unknown GSR token {token}")
        if stop:
            raise ValueError(f"Missing {stop} in GSR listing")
        return size

    return sequence()


def typed(width, data):
    if isinstance(width, ProofArray):
        n = width.node_bytes
        words = iter(sim_literal(data[i:i+n]) for i in range(0, len(data), n))

        def part(count):
            return next(words) if count == 1 else "[" + ", ".join(next(words) for _ in range(count)) + "]"

        records = ["(" + ", ".join(part(k) for k in width.parts) + ")" for _ in range(width.count)]
        value = "[" + ", ".join(records) + "]"
    elif width == OPTIONAL:
        value = "Some(" + sim_literal(data) + ")" if data else "None"
    elif width == "bool":
        value = "true" if any(data) else "false"
    else:
        value = sim_literal(data)
    return {"type": type_name(width), "value": value}


def fixture_arguments(layout, stream):
    values, stack = {}, []
    pos = 0

    def take_size():
        nonlocal pos
        length, pos = read_compact_size(stream, pos, len(stream))
        return length

    selected = "main"
    if "one_time" in layout:
        n = take_size()
        selector = stream[pos:pos+n]
        pos += n
        selected = "one_time" if any(selector) else "recovery"
        values["ONE_TIME"] = typed("bool", selector)
        stack.append(n)
    for branch, fields in layout.items():
        active = branch == selected
        for field in fields:
            size = field.byte_width
            if field.width == OPTIONAL:
                size = take_size() if active else 0
            if field.name == "even_nonce_y" or not active:
                # The extra wide-curve coordinate has a fixed wire width.
                data = bytes(size)
            else:
                data = stream[pos:pos+size]
                if len(data) != size:
                    raise ValueError(f"Truncated witness field {field.name}")
                pos += size
            if active:
                stack.append(size)
            values[field.name.upper()] = typed(field.width, data)
    if pos != len(stream):
        raise ValueError("Unconsumed example witness")
    return stack, values


def compile_sizes(path, witness):
    with TemporaryDirectory() as directory:
        wit = Path(directory) / "example.wit"
        wit.write_text(json.dumps(witness))
        result = subprocess.run([os.environ.get("SIMC", "simc"), "-t", "bitcoin", "--json",
                                 "-w", wit, path], stdout=subprocess.PIPE, check=True)
    encoded = json.loads(result.stdout)
    return tuple(len(base64.b64decode(encoded[key] or "", validate=True)) for key in ("program", "witness"))


def measure(entry, fixture, source, layout, reg_size, path):
    key = entry["id"]
    ctx = fixture.get("context", {})
    control = len(ctx["controlHex"]) // 2 if ctx else 33  # Playground local P2MR tree.
    annex = len(ctx.get("annexHex", "")) // 2
    gsr = gsr_size(source["gsr"])
    if key == "delegation":
        # The two input witnesses each reveal their own program and path.
        rows = []
        sig = bytes.fromhex(fixture["witnesses"][0][0])
        sim, bits = compile_sizes(path, {"SOURCE_SIGNATURE": typed("Signature", sig)})
        for stack in fixture["witnesses"]:
            *args, leaf, proof = [len(bytes.fromhex(x)) for x in stack]
            rows.append([spend(leaf, args, proof), spend(gsr, args, proof + 32),
                         spend(sim, [bits], proof + 32, simplicity=True)])
        return [{k: a[k] + b[k] for k in a} for a, b in zip(*rows)]

    raw = bytes.fromhex(fixture["streamHex"])
    if entry["kind"] == "introspection":
        args, values = [], {}
        if "matt" not in key:
            values["SPENT_SCRIPT"] = typed(34, bytes.fromhex(ctx["spentScriptHex"]))
        if "counter" in key:
            args.append(1)
            values["COUNTER"] = typed(1, raw[-1:])
        if "caboose" in key:
            args.append(36)
            values["PARENT_FUNDING_OUTPOINT"] = typed(36, raw[-37:-1])
        if "trigger" in key:
            args = [32, 64]
            values["PAYOUT_KEY"] = typed(32, raw[-96:-64])
            values["HOT_SIGNATURE"] = typed("Signature", raw[-64:])
    else:
        args, values = fixture_arguments(layout, raw)
    sim, bits = compile_sizes(path, values)
    reg = spend(reg_size, [len(raw)], control, annex)
    assert reg["witness"] == fixture.get("expected", {}).get("witnessBytes", reg["witness"])
    return [reg, spend(gsr, args, control + 32, annex), spend(sim, [bits], control + 32, annex, simplicity=True)]

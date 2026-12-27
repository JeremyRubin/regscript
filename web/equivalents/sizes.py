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


# Bitcoin Script with the restored BIP 441 opcodes and the extensions
# used by the listings (https://github.com/bitcoin/bips/pull/2360).
GSR_OPCODES = {
    **{f"OP_{n}": 0x50 + n for n in range(1, 17)},
    "OP_0": 0x00, "OP_SUCCESS79": 0x4F, "OP_TRUE": 0x51, "OP_NOP": 0x61,
    "OP_IF": 0x63, "OP_NOTIF": 0x64, "OP_ELSE": 0x67, "OP_ENDIF": 0x68,
    "OP_VERIFY": 0x69, "OP_RETURN": 0x6A, "OP_TOALTSTACK": 0x6B, "OP_FROMALTSTACK": 0x6C,
    "OP_2DROP": 0x6D, "OP_2DUP": 0x6E, "OP_2SWAP": 0x72,
    "OP_DROP": 0x75, "OP_DUP": 0x76, "OP_NIP": 0x77, "OP_OVER": 0x78,
    "OP_PICK": 0x79, "OP_ROLL": 0x7A, "OP_ROT": 0x7B, "OP_SWAP": 0x7C,
    "OP_CAT": 0x7E, "OP_SUBSTR": 0x7F, "OP_LEFT": 0x80, "OP_RIGHT": 0x81, "OP_SIZE": 0x82,
    "OP_AND": 0x84, "OP_OR": 0x85, "OP_XOR": 0x86, "OP_EQUAL": 0x87, "OP_EQUALVERIFY": 0x88,
    "OP_1ADD": 0x8B, "OP_1SUB": 0x8C, "OP_2MUL": 0x8D, "OP_2DIV": 0x8E,
    "OP_NOT": 0x91, "OP_0NOTEQUAL": 0x92, "OP_ADD": 0x93, "OP_SUB": 0x94,
    "OP_MUL": 0x95, "OP_DIV": 0x96, "OP_MOD": 0x97, "OP_UPSHIFT": 0x98, "OP_DOWNSHIFT": 0x99,
    "OP_NUMEQUAL": 0x9C, "OP_NUMEQUALVERIFY": 0x9D, "OP_LESSTHAN": 0x9F,
    "OP_GREATERTHAN": 0xA0, "OP_LESSTHANOREQUAL": 0xA1, "OP_GREATERTHANOREQUAL": 0xA2,
    "OP_MIN": 0xA3, "OP_MAX": 0xA4, "OP_SHA256": 0xA8, "OP_HASH256": 0xAA,
    "OP_CHECKSIG": 0xAC, "OP_CHECKSIGVERIFY": 0xAD,
    "OP_CHECKLOCKTIMEVERIFY": 0xB1, "OP_CHECKSEQUENCEVERIFY": 0xB2, "OP_TX": 0xBF,
    "OP_CHECKSIGFROMSTACK": 0xCC, "OP_BYTEREV": 0xCF, "OP_MACRO": 0xD0, "OP_CALLMACRO": 0xD1,
}


def witness_sizes(script, arguments, witness_data, other_framing, tagged=None):
    framing = other_framing + len(compact_size(script))
    sizes = dict(script=script, arguments=arguments, framing=framing, witnessData=witness_data,
                 witness=script + framing + witness_data)
    if tagged is not None:
        tagged_framing = other_framing + len(compact_size(tagged))
        sizes.update(taggedProgram=tagged, taggedFraming=tagged_framing,
                     taggedWitness=tagged + tagged_framing + witness_data)
    return sizes


def spend(program, arguments, control, annex=0, *, simplicity=False, encode=None):
    script = len(program)
    items = [*arguments, control]
    if simplicity:
        items.append(32)  # Revealed commitment Merkle root.
    if annex:
        items.append(annex)
    other_framing = len(compact_size(len(items) + 1)) + sum(len(compact_size(size)) for size in items)
    item = encode(program) if encode else None
    tagged = len(item) if item is not None else None
    return witness_sizes(script, sum(arguments), sum(items), other_framing, tagged)


def push_bytes(data):
    size = len(data)
    if size == 1 and 1 <= data[0] <= 16:
        return bytes([0x50 + data[0]])
    if size <= 75:
        return bytes([size]) + data
    for opcode, width in ((0x4C, 1), (0x4D, 2), (0x4E, 4)):
        if size < 1 << (8 * width):
            return bytes([opcode]) + size.to_bytes(width, "little") + data
    raise ValueError("GSR push exceeds the four-byte length limit")


def gsr_program(source):
    """Assemble the GSR syntax emitted by the playground translations."""
    tokens = iter(re.sub(r"#[^\n]*", "", source).split())
    macros = {}

    def sequence(stop=None):
        program = bytearray()
        for token in tokens:
            if token == stop:
                return program
            if token == "OP_MACRO":
                name = next(tokens)
                if next(tokens, None) != "{":
                    raise ValueError("Expected GSR macro body")
                body = sequence("}")
                macros[name] = len(macros)
                program.append(GSR_OPCODES[token])
                program += compact_size(len(body)) + body
            elif token == "OP_CALLMACRO":
                program.append(GSR_OPCODES[token])
                program += compact_size(macros[next(tokens)])
            elif token.isdecimal():
                if (next(tokens, None), next(tokens, None)) != ("*", "["):
                    raise ValueError("Expected a repeated GSR instruction group")
                program += int(token) * sequence("]")
            elif token.startswith("0x"):
                program += push_bytes(bytes.fromhex(token[2:]))
            elif token in GSR_OPCODES:
                program.append(GSR_OPCODES[token])
            else:
                raise ValueError(f"Unknown GSR token {token}")
        if stop:
            raise ValueError(f"Missing {stop} in GSR listing")
        return program

    return bytes(sequence())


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


def compile_simplicity(path, witness):
    with TemporaryDirectory() as directory:
        wit = Path(directory) / "example.wit"
        wit.write_text(json.dumps(witness))
        result = subprocess.run([os.environ.get("SIMC", "simc"), "-t", "bitcoin", "--json",
                                 "-w", wit, path], stdout=subprocess.PIPE, check=True)
    encoded = json.loads(result.stdout)
    return tuple(base64.b64decode(encoded[key] or "", validate=True) for key in ("program", "witness"))


def measure(entry, fixture, source, layout, program, path, encode):
    key = entry["id"]
    ctx = fixture.get("context", {})
    control = len(ctx["controlHex"]) // 2 if ctx else 33  # Playground local P2MR tree.
    annex = len(ctx.get("annexHex", "")) // 2
    if key == "delegation":
        # The two input witnesses each reveal their own program and path.
        rows = []
        gsr = gsr_program(source["gsr"])
        sig = bytes.fromhex(fixture["witnesses"][0][0])
        sim, bits = compile_simplicity(path, {"SOURCE_SIGNATURE": typed("Signature", sig)})
        for stack in fixture["witnesses"]:
            *args, leaf, proof = [bytes.fromhex(x) for x in stack]
            lengths = list(map(len, args))
            rows.append([spend(leaf, lengths, len(proof)), spend(gsr, lengths, len(proof), encode=encode),
                         spend(sim, [len(bits)], len(proof), simplicity=True, encode=encode)])
        return [{k: a[k] + b[k] for k in a} for a, b in zip(*rows)]

    raw = bytes.fromhex(fixture["streamHex"])
    # A tape chosen for Zstd alone can discard pages needed by execution.
    scheduled = fixture.get("scheduling", {}).get("answer", "yes") == "yes"
    reg = spend(program, [len(raw)], control, annex, encode=encode if scheduled else None)
    assert reg["witness"] == fixture.get("expected", {}).get("witnessBytes", reg["witness"])
    if entry.get("regscriptOnly"):
        return [reg, None, None]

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
    sim, bits = compile_simplicity(path, values)
    return [reg, spend(gsr_program(source["gsr"]), args, control, annex, encode=encode),
            spend(sim, [len(bits)], control, annex, simplicity=True, encode=encode)]

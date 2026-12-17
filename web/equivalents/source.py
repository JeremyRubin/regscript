"""Render finite verifier expressions as GSR macro assembly and SimplicityHL.

A value is either a fixed-width big-endian byte string or one of the few
explicit sum types used by a policy. Only the GSR renderer assigns stack
depths. Neither renderer reads witness values when selecting instructions.
"""

from dataclasses import dataclass
from itertools import count
from collections import Counter
import re


WORDS = (1, 2, 4, 8, 16, 32)


@dataclass(frozen=True)
class ProofArray:
    count: int
    parts: tuple[int, ...]
    node_bytes: int

    @property
    def size(self):
        return self.count * sum(self.parts) * self.node_bytes

    @property
    def element(self):
        node = type_name(self.node_bytes)
        return "(" + ", ".join(node if n == 1 else f"[{node}; {n}]" for n in self.parts) + ")"


def type_name(width):
    if isinstance(width, ProofArray):
        return f"[{width.element}; {width.count}]"
    if width in WORDS:
        return f"u{width * 8}"
    if isinstance(width, int):
        return f"[u8; {width}]" if width else "()"
    return width


def array_type(n):
    return f"[u8; {n}]"


def from_array(expr, n):
    return f"<{array_type(n)}>::into({expr})" if n in WORDS else expr


def to_array(expr, n):
    return f"<{type_name(n)}>::into({expr})" if n in WORDS else expr


def sim_literal(data):
    return "0x" + data.hex() if data else "()"


def push(data):
    return "0x" + data.hex() if data else "OP_0"


def number(n):
    if 0 <= n <= 16:
        return f"OP_{n}"
    return push(n.to_bytes((n.bit_length() + 7) // 8, "little"))


@dataclass(frozen=True)
class Value:
    name: str
    width: int | str | ProofArray
    data: bytes | None = None

    @property
    def byte_width(self):
        if isinstance(self.width, ProofArray):
            return self.width.size
        return self.width if isinstance(self.width, int) else None


def literal(data):
    return Value(sim_literal(data), len(data), data)


def uint(n, size):
    return literal(n.to_bytes(size, "big"))


class Body:
    def __init__(self, library, name, params=()):
        self.library = library
        self.name = name
        self.params = [Value(k, w) for k, w in params]
        self.inputs = []
        self.steps = []
        self.serial = count(1)

    def witness(self, width, name):
        value = Value(name.lower(), width)
        self.inputs.append(value)
        return value

    def emit(self, name, width, args, script, expression):
        value = Value(f"{name}_{next(self.serial)}", width) if width is not None else None
        self.steps.append((value, args, script, expression))
        return value

    def call(self, name, args, width):
        script = self.library.functions[name][0]
        if script and not re.fullmatch(r"OP_[A-Z0-9]+", script):
            script = "@" + name
        return self.emit(
            name,
            width,
            args,
            script,
            f"{name}({', '.join(v.name for v in args)})",
        )

    def require(self, value):
        self.emit("verify", None, [value], "OP_VERIFY", f"assert!({value.name})")

    def finish(self, result=None):
        # The GSR witness places the first field on top. A macro consumes
        # its parameters in their declaration order (last parameter on top).
        stack = self.params.copy() + self.inputs[::-1]
        remaining = Counter(v for _, args, _, _ in self.steps for v in args)
        if result:
            remaining[result] += 1
        unread = set(self.inputs)
        gs, sim = [], []

        def operand(v):
            if v.data is not None:
                stack.append(None)
                return push(v.data)
            depth = len(stack) - 1 - stack.index(v)
            remaining[v] -= 1
            if remaining[v]:
                load = pick(depth)
            else:
                stack.pop(len(stack) - 1 - depth)
                load = {0: "", 1: "OP_SWAP", 2: "OP_ROT"}.get(depth)
                if load is None:
                    load = number(depth) + " OP_ROLL"
            stack.append(None)
            if v in unread:
                unread.remove(v)
                if self.name == "main":
                    sim.append(f"let {v.name}: {self.library.witness_type(v.width)} = witness::{v.name.upper()};")
                if v.byte_width is not None:
                    load += f" OP_SIZE {number(v.byte_width)} OP_NUMEQUALVERIFY"
            return load.strip()

        for v in self.inputs:
            if not remaining[v] and v.byte_width is not None:
                gs.append(
                    f"{pick(len(stack) - 1 - stack.index(v))} OP_SIZE {number(v.byte_width)} OP_NUMEQUALVERIFY OP_DROP"
                )
        previous_var, previous_expr = None, None
        for var, args, code, expr in self.steps:
            tokens = [operand(arg) for arg in args]
            if args:
                del stack[-len(args) :]
            if var:
                stack.append(var)
            tokens.append(code)
            line = " ".join(t for t in tokens if t)
            if line:
                gs.append(line)
            if code == "OP_VERIFY" and args == [previous_var] and not remaining[previous_var]:
                sim[-1] = f"assert!({previous_expr});"
            else:
                sim.append((f"let {var.name}: {type_name(var.width)} = " if var else "") + expr + ";")
            previous_var, previous_expr = var, expr
        if result:
            load = operand(result)
            stack.pop()
            if load:
                gs.append(load)
            if stack:
                gs.append("OP_TOALTSTACK")
            sim.append(result.name)
        pairs, last = divmod(len(stack), 2)
        if pairs:
            gs.append("OP_2DROP" if pairs == 1 else f"{pairs} * [ OP_2DROP ]")
        if last:
            gs.append("OP_DROP")
        if result and stack:
            gs.append("OP_FROMALTSTACK")
        elif not result and self.name == "main":
            # A terminal predicate already supplies the clean-stack result.
            if gs and gs[-1] == "OP_VERIFY":
                gs.pop()
            elif gs and gs[-1].endswith("OP_CHECKSIGVERIFY"):
                gs[-1] = gs[-1].removesuffix("VERIFY")
            else:
                gs.append("OP_TRUE")
        params = self.params if self.name == "main" else self.params + self.inputs
        args = ", ".join(f"{p.name}: {type_name(p.width)}" for p in params)
        out = f" -> {type_name(result.width)}" if result else ""
        sim = f"fn {self.name}({args}){out} {{\n" + "\n".join("    " + s for s in sim) + "\n}"
        return "\n".join(gs), sim


def pick(depth):
    return {0: "OP_DUP", 1: "OP_OVER"}.get(depth) or number(depth) + " OP_PICK"


class Library:
    def __init__(self):
        self.functions = {}
        self.aliases = {}

    def alias(self, name, definition):
        if self.aliases.setdefault(name, definition) != definition:
            raise ValueError(f"Conflicting SimplicityHL type {name}")
        return name

    def witness_type(self, width):
        if isinstance(width, ProofArray):
            for name, definition in self.aliases.items():
                if definition == width.element:
                    return f"[{name}; {width.count}]"
        return type_name(width)

    def define(self, name, params, build):
        if name not in self.functions:
            body = Body(self, name, params)
            result = build(body, *body.params)
            self.functions[name] = body.finish(result)
        return name

    def raw(self, name, gsr, simplicity):
        self.functions.setdefault(name, (gsr, simplicity))
        return name

    def render(self, main, label, *, inline_single_use=False):
        script, sim = main
        # GSR macro bodies can reference only earlier declarations. Emit the
        # reachable definitions in dependency order and give their indices names.
        macros = {}
        # Inlining a single call saves the macro declaration and its index.
        # Keep helpers when the listing uses assembly-time repeats.
        listings = [script, *(gsr for gsr, _ in self.functions.values())]
        uses = Counter(re.findall(r"@(\w+)", "\n".join(listings))) if inline_single_use and not any(
            " * [" in listing for listing in listings) else Counter()

        def calls(code):
            def reference(match):
                name = match[1]
                if uses[name] == 1:
                    return calls(self.functions[name][0])
                if name not in macros:
                    body = calls(self.functions[name][0])
                    macros[name] = f"OP_MACRO {name} {{\n{body}\n}}"
                return "OP_CALLMACRO " + name

            return re.sub(r"@(\w+)", reference, code)

        script = calls(script)
        types = [f"type {name} = {definition};" for name, definition in self.aliases.items()]
        functions = [s for _, s in self.functions.values() if s]
        gsr = [
            f"# {label}\n# The first witness field is on top.",
            *macros.values(),
            "# Spending condition\n" + script if macros else script,
        ]
        if any(name.startswith("verify_hypertree_") for name in macros):
            gsr[0] += "\n# The FORS forest and the hypertree each use one witness item, in proof order."
        elif any(name.startswith("wots_tips_") for name in macros):
            gsr[0] += "\n# Each Winternitz batch supplies its chain openings as one stack item."
        if "walk_ring" in macros:
            gsr[0] += "\n# The ring walk reads its 44 openings from one witness item."
        if "walk_graph" in macros:
            gsr[0] += "\n# The graph walk reads the twelve groups of node openings from one witness item."
        if any("even_nonce_y" in text for text in (script, sim)):
            gsr[0] += "\n# Add the canonical even affine nonce y below the signature."
            sim = "// EVEN_NONCE_Y opens the affine nonce checked by the projective equation.\n" + sim
        return dict(
            gsr="\n\n".join(gsr) + "\n",
            simplicity="\n\n".join([f'simc "0.10.0";\n// {label} · SimplicityHL (Bitcoin)', *types, *functions, sim])
            + "\n",
        )

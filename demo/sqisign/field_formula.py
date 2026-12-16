"""Read a straight-line SQIsign field formula from Clang's typed C AST."""

import json
import os
import subprocess

from rv_image import check_revision


def reference(expr):
    kind = expr["kind"]
    if kind == "ImplicitCastExpr" and expr["castKind"] not in ("FunctionToPointerDecay", "LValueToRValue", "NoOp"):
        raise ValueError(f"unsupported C conversion {expr['castKind']}")
    if kind in ("ImplicitCastExpr", "ParenExpr") or (kind == "UnaryOperator" and expr["opcode"] == "&"):
        return reference(expr["inner"][0])
    if kind == "MemberExpr":
        return reference(expr["inner"][0]) + "." + expr["name"]
    if kind == "DeclRefExpr":
        return expr["referencedDecl"]["name"]
    raise ValueError(f"unsupported C operand {kind}")


def field_formula(source, filename, function):
    """Read field calls and lvalues. Reject other expressions and control flow."""
    check_revision(source)
    dirs = ["include", "src/common/generic/include", "src/mp/ref/include", "src/gf/ref/include",
            "src/gf/ref/p324_3/include", "src/ec/ref/include", "src/precomp/ref/p324_3/include"]
    command = [os.environ.get("CLANG", "clang"), "-std=c11", "-DNDEBUG", "-DRADIX_64", "-DHAVE_UINT128",
               "-DSQISIGN_BUILD_TYPE_REF", "-DSQISIGN_GF_IMPL_REF", "-DSQISIGN_VARIANT=p324_3",
               *["-I" + str(source / directory) for directory in dirs], "-fsyntax-only",
               "-Xclang", "-ast-dump=json", "-Xclang", "-ast-dump-filter=" + function, source / filename]
    ast = subprocess.check_output(command, text=True).strip()
    prefix = "sqisign_p324_3_ref_"
    definitions = []
    while ast:
        decl, end = json.JSONDecoder().raw_decode(ast)
        ast = ast[end:].strip()
        if decl["kind"] == "FunctionDecl" and decl["name"] == prefix + function:
            definitions.extend(node for node in decl["inner"] if node["kind"] == "CompoundStmt")
    if len(definitions) != 1:
        raise ValueError(f"expected one definition of {function}")
    calls = []
    for statement in definitions[0]["inner"]:
        if statement["kind"] == "DeclStmt" and all(
                node["kind"] == "VarDecl" and not node.get("inner") for node in statement["inner"]):
            continue
        if statement["kind"] != "CallExpr":
            raise ValueError(f"unsupported C statement {statement['kind']}")
        callee, dst, *inputs = map(reference, statement["inner"])
        operation = callee.removeprefix(prefix + "fp2_")
        arity = {"sqr": 1, "add": 2, "sub": 2, "mul": 2}
        if callee != prefix + "fp2_" + operation or len(inputs) != arity.get(operation):
            raise ValueError(f"unsupported field call {callee}")
        calls.append([operation, dst, *inputs])
    return calls

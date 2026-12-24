"""Fold the linked nodes of the Yukon graph proof in traversal order."""

from operations import array_shift
from source import number


def is_graph_walk(body, tail):
    def lines(code):
        return [" ".join([op, *args]) for op, args, _, _ in code]

    if lines(body) != [
        "POP r5 m1", "SLICE r6 bytes r5 0 2 2", "JOIN r6 r0 r4 r6", "SLICE r8 bytes r5 2 1 1",
        "DIGITS r9 r5 24 2 4", "REDUCE L1 r10 r9 3 1", "READ r11 16",
        "CHAIN r11 r11 r10 12 1:16 b11 r6 r8", "HASH r7 16 b12 r6 r8 r11 r7", "REPEAT 3",
    ]:
        return False
    edges = body[-1][2]
    return (lines(edges) == [
                "SLICE r10 bytes[i] r9 0 1 1", "SLICE r12 bits r8 7 1 8", "NOT r12 r12",
                "SLICE r13 bits r8 0 7 1", "JOIN_BITS r14 r13 r12 1 1",
                "CHAIN r7 r7 b0 3 1:16 b13 r6 i r8", "READ r11 16",
                "CHAIN r11 r11 r10 3 1:16 b13 r6 i r14", "IF r12", "MOVE r8 r13",
            ] and lines(edges[8][2]) == ["HASH r7 16 b14 r6 i r13 r7 r11"]
            and lines(edges[8][3]) == ["HASH r7 16 b14 r6 i r13 r11 r7"]
            and lines(tail[:3]) == ["SLICE r8 bits r3 224 5 1", "JOIN r6 b15 r0 r4",
                                    "PATH r7 r6 r8 node:5 1:16 r7"])


def graph_root(b, seed, position, descriptors, proof, child):
    count = proof.width.count
    frames = f"[u32; {count}]"
    packed = b.emit("graph_nodes", frames, descriptors, " ".join(["OP_CAT"] * (count - 1)),
                    "[" + ", ".join(v.name for v in descriptors) + "]")
    proof_type = b.library.alias("GraphNodeProof", proof.width.element)
    shift = array_shift(b.library, count, "u32")
    state = b.library.alias("GraphState", f"(u128, u64, {frames}, u128)")
    # Each node's macro reads the checksum opening first, followed by its
    # four edge openings. The first field goes on top of the GSR stack.
    openings = [f"{number(9-i)} OP_PICK {number(16*i)} OP_16 OP_SUBSTR" for i in reversed(range(5))]
    advance = f"""OP_4 OP_PICK OP_4 OP_PICK OP_4 OP_PICK OP_4 OP_LEFT OP_3 OP_PICK
{' '.join(openings)} @recover_graph_node OP_NIP OP_TOALTSTACK
OP_DUP OP_SIZE OP_NIP {number(80)} OP_SUB OP_RIGHT OP_TOALTSTACK
OP_DUP OP_SIZE OP_NIP OP_4 OP_SUB OP_RIGHT OP_FROMALTSTACK OP_FROMALTSTACK"""
    b.library.raw("next_graph_node", advance, f"""fn next_graph_node(proof: {proof_type}, state: {state}) -> {state} {{
    let (seed, position, nodes, child): {state} = state;
    let (node, rest): (u32, {frames}) = {shift}(nodes, 0);
    let (checksum, [a, b, c, d]): {proof_type} = proof;
    let root: u128 = recover_graph_node(seed, position, node, child, checksum, a, b, c, d);
    (seed, position, rest, root)
}}""")
    b.library.raw("walk_graph", f"{count} * [ @next_graph_node ]\nOP_TOALTSTACK OP_2DROP OP_2DROP OP_FROMALTSTACK",
                  f"""fn walk_graph(seed: u128, position: u64, nodes: {frames}, proof: [{proof_type}; {count}], child: u128) -> u128 {{
    let (_, _, _, root): {state} = array_fold::<next_graph_node, {count}>(proof, (seed, position, nodes, child));
    root
}}""")
    return b.call("walk_graph", [seed, position, packed, proof, child], 16)

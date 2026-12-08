"""Turn a CBMC DIMACS formula and a text LRAT/RUP refutation into a Lean theorem."""

import argparse
from pathlib import Path


def read_cnf(path):
    # CBMC writes one zero-terminated clause per line and comments after the clauses.
    with path.open() as source:
        rows = (line.split() for line in source)
        rows = (row for row in rows if row and row[0] != "c")
        header = next(rows, [])
        if len(header) != 4 or header[:2] != ["p", "cnf"]:
            raise ValueError("missing DIMACS header")
        variables, count = map(int, header[2:])
        clauses = {}
        for clause_id, row in enumerate(rows, 1):
            terms = list(map(int, row))
            if terms[-1] != 0 or any(not 0 < abs(x) <= variables for x in terms[:-1]):
                raise ValueError(f"invalid DIMACS clause {clause_id}")
            clauses[clause_id] = terms[:-1]
        if variables < 0 or count != len(clauses) or count == 0:
            raise ValueError("invalid DIMACS clause or variable count")
    return clauses


def read_rup(path, clauses):
    steps = {}
    empty = None
    with path.open() as source:
        for line in source:
            row = line.split()
            if not row:
                continue
            if len(row) >= 2 and row[1] == "d":
                if int(row[0]) < 0 or row[-1] != "0" or any(int(v) <= 0 for v in row[2:-1]):
                    raise ValueError("invalid LRAT deletion")
                # RUP stays sound with all earlier clauses retained.
                continue
            number, *tokens = map(int, row)
            sep = tokens.index(0)
            literals, hints = tokens[:sep], tokens[sep + 1:]
            if number <= 0 or number in clauses or not hints or hints[-1] != 0:
                raise ValueError(f"invalid LRAT addition {number}")
            if any(h not in clauses for h in hints[:-1]):
                raise ValueError(f"step {number} requires earlier positive RUP hints")
            clauses[number] = literals
            steps[number] = hints[:-1]
            if not literals:
                empty = number
    if empty is None:
        raise ValueError("missing empty clause")
    return steps, empty


def falsifies(literal):
    return f"(¬p {literal})" if literal > 0 else f"p {-literal}"


def clause_type(literals):
    # A satisfying assignment cannot falsify all the literals in a clause.
    return " → ".join([*(falsifies(lit) for lit in literals), "False"])


def conjunction(terms):
    if len(terms) == 1:
        return terms[0]
    middle = len(terms) // 2
    return f"({conjunction(terms[:middle])} ∧ {conjunction(terms[middle:])})"


def projection(index, length):
    path = ""
    while length > 1:
        middle = length // 2
        if index < middle:
            path += ".1"
            length = middle
        else:
            path += ".2"
            index -= middle
            length -= middle
    return path


def propagation(literals, hints, clauses):
    """Find the unit propagations on which the final contradiction depends."""
    known = {lit: f"a{j}" for j, lit in enumerate(literals)}
    units = []
    for j, hint in enumerate(hints):
        clause = clauses[hint]
        missing = {lit for lit in clause if lit not in known}
        if len(missing) > 1:
            raise ValueError(f"hint {hint} is not unit")
        arguments = [known.get(lit, "t") for lit in clause]
        if not missing:
            needed = set(arguments)
            for name, _, _, dependencies in reversed(units):
                if name in needed:
                    needed.update(dependencies)
            return [u for u in units if u[0] in needed], hint, arguments
        literal, = missing
        name = f"u{j}"
        units.append((name, literal, hint, arguments))
        known[-literal] = name
    raise ValueError("RUP hints did not reach a contradiction")


def emit(clauses, original_count, steps, empty, out):
    needed = {empty}
    derivations = {}
    for i in reversed(steps):
        if i in needed:
            units, conflict, args = propagation(clauses[i], steps[i], clauses)
            needed.add(conflict)
            needed.update(hint for _, _, hint, _ in units)
            derivations[i] = units, conflict, args

    # Preserve every conjunct in the query. Packing the unused clauses as
    # decimal text keeps large bit-blasted C formulas inexpensive to elaborate.
    used = sorted(i for i in needed if i <= original_count)
    positions = {i: index for index, i in enumerate(used)}
    width = 64
    blocks = (len(used) + width - 1) // width
    print("namespace NativeVC", file=out)
    print("def otherClauses : String := \"", end="", file=out)
    for i in range(1, original_count + 1):
        if i not in positions:
            print(*clauses[i], 0, end="\\n", file=out)
    print("\"", file=out)
    print("""def holds (p : Nat → Prop) (cnf : String) : Prop :=
  ∀ row ∈ cnf.splitOn "\\n", row ≠ "" →
    ∃ token ∈ row.splitOn " ", ∃ n : Int, token.toInt? = some n ∧
      ((0 < n ∧ p n.natAbs) ∨ (n < 0 ∧ ¬p n.natAbs))""", file=out)
    for b in range(blocks):
        chunk = used[b * width:(b + 1) * width]
        terms = [f"({clause_type(clauses[i])})" for i in chunk]
        print(f"def block{b} (p : Nat → Prop) : Prop := {conjunction(terms)}", file=out)
    block_terms = [f"block{b} p" for b in range(blocks)]
    print("def verificationCondition (p : Nat → Prop) : Prop :=",
          conjunction(block_terms), "∧ holds p otherClauses", file=out)

    def proof(i):
        if i > original_count:
            return f"(c{i} p h)"
        b, index = divmod(positions[i], width)
        size = min(width, len(used) - b * width)
        return "h.1" + projection(b, blocks) + projection(index, size)

    for i in reversed(derivations):
        units, conflict, args = derivations[i]
        decl = "theorem unsat" if i == empty else f"private theorem c{i}"
        print(f"{decl} (p : Nat → Prop) (h : verificationCondition p) : {clause_type(clauses[i])} :=", file=out)
        if clauses[i]:
            print("  fun", *(f"a{j}" for j in range(len(clauses[i]))), "=>", file=out)
        for name, lit, hint, arguments in units:
            intro = "Classical.byContradiction fun t =>" if lit > 0 else "fun t =>"
            print(f"  let {name} : {falsifies(-lit)} := {intro}", proof(hint), *arguments, file=out)
        print(" ", proof(conflict), *args, file=out)
    print("end NativeVC\n#print axioms NativeVC.unsat", file=out)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("formula", type=Path)
    parser.add_argument("certificate", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    clauses = read_cnf(args.formula)
    original_count = len(clauses)
    steps, empty = read_rup(args.certificate, clauses)
    with args.output.open("w") as target:
        emit(clauses, original_count, steps, empty, target)


if __name__ == "__main__":
    main()

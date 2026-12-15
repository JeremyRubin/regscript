import RegScript.FourHNativeBits
import RegScript.FourHNativeWidths

/-! Native table assembly. The build and read operations are explicit so
that the canonical-row and fast-lookup refinements apply to the header,
literal and distance codebooks at their individual construction sites. -/
namespace RegScript.FourHNative
open FourHWire (Code Cursor Read)

elab "fourHNat!" name:str : term => do
  let key := name.getString
  let dump ← cppAst "-ast-dump" key (← Lean.getFileName)
  unless dump.startsWith ("Dumping (anonymous namespace)::" ++ key ++ ":\n") do
    throwError "missing 4h constant {key}"
  let values := (dump.splitOn "\n").filterMap fun line => do
    let [_,value] := line.splitOn "value: Int " | none
    value.toNat?
  let [value] := values | throwError "expected a scalar 4h constant {key}"
  return Lean.mkNatLit value

def literalSymbols : Nat := fourHNat! "LITERALS"
def distanceSymbols : Nat := fourHNat! "DISTANCES"

private def tablesCpp (order : Array Nat) :=
  "bool read_tables(Bits &bits, Code &literals, Code &distances) {\n    constexpr unsigned int order[] = {" ++
  String.intercalate ", " (order.toList.map toString) ++
  "};\n    uint8_t header[19]{};\n    const unsigned int entries = 4 + bits.get(4);\n    for (unsigned int i = 0; i < entries; ++i)\n        header[order[i]] = bits.get(3);\n    Code meta;\n    if (!bits.valid || !meta.build(header, 19))\n        return false;\n    std::array<uint8_t, LITERALS + DISTANCES> widths;\n    if (!read_code_widths(bits, meta, widths))\n        return false;\n    return literals.build(widths.data(), LITERALS) && distances.build(widths.data() + LITERALS, DISTANCES);\n}"

elab "nativeHeaderOrder!" : term => do
  let src ← cppDeclaration "read_tables" (← Lean.getFileName)
  unless src = tablesCpp FourHWire.order do throwError "unsupported 4h table grammar"
  return Lean.toExpr FourHWire.order

def field (n : Nat) : Read Nat := fun c =>
  if c.bit+n ≤ c.bytes.size*8 then some (peek c n, {c with bit := c.bit+n}) else none

theorem field_eq {n : Nat} (small : n ≤ 25) : field n = FourHWire.bits n := by
  funext c
  exact (bits_eq_peek c small).symm

private def readHeader (i : Nat) (w : Array Nat) : Nat → Read (Array Nat)
  | 0 => pure w
  | n+1 => do
    let value ← field 3
    readHeader (i+1) (w.set! (nativeHeaderOrder!)[i]! value) n

private theorem header_eq (i : Nat) (w : Array Nat) (n : Nat) :
    readHeader i w n = FourHWire.headerWidths i w n := by
  induction n generalizing i w with
  | zero => rfl
  | succ n ih =>
    simp only [readHeader, FourHWire.headerWidths, field_eq (by decide : 3 ≤ 25)]
    congr 1; funext v; exact ih _ _

private theorem header_bounds (i : Nat) (w v : Array Nat) (n : Nat) (c c' : Cursor)
    (bounded : ∀ x ∈ w, x ≤ 7) (got : readHeader i w n c = some (v,c')) :
    v.size = w.size ∧ ∀ x ∈ v, x ≤ 7 := by
  induction n generalizing i w c with
  | zero => change some (w,c) = some (v,c') at got; obtain ⟨rfl,rfl⟩ := (Prod.mk.inj (Option.some.inj got)); exact ⟨rfl,bounded⟩
  | succ n ih =>
    rw [readHeader] at got
    change (field 3 c).bind _ = _ at got
    unfold field at got
    by_cases room : c.bit+3 ≤ c.bytes.size*8
    · simp only [if_pos room, Option.bind_some] at got
      have small : peek c 3 < 8 := Nat.mod_lt _ (Nat.two_pow_pos 3)
      have b := ih _ _ _ (fun x hx => ?_) got
      · simpa using b
      · simp only [Array.set!_eq_setIfInBounds, Array.setIfInBounds] at hx
        split at hx
        · rcases Array.mem_or_eq_of_mem_set hx with old|rfl
          · exact bounded _ old
          · omega
        · exact bounded _ hx
    · simp [room] at got

def tablesFrom (build : Array Nat → Nat → Option α) (read : α → Read Nat) : Read (α × α) := do
  let count := 4 + (← field 4)
  let widths ← readHeader 0 (Array.replicate 19 0) count
  let hdr ← liftM (m := Option) (build widths 7)
  let all ← nativeWidths (read hdr) #[]
  let lit ← liftM (m := Option) (build (all.extract 0 literalSymbols) 15)
  let dist ← liftM (m := Option) (build (all.extract literalSymbols (literalSymbols+distanceSymbols)) 15)
  return (lit,dist)

theorem tables_wire : tablesFrom FourHWire.codeTable FourHWire.symbol = FourHWire.tables := by
  have widths (hdr : Code) : nativeWidths (FourHWire.symbol hdr) #[] = FourHWire.readWidths hdr 437 #[] := by
    funext c
    exact widths_eq _ _ _ _ (by decide) (by decide)
  unfold tablesFrom FourHWire.tables
  simp only [field_eq (by decide : 4 ≤ 25), header_eq, widths]
  rfl

end RegScript.FourHNative

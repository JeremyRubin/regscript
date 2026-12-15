import RegScript.FourHNativeBits
import RegScript.FourHNativeWidths

set_option linter.unusedSimpArgs false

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

/-- The native loop reads at most 19 entries and every permutation value
is a valid index, including the zero-extended value on a failed get. -/
theorem order_index (c : Cursor) (i : Nat) (active : i < 4 + peek c 4) :
    i < FourHWire.order.size ∧ FourHWire.order[i]! < 19 := by
  have maxCount : peek c 4 < 16 := Nat.mod_lt _ (Nat.two_pow_pos 4)
  have size : FourHWire.order.size = 19 := rfl
  have bound : i < FourHWire.order.size := by omega
  have good : FourHWire.order.all (· < 19) := by decide +kernel
  refine ⟨bound, ?_⟩
  simpa [bound] using Array.all_eq_true.mp good i bound

private def runTables (build : Array Nat → Nat → Option α) (read : α → Read Nat)
    (c : Cursor) : Option ((α × α) × Cursor) := do
  let (count,c1) ← field 4 c
  let (widths,c2) ← readHeader 0 (Array.replicate 19 0) (4+count) c1
  let hdr ← build widths 7
  let (all,c3) ← nativeWidths (read hdr) #[] c2
  let lit ← build (all.extract 0 literalSymbols) 15
  let dist ← build (all.extract literalSymbols (literalSymbols+distanceSymbols)) 15
  return ((lit,dist),c3)

private theorem lift_bind (x : Option α) (k : α × Cursor → Option β) (c : Cursor) :
    ((liftM (m := Option) x : Read α) c).bind k = x.bind (fun a => k (a,c)) := by
  cases x <;> rfl

private theorem tables_run (build : Array Nat → Nat → Option α) (read : α → Read Nat)
    (c : Cursor) : tablesFrom build read c = runTables build read c := by
  simp only [tablesFrom, runTables, bind, StateT.bind, Option.bind_eq_bind,
    pure, StateT.pure, Option.pure_def, lift_bind]

private theorem bind_rel {x : Option α} {y : Option β} {r : α → β → Prop}
    (h : Option.Rel r x y) (f : α → Option γ) (g : β → Option δ)
    (next : ∀ a b, r a b → Option.Rel t (f a) (g b)) : Option.Rel t (x.bind f) (y.bind g) := by
  cases h with
  | none => exact .none
  | some rel => exact next _ _ rel

/-- Applying the individual code builder and symbol-reader refinements at
all three sites preserves failure and relates each successful codebook
with exactly the same ending cursor. -/
theorem tables_rel (build : Array Nat → Nat → Option α) (read : α → Read Nat)
    (r : α → Code → Prop)
    (make : ∀ w n, (n = 7 ∨ n = 15) → w.size ≤ 400 → (∀ x ∈ w, x ≤ n) →
      Option.Rel r (build w n) (FourHWire.codeTable w n))
    (reader : ∀ a b, r a b → read a = FourHWire.symbol b) (c : Cursor) :
    Option.Rel (fun a b => r a.1.1 b.1.1 ∧ r a.1.2 b.1.2 ∧ a.2 = b.2)
      (tablesFrom build read c) (FourHWire.tables c) := by
  rw [←tables_wire, tables_run, tables_run]
  simp only [runTables, bind, Option.bind_eq_bind]
  cases start : field 4 c with
  | none => exact .none
  | some nc =>
    obtain ⟨n,c1⟩ := nc
    simp only [Option.bind_some]
    cases hdr : readHeader 0 (Array.replicate 19 0) (4+n) c1 with
    | none => exact .none
    | some wc =>
      obtain ⟨w,c2⟩ := wc
      have ⟨sz,bounded⟩ := header_bounds _ _ _ _ _ _ (by simp) hdr
      simp only [bind, Option.bind_some]
      apply bind_rel (make w 7 (Or.inl rfl) (by simp at sz; omega) bounded)
      intro a b rep
      rw [reader a b rep]
      cases expanded : nativeWidths (FourHWire.symbol b) #[] c2 with
      | none => exact .none
      | some vc =>
        obtain ⟨v,c3⟩ := vc
        have ⟨nv,small⟩ := width_bounds _ _ _ _ _ (by decide) (by simp) expanded
        have slice (lo hi : Nat) : ∀ x ∈ v.extract lo hi, x ≤ 15 := by
          intro x hx
          obtain ⟨i,hi,rfl⟩ := Array.mem_extract_iff_getElem.mp hx
          exact small _ (Array.getElem_mem _)
        have ls : (v.extract 0 literalSymbols).size ≤ 400 := by
          simp [literalSymbols, nv]
        have ds : (v.extract literalSymbols (literalSymbols+distanceSymbols)).size ≤ 400 := by
          simp [literalSymbols, distanceSymbols, nv]
        simp only [Option.bind_some]
        apply bind_rel (make _ 15 (Or.inr rfl) ls (slice 0 literalSymbols))
        intro l l' hl
        apply bind_rel (make _ 15 (Or.inr rfl) ds (slice literalSymbols (literalSymbols+distanceSymbols)))
        intro d d' hd
        exact .some ⟨hl,hd,rfl⟩

/-- The two returned native codebooks retain their originating alphabet
sizes. This enables safe indexing by a raw symbol even before a sticky
read failure is observed by the decoder's outer loop. -/
theorem table_origins {build : Array Nat → Nat → Option α} {read : α → Read Nat}
    {c c' : Cursor} {l d : α} (got : tablesFrom build read c = some ((l,d),c')) :
    (∃ w : Array Nat, w.size = 400 ∧ (∀ x ∈ w, x ≤ 15) ∧ build w 15 = some l) ∧
    (∃ w : Array Nat, w.size = 37 ∧ (∀ x ∈ w, x ≤ 15) ∧ build w 15 = some d) := by
  rw [tables_run] at got
  simp only [runTables, bind, Option.bind_eq_bind] at got
  cases start : field 4 c with
  | none => simp [start] at got
  | some nc =>
    obtain ⟨n,c1⟩ := nc
    simp only [start, Option.bind_some] at got
    cases header : readHeader 0 (Array.replicate 19 0) (4+n) c1 with
    | none => simp [header] at got
    | some wc =>
      obtain ⟨hw,c2⟩ := wc
      simp only [header, Option.bind_some] at got
      cases hc : build hw 7 with
      | none => simp [hc] at got
      | some h =>
        simp only [hc, Option.bind_some] at got
        cases widths : nativeWidths (read h) #[] c2 with
        | none => simp [widths] at got
        | some wc =>
          obtain ⟨w,c3⟩ := wc
          simp only [widths, Option.bind_some] at got
          have ⟨size,small⟩ := width_bounds _ _ _ _ _ (by decide) (by simp) widths
          have slice (lo hi : Nat) : ∀ x ∈ w.extract lo hi, x ≤ 15 := by
            intro x hx
            obtain ⟨i,hi,rfl⟩ := Array.mem_extract_iff_getElem.mp hx
            exact small _ (Array.getElem_mem _)
          cases a : build (w.extract 0 literalSymbols) 15 with
          | none => simp [a] at got
          | some lit =>
            simp only [a, Option.bind_some] at got
            cases b : build (w.extract literalSymbols (literalSymbols+distanceSymbols)) 15 with
            | none => simp [b] at got
            | some dist =>
              simp [b] at got
              obtain ⟨⟨rfl,rfl⟩,-⟩ := got
              exact ⟨⟨_, by simp [size,literalSymbols], slice _ _, a⟩,
                ⟨_, by simp [size,literalSymbols,distanceSymbols], slice _ _, b⟩⟩

end RegScript.FourHNative

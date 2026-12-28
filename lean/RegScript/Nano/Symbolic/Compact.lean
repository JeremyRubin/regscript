import RegScript.Nano.Symbolic.Number

namespace RegScript.NanoBase.Symbolic.Frame
open Std.Tactic.BVDecide ShaMessage

def little (v : Value) : BVExpr 64 := .extract 0 64 (ByteOutput.pack v)

theorem little_eq (env : BVExpr.Assignment) (v : Value) (fit : v.length ≤ 8) :
    ((little v).eval env).toNat = VM.littleEndian (readValue env v) := by
  have order (xs : Bytes) : VM.unsigned xs.reverse = VM.littleEndian xs := by
    induction xs with
    | nil => rfl
    | cons b bs ih =>
      change _ = b.toNat + 256 * VM.littleEndian bs
      rw [← ih]
      simp [VM.unsigned, List.reverse_cons, List.foldl_append, Nat.mul_comm, Nat.add_comm]
  have bound : ((ByteOutput.pack v).eval env).toNat < 2^64 :=
    Nat.lt_of_lt_of_le ((ByteOutput.pack v).eval env).isLt
      (Nat.pow_le_pow_right (by decide) (by omega))
  rw [little, BVExpr.eval_extract, BitVec.extractLsb'_toNat, Nat.shiftRight_zero,
    Nat.mod_eq_of_lt bound, pack_eq, order]
  rfl

abbrev Parsed := BVExpr 64 × Value

def extended (tail : Value) (width lower : Nat) : Paths Parsed :=
  let field := tail.take width
  if field.length = width then
    let x := little field
    .split (.literal (.bin x .ult (.const (BitVec.ofNat 64 lower)))) .reject
      (.done (x,tail.drop width))
  else .reject

def parseCompact : Value → Paths Parsed
  | [] => .reject
  | tag::tail =>
    .split (.literal (.bin tag .ult (.const 253))) (.done (little [tag],tail))
      (.split (.literal (.bin tag .eq (.const 253))) (extended tail 2 253)
        (.split (.literal (.bin tag .eq (.const 254))) (extended tail 4 65536)
          (extended tail 8 4294967296)))

def parsed (env : BVExpr.Assignment) (p : Parsed) : Nat × Bytes :=
  ((p.1.eval env).toNat, readValue env p.2)

private theorem extended_eq (env : BVExpr.Assignment) (tail : Value) (width lower : Nat)
    (fit : width ≤ 8) (small : lower < 2^64) :
    ((extended tail width lower).eval env).map (parsed env) = (do
      let field := (readValue env tail).take width
      guard (field.length = width)
      let n := VM.littleEndian field
      guard (lower ≤ n)
      return (n, (readValue env tail).drop width)) := by
  simp only [extended, readValue, ← List.map_take, ← List.map_drop, List.length_map, guard]
  split
  · have cmp : (show Predicate from .literal (.bin (little (tail.take width)) .ult
        (.const (BitVec.ofNat 64 lower)))).eval env = true ↔
        ¬ lower ≤ VM.littleEndian (readValue env (tail.take width)) := by
      change ((little (tail.take width)).eval env).ult (BitVec.ofNat 64 lower) = true ↔ _
      rw [BitVec.ult_iff_toNat_lt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small,
        little_eq env _ (by omega), Nat.not_le]
    simp only [Paths.eval, cmp, readValue]
    split
    · rfl
    · rename_i h; rw [if_pos (Classical.byContradiction h)]
      simp only [Option.map_some, parsed, little_eq env (tail.take width) (by omega)]
      rfl
  · rfl

theorem parseCompact_eq (env : BVExpr.Assignment) (v : Value) :
    ((parseCompact v).eval env).map (parsed env) = VM.readCompact (readValue env v) := by
  cases v with
  | nil => rfl
  | cons tag tail =>
    have lt : (show Predicate from .literal (.bin tag .ult (.const 253))).eval env = true ↔
        byte env tag < 253 := by
      change (tag.eval env).ult 253#8 = true ↔ _
      rw [BitVec.ult_iff_toNat_lt]
      rfl
    have eq (n : UInt8) :
        (show Predicate from .literal (.bin tag .eq (.const n.toBitVec))).eval env = true ↔
        byte env tag = n := by
      change (tag.eval env == n.toBitVec) = true ↔ _
      rw [beq_iff_eq, ← UInt8.toBitVec_inj]
      rfl
    have e253 := eq 253
    have e254 := eq 254
    change (show Predicate from .literal (.bin tag .eq (.const 253))).eval env = true ↔ _ at e253
    change (show Predicate from .literal (.bin tag .eq (.const 254))).eval env = true ↔ _ at e254
    simp only [parseCompact, Paths.eval, lt, e253, e254,
      show readValue env (tag::tail) = byte env tag :: readValue env tail from rfl, VM.readCompact]
    split
    · simp only [Option.map_some, parsed, little_eq env [tag] (by simp)]
      simp [readValue, VM.littleEndian]
    · split
      · exact extended_eq env tail 2 253 (by decide) (by decide)
      · split
        · exact extended_eq env tail 4 65536 (by decide) (by decide)
        · exact extended_eq env tail 8 4294967296 (by decide) (by decide)

def compactStream (k : BVExpr 64 → Handler) : Handler := fun args s =>
  parseCompact s.stream >>= fun p => k p.1 args {s with stream := p.2}

theorem compactStream_eq {env : BVExpr.Assignment} {ctx : VM.Context}
    {k : BVExpr 64 → Handler} {g : UInt64 → ReleaseMachine.Op Unit}
    (step : ∀ x, Correct env ctx (k x) (g (value64 env x))) :
    Correct env ctx (compactStream k) (ReleaseMachine.compactStream >>= g) := by
  intro args s t h
  rw [compactStream, Paths.eval_bind]
  simp only [ReleaseMachine.compactStream,
    StateT.run, bind, StateT.bind, ← h.stream, ← parseCompact_eq]
  cases (parseCompact s.stream).eval env with
  | none => exact .none
  | some p =>
    have word : (p.1.eval env).toNat.toUInt64 = value64 env p.1 := by
      apply UInt64.toNat.inj
      simp [value64]
    simp only [Option.map_some, parsed, Option.bind_some, word]
    exact step p.1 args {s with stream := p.2} {t with stream := readValue env p.2}
      {h with stream := rfl}

end RegScript.NanoBase.Symbolic.Frame

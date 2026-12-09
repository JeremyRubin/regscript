import RegScript.CSourceBaseValueSegments
import RegScript.CSourceBaseValueBounds

namespace RegScript.CSource.BaseValue
open VM MixedExec CellWrite

private def joinLines (size : Nat) (fortified : Bool) := [
  "static _Bool join(Machine *m, Reader *r, unsigned int dst) {", "    RsSpan parts[64];",
  "    uint8_t out[" ++ toString size ++ "];", "    size_t count, total = 0;",
  "    if (!rs_segments(m, r, parts, &count))", "        return 0;",
  "    for (size_t i = 0; i < count; ++i)", "        total += parts[i].len;",
  "    if (total > sizeof (out) || !debit(m, units(total, 8)))", "        return 0;",
  "    size_t offset = 0;", "    for (size_t i = 0; i < count; ++i) {", "        if (parts[i].len)",
  if fortified then "            __builtin___memcpy_chk(out + offset, parts[i].data, parts[i].len, __builtin_object_size(out + offset, 0));"
  else "            memcpy(out + offset, parts[i].data, parts[i].len);",
  "        offset += parts[i].len;", "    }", "    return rs_write_value(m, dst, (RsSpan){out, total});", "}"]

private def body : {n : Nat // (cHandlerLines! "values.c" "join") = joinLines n true ∨
    (cHandlerLines! "values.c" "join") = joinLines n false} := ⟨520, by decide +kernel⟩

private def sizeSum (abi : Charge.SizeABI) (acc n : Nat) :=
  match abi with
  | .word32 => (acc.toUInt32 + n.toUInt32).toNat
  | .word64 => (acc.toUInt64 + n.toUInt64).toNat

private def total (abi : Charge.SizeABI) (parts : List Bytes) :=
  parts.foldl (fun acc bytes => sizeSum abi acc bytes.length) 0

private theorem total_eq (abi : Charge.SizeABI) (parts : List Bytes) (count : parts.length ≤ 64)
    (short : ∀ v ∈ parts, v.length ≤ 520) : total abi parts = (parts.map List.length).sum := by
  have sumBound (ps : List Bytes) (h : ∀ v ∈ ps, v.length ≤ 520) :
      (ps.map List.length).sum ≤ 520*ps.length := by
    induction ps with
    | nil => simp
    | cons x xs ih =>
      have one := h x (.head _)
      have rest := ih (fun v mem => h v (.tail _ mem))
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ]; omega
  have fold (ps : List Bytes) (acc : Nat) (cap : acc + (ps.map List.length).sum < 2^32) :
      ps.foldl (fun a v => sizeSum abi a v.length) acc = acc + (ps.map List.length).sum := by
    induction ps generalizing acc with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, List.foldl_cons] at cap ⊢
      have a32 : acc < 2^32 := by omega
      have b32 : x.length < 2^32 := by omega
      have pair32 : acc + x.length < 2^32 := by omega
      have pair : sizeSum abi acc x.length = acc+x.length := by
        cases abi with
        | word32 => simp [sizeSum, UInt32.toNat_add, Nat.mod_eq_of_lt a32, Nat.mod_eq_of_lt b32,
            Nat.mod_eq_of_lt pair32]
        | word64 =>
          have a64 : acc < 2^64 := by omega
          have b64 : x.length < 2^64 := by omega
          have pair64 : acc + x.length < 2^64 := by omega
          simp [sizeSum, UInt64.toNat_add, Nat.mod_eq_of_lt a64, Nat.mod_eq_of_lt b64,
            Nat.mod_eq_of_lt pair64]
      rw [pair, ih _ (by omega), Nat.add_assoc]
  have cap := sumBound parts short
  exact (fold parts 0 (by omega)).trans (Nat.zero_add _)

private def copyParts (parts : List Bytes) :=
  parts.foldl (fun acc v => if v.isEmpty then acc else acc ++ v) []

private theorem copy_eq (parts : List Bytes) : copyParts parts = parts.flatten := by
  suffices h : ∀ (ps : List Bytes) (acc : Bytes),
      ps.foldl (fun a v => if v.isEmpty then a else a ++ v) acc = acc ++ ps.flatten by
    simpa [copyParts] using h parts []
  intro ps
  induction ps with
  | nil => simp
  | cons v ps ih =>
    intro acc
    rw [List.foldl_cons, ih]
    cases v <;> simp [List.append_assoc]
def join (e : Env σ) (s : State σ) (ord : Option UInt8) (dst : Nat) : Option (State σ) := do
  let (parts, done) ← Segments.call e s ord
  let length := total e.abi parts
  guard (length ≤ body.val)
  let paid ← pay done (Charge.spanUnits e.abi length 8)
  put e paid done.code dst (copyParts parts)

theorem join_eq (e : Env σ) (s : State σ) (ord : Option UInt8) (header count : UInt8)
    (sels : Bytes) (family : header.toNat / 16 = 6) (tail : Bytes) {sizeMax budget : Nat}
    (good : Valid e s sizeMax budget) (small : budget < 2^32) (size : sels.length = count.toNat)
    (wire : s.code.unread e.program = count :: sels ++ tail) :
    Option.Rel (fun next vm => next.code.unread e.program = tail ∧ Valid e next sizeMax budget ∧
      view e next = vm) (join e s ord (header.toNat % 16))
      (base e.ctx (ord.map UInt8.toNat) header (count :: sels) (view e s)) := by
  have read := Segments.call_eq e s ord count sels tail good small size wire
  simp only [join, base, family, bind]
  cases lhs : Segments.call e s ord <;> rw [lhs] at read
  all_goals
    cases rhs : VM.segments (view e s) (ord.map UInt8.toNat) count sels <;> rw [rhs] at read
    all_goals cases read
  case none.none.none => exact .none
  case some.some.some phys model rel =>
    obtain ⟨parts,done⟩ := phys
    obtain ⟨vs,vm⟩ := model
    obtain ⟨rfl, suffix, _, fresh, rfl⟩ := rel
    have bounds := Segments.bounds e s ord count sels good rhs
    simp only [Option.bind_some, body, total_eq e.abi parts bounds.1 bounds.2, copy_eq]
    by_cases fit : (parts.map List.length).sum ≤ 520
    · simp only [guard, fit, ↓reduceIte, pure, Option.bind_some, Charge.spanUnits_eq _ _ fit]
      have payLaw := pay_eq e done (units (parts.map List.length).sum) fresh small
      cases paid : pay done (units (parts.map List.length).sum) <;> rw [paid] at payLaw
      all_goals
        cases vm : (view e done).debit (units (parts.map List.length).sum) <;> rw [vm] at payLaw
        all_goals cases payLaw
      case none.none.none => exact .none
      case some.some.some next m agrees =>
        obtain ⟨_, valid, rfl⟩ := agrees
        exact put_eq e _ _ _ _ valid fresh.1 suffix
    · simp [guard, fit, failure]

theorem join_len {e : Env σ} {s next : State σ} {ord : Option UInt8} {dst : Nat}
    (done : join e s ord dst = some next) : next.code.len = s.code.len := by
  simp only [join, bind, Option.bind_eq_some_iff, Prod.exists] at done
  obtain ⟨_, _, segments, _, _, _, _, written⟩ := done
  exact (put_len written).trans (Segments.call_len segments)

end RegScript.CSource.BaseValue

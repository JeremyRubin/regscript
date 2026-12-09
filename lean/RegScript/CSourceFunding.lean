import RegScript.CSourceFrontend
import RegScript.Transaction

namespace RegScript.CSource.Funding
open Host

/-- Constants in the count guard and the CompactSize expression in rs_verify. -/
private structure Loop where
  shortCount : Nat
  longCount : Nat
  start : Nat
  shortLimit : Nat
  mediumLast : Nat
  shortWidth : Nat
  mediumWidth : Nat
  longWidth : Nat

private def Loop.lines (b : Loop) (parens : Bool) : List String :=
  let medium := if parens then s!"({b.mediumLast})" else toString b.mediumLast
  [
  "_Bool rs_verify(RsWorkspace *w, const RsVerifier *v, const RsSpan *items, size_t count, RsResult *result) {",
  "    if (result)", "        *result = (RsResult){0};",
  "    if (w)", "        w->error = RS_WORKSPACE_OK;",
  s!"    if (!w || !v || !v->authenticate || !items || (count != {b.shortCount} && count != {b.longCount}))",
  "        return 0;", s!"    size_t physical = {b.start};",
  "    for (size_t i = 0; i < count; ++i) {",
  "        size_t n = items[i].len;",
  "        if (n > MAX_WITNESS || (n && !items[i].data))", "            return 0;",
  s!"        physical += n + (n < {b.shortLimit} ? {b.shortWidth}U : n <= {medium} ? {b.mediumWidth}U : {b.longWidth}U);",
  "        if (physical > MAX_WITNESS)", "            return 0;", "    }"]

private structure Prefix (lines : List String) where
  body : Loop
  source_eq : [false, true].any (fun parens =>
    let expected := body.lines parens
    lines.take expected.length == expected) = true

private def imported : Prefix (cFunctionLines! "rs_verify") :=
  ⟨⟨3, 4, 1, 253, 65535, 1, 3, 5⟩, by decide +kernel⟩

private def cap : Nat := cEnumValue! "MAX_WITNESS"

private def Loop.width (b : Loop) (n : Nat) : Nat :=
  if n < b.shortLimit then b.shortWidth else if n ≤ b.mediumLast then b.mediumWidth else b.longWidth

/-- Iterate over the valid items array in increasing index order. Each addition
is reduced to size_t width. A nonempty span with a null data pointer rejects
before the loop reads any data. Only the physical counter is observed here. -/
private def measure (bits : Nat) (dataPresent : Bytes → Bool) (acc : Nat) :
    List Bytes → Option Nat
  | [] => some acc
  | item :: rest =>
    let n := item.length
    if n > cap || (n != 0 && !dataPresent item) then none else
      let next := (acc + (n + imported.body.width n) % 2^bits) % 2^bits
      if next > cap then none else measure bits dataPresent next rest

/-- Evaluate the observed prefix for the supplied C pointers and size_t ABI.
Each item length denotes its actual representable size_t value. -/
def physical (bits : Nat) (workspace verifier authenticate array : Bool)
    (dataPresent : Bytes → Bool) (items : List Bytes) : Option Nat :=
  if !workspace || !verifier || !authenticate || !array ||
      (items.length != imported.body.shortCount && items.length != imported.body.longCount) then none
  else measure bits dataPresent imported.body.start items

private def encoded (items : List Bytes) : Nat :=
  (items.map (fun v => (compact v.length).length + v.length)).sum

private theorem width_eq (n : Nat) (h : n ≤ cap) :
    imported.body.width n = (compact n).length := by
  change n ≤ 4000000 at h
  change (if n < 253 then 1 else if n ≤ 65535 then 3 else 5) = _
  simp only [compact, le, apply_ite List.length, List.length_map, List.length_range, List.length_cons]
  by_cases short : n < 253
  · simp [short]
  · by_cases medium : n < 65536
    · simp [short, medium, (show n ≤ 65535 by omega)]
    · simp [short, medium, (show ¬ n ≤ 65535 by omega), (show n < 4294967296 by omega)]

private theorem measure_eq (bits : Nat) (room : 8000005 < 2^bits)
    (dataPresent : Bytes → Bool) (acc : Nat) (items : List Bytes) (small : acc ≤ cap)
    (live : ∀ b ∈ items, b.length ≠ 0 → dataPresent b = true) :
    measure bits dataPresent acc items =
      if acc + encoded items ≤ cap then some (acc + encoded items) else none := by
  induction items generalizing acc with
  | nil => simpa [measure, encoded] using small
  | cons b rest ih =>
    have tailLive := fun v (hv : v ∈ rest) => live v (List.mem_cons_of_mem b hv)
    have total : encoded (b :: rest) = (compact b.length).length + b.length + encoded rest := rfl
    simp only [total, measure]
    by_cases big : b.length > cap
    · have full : ¬ acc + ((compact b.length).length + b.length + encoded rest) ≤ cap := by omega
      simp [big, full]
    · have available : (b.length != 0 && !dataPresent b) = false := by
        by_cases empty : b.length = 0
        · simp [empty]
        · simp [live b List.mem_cons_self empty]
      have width := width_eq b.length (by omega)
      have maxWidth : imported.body.width b.length ≤ 5 := by
        change (if _ then 1 else if _ then 3 else 5) ≤ 5
        split <;> (try split) <;> decide
      have limits : b.length ≤ 4000000 ∧ acc ≤ 4000000 := ⟨Nat.le_of_not_gt big, small⟩
      have inner : b.length + imported.body.width b.length < 2^bits := by omega
      have outer : acc + (b.length + imported.body.width b.length) < 2^bits := by omega
      simp only [big, decide_false, available, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
      rw [Nat.mod_eq_of_lt inner, Nat.mod_eq_of_lt outer, width]
      by_cases fits : acc + (b.length + (compact b.length).length) ≤ cap
      · rw [if_neg (Nat.not_lt_of_ge fits), ih _ fits tailLive]
        simp [Nat.add_assoc, Nat.add_comm]
      · have full : ¬ acc + ((compact b.length).length + b.length + encoded rest) ≤ cap := by omega
        simp [Nat.lt_of_not_ge fits, full]

/-- For either supported size_t ABI, every valid witness array has exactly
the reference physical size or is rejected at the count or byte limit.
The null pointer for a zero-length span is permitted. -/
theorem physical_eq (bits : Nat) (abi : bits = 32 ∨ bits = 64)
    (items : List Bytes) (dataPresent : Bytes → Bool)
    (live : ∀ b ∈ items, b.length ≠ 0 → dataPresent b = true) :
    physical bits true true true true dataPresent items =
      if (items.length = 3 ∨ items.length = 4) ∧ witnessSize items ≤ 4000000
      then some (witnessSize items) else none := by
  have room : 8000005 < 2^bits := by rcases abi with rfl | rfl <;> decide
  change (if _ then none else measure bits dataPresent 1 items) = _
  rw [measure_eq bits room _ _ items (by decide) live]
  by_cases count : items.length = 3 ∨ items.length = 4
  · have prefixSize : (compact items.length).length = 1 := by
      rcases count with h | h <;> rw [h] <;> decide
    have total : witnessSize items = 1 + encoded items := by simp only [witnessSize, prefixSize, encoded]
    rcases count with h | h <;> by_cases enough : 1 + encoded items ≤ 4000000 <;>
      simp [h, imported, cap, total, enough]
  · have c3 : items.length ≠ 3 := fun eq => count (.inl eq)
    have c4 : items.length ≠ 4 := fun eq => count (.inr eq)
    simp [imported, c3, c4]

end RegScript.CSource.Funding

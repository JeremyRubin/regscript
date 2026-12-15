import RegScript.CSourceFrontend
import RegScript.Model

namespace RegScript.CSource.BaseValue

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

def body : {n : Nat // (cHandlerLines! "values.c" "join") = joinLines n true ∨
    (cHandlerLines! "values.c" "join") = joinLines n false} := ⟨520, by decide +kernel⟩

def copyParts (parts : List Bytes) :=
  parts.foldl (fun acc v => if v.isEmpty then acc else acc ++ v) []

theorem copy_eq (parts : List Bytes) : copyParts parts = parts.flatten := by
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

end RegScript.CSource.BaseValue

namespace RegScript.CSource.VerifyEqual

structure Comparison where
  literal : UInt8
  width : Nat

private def Comparison.lines (b : Comparison) : List String := [
  "static _Bool verify_equal(Machine *m, Reader *r, unsigned int dst) {",
  "    uint8_t selector, length;", "    RsSpan left, right;",
  "    if (!rs_source(m, (uint8_t)dst, &left) || !rs_byte(r, &selector))", "        return 0;",
  "    if (selector == " ++ toString b.literal.toNat ++ ") {",
  "        if (!rs_byte(r, &length) || !rs_take(r, length, &right))", "            return 0;",
  "    } else if (!rs_source(m, selector, &right))", "        return 0;",
  s!"    return debit(m, units(left.len > right.len ? left.len : right.len, {b.width})) && left.len == right.len && (!left.len || !memcmp(left.data, right.data, left.len));",
  "}"]

def imported : {b : Comparison // (cHandlerLines! "values.c" "verify_equal") = b.lines} :=
  ⟨⟨255, 8⟩, by decide +kernel⟩

def equalBytes (a b : Bytes) : Bool :=
  a.length == b.length && (a.isEmpty || a.take a.length == b.take a.length)

theorem equalBytes_eq (a b : Bytes) : equalBytes a b = (a == b) := by
  apply Bool.eq_iff_iff.mpr
  simp only [equalBytes, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.take_length, List.isEmpty_iff]
  constructor
  · rintro ⟨n, h | h⟩
    · subst a; cases b <;> simp_all
    · rwa [n, List.take_length] at h
  · rintro rfl
    simp

end RegScript.CSource.VerifyEqual

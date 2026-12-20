import RegScript.CSourceFrontend
import RegScript.Model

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

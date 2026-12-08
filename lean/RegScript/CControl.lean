import RegScript.ControlRefinement

namespace RegScript.VM.CControl

@[export regscript_branch_choice]
def choice (size : UInt16) (first : UInt8) : UInt8 :=
  if size == 0 then 0 else if size == 1 && first == 1 then 1 else 2

theorem branch_step (ctx : Context) (f : ExecFrame) (st paid : Machine)
    (sel : UInt8) (yes no : List Wire.Instr) (bytes : Bytes) (size : UInt16)
    (debit : st.debit 1 = some paid) (source : paid.source f.ordinals.head? sel = some bytes)
    (len : size.toNat = bytes.length) :
    execInstr ctx f (.branch sel yes no) st =
      match choice size (bytes.headD 0) with
      | 0 => execCode ctx f no paid
      | 1 => execCode ctx f yes paid
      | _ => none := by
  cases bytes with
  | nil =>
    have : size = 0 := UInt16.toNat_inj.mp len
    simp [execInstr, debit, source, choice, this]
  | cons x xs =>
    cases xs with
    | nil =>
      have : size = 1 := UInt16.toNat_inj.mp len
      by_cases h : x = 1 <;> simp [execInstr, debit, source, choice, this, h]
    | cons y ys =>
      have h0 : size ≠ 0 := by intro h; simp [h] at len
      have h1 : size ≠ 1 := by intro h; simp [h] at len
      simp [execInstr, debit, source, choice, h0, h1]

@[export regscript_repeat_charge]
def repeatCharge (count len : UInt8) : UInt16 :=
  if count < 2 || len == 0 then 65535 else (len.toUInt16 + 7) / 8

theorem charge_correct (count len : UInt8) :
    (repeatCharge count len).toNat =
      if 2 ≤ count.toNat ∧ 0 < len.toNat then units len.toNat else 65535 := by
  have bound := len.toNat_lt
  have add : len.toNat + 7 < 2^16 := by omega
  by_cases c : count < 2 <;> by_cases e : len = 0 <;>
    simp [repeatCharge, c, e, units, UInt16.toNat_add, Nat.mod_eq_of_lt add] <;>
    have hc := count.toNat_lt <;> simp [UInt8.lt_iff_toNat_lt] at c <;>
    simp [← UInt8.toNat_inj] at e <;> omega

@[export regscript_next_ordinal]
def nextOrdinal (count current : UInt8) : UInt16 :=
  let n := current.toUInt16 + 1
  if n < count.toUInt16 then n else 256

theorem next_correct (count current : UInt8) :
    (List.range count.toNat)[current.toNat + 1]? =
      if nextOrdinal count current = 256 then none else some (nextOrdinal count current).toNat := by
  have bound := current.toNat_lt
  have add : (current.toUInt16 + 1).toNat = current.toNat + 1 := by
    simp [UInt16.toNat_add, Nat.mod_eq_of_lt (show current.toNat + 1 < 2^16 by omega)]
  have cmp : current.toUInt16 + 1 < count.toUInt16 ↔ current.toNat + 1 < count.toNat := by
    rw [UInt16.lt_iff_toNat_lt, add]; rfl
  by_cases h : current.toNat + 1 < count.toNat
  · have ne : current.toUInt16 + 1 ≠ 256 := by
      have := count.toNat_lt
      intro eq
      rw [eq] at add
      change 256 = _ at add
      omega
    rw [List.getElem?_eq_getElem (by simpa using h)]
    simp [nextOrdinal, cmp, h, ne, add]
  · rw [List.getElem?_eq_none (by simpa using Nat.le_of_not_gt h)]
    simp [nextOrdinal, cmp, h]

end RegScript.VM.CControl

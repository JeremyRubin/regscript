import RegScript.Execute

namespace RegScript.VM.CPolicyStack
open PolicyNumber

@[export regscript_policy_stack_cost]
def cost (len index : UInt16) (remove : Bool) : UInt32 :=
  (len.toUInt32 + 7) / 8 + (if remove then index.toUInt32 else 0)

theorem cost_eq (len index : UInt16) (remove : Bool) :
    (cost len index remove).toNat = units len.toNat + (if remove then index.toNat else 0) := by
  have hl := len.toNat_lt
  have hi := index.toNat_lt
  cases remove <;> simp [cost, units, UInt32.toNat_add, UInt32.toNat_div,
    UInt16.toNat_toUInt32] <;> omega

@[export regscript_policy_stack_old_index]
def oldIndex (i j : UInt16) : UInt32 := j.toUInt32 + (if j < i then 0 else 1)

theorem take_lookup (stack : List Bytes) (i j : UInt16) :
    (stack.eraseIdx i.toNat)[j.toNat]? = stack[(oldIndex i j).toNat]? := by
  rw [List.getElem?_eraseIdx]
  have hj := j.toNat_lt
  by_cases h : j.toNat < i.toNat
  · have h' := UInt16.lt_iff_toNat_lt.mpr h
    simp [oldIndex, h, h']
  · have h' : ¬j < i := fun h' => h (UInt16.lt_iff_toNat_lt.mp h')
    simp [oldIndex, h, h', UInt32.toNat_add]
    congr 1
    omega

theorem peek_take_policy (take : Bool) (ctx : Context) (frame : ExecFrame) (offset dst : Nat)
    (sel : UInt8) (st : Machine) :
    policy ctx frame offset dst [if take then 0x18 else 0x17,sel] st = (do
      let idx ← int64 (← st.source frame.ordinals.head? sel)
      guard (0 ≤ idx)
      let i := idx.toNat
      let item ← st.stack[i]?
      let paid ← st.debit (units item.length + if take then i else 0)
      let next := if take then { paid with stack := paid.stack.eraseIdx i } else paid
      next.write dst item) := by cases take <;> rfl

theorem toalt_policy (ctx : Context) (frame : ExecFrame) (offset : Nat) (sel : UInt8)
    (st : Machine) : policy ctx frame offset 0 [0x19,sel] st = (do
      let v ← st.source frame.ordinals.head? sel
      guard (st.stack.length + st.alt.length < 1000)
      let paid ← st.debit (units v.length)
      return { paid with alt := v :: paid.alt }) := by simp [policy]

theorem fromalt_policy (ctx : Context) (frame : ExecFrame) (offset dst : Nat)
    (st : Machine) : policy ctx frame offset dst [0x1a] st = (do
      let v :: rest := st.alt | none
      let paid ← st.debit (units v.length)
      ({ paid with alt := rest }).write dst v) := by rfl

end RegScript.VM.CPolicyStack

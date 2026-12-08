import RegScript.Policy
import RegScript.WalkerAtom
import RegScript.WireLayout

namespace RegScript.Walker
open VM

private def selectAt (wire : Bytes) (ords : List Nat) (offset : Nat)
    (st : Machine) : Option Machine := do
  let paid ← st.debit (units wire.length)
  let index ← siteAt wire ords offset
  guard (index < 0xffffffff)
  return { paid with site := index }

private theorem selectAt_eq (wire : Bytes) (code : List Wire.Instr)
    (h : Wire.scan wire = .program code) (ords : List Nat) (offset : Nat) (st : Machine) :
    selectAt wire ords offset st = selectHere ⟨code, wire.length, ords⟩ offset st := by
  simp only [selectAt, selectHere, siteAt_correct wire code h]

/-- Only HERE and SAVE consult the original program in the policy evaluator. -/
private theorem policy_other (ctx : Context) (wire : Bytes) (code : List Wire.Instr)
    (ords : List Nat) (offset dst : Nat) (args : Bytes) (st : Machine)
    (here : args ≠ [0x1b, 0xff]) (save : ∀ r, args ≠ [0x1b, 0xfe, r]) :
    policy ctx ⟨[], 0, ords⟩ offset dst args st =
      policy ctx ⟨code, wire.length, ords⟩ offset dst args st := by
  unfold policy
  split <;> first | rfl | contradiction | exact False.elim (save _ rfl)

/-- An ordinary instruction uses the supplied selector only for HERE and SAVE. -/
def stepWithSite (select : Machine → Option Machine) (ctx : Context) (ords : List Nat)
    (offset : Nat) (header : UInt8)
    (args : Bytes) (st : Machine) : Option Machine :=
  let dst := header.toNat % 16
  if header.toNat / 16 = 11 then
    match args with
    | [0x1b, 0xff] => do
      guard (dst == 0)
      select st
    | [0x1b, 0xfe, r] => do
      guard (dst == 0 && r.toNat < 15)
      let selected ← select st
      selected.write r.toNat (bigEndian selected.site 4)
    | _ => policy ctx ⟨[], 0, ords⟩ offset dst args st
  else atom ctx ords.head? header args st

/-- Execute one framed instruction after its dispatch debit. The byte walker
uses its script-wide layout query at the current offset and active ordinals. -/
def step (ctx : Context) (wire : Bytes) (ords : List Nat) (offset : Nat) (header : UInt8)
    (args : Bytes) (st : Machine) : Option Machine :=
  stepWithSite (selectAt wire ords offset) ctx ords offset header args st

theorem stepWithSite_eq (ctx : Context) (wire : Bytes) (code : List Wire.Instr)
    (ords : List Nat) (offset : Nat) (header : UInt8) (args : Bytes) (st : Machine)
    (select : Machine → Option Machine)
    (agree : select = selectHere ⟨code,wire.length,ords⟩ offset) :
    stepWithSite select ctx ords offset header args st =
      if header.toNat / 16 = 11 then
        policy ctx ⟨code, wire.length, ords⟩ offset (header.toNat % 16) args st
      else base ctx ords.head? header args st := by
  unfold stepWithSite
  rw [agree]
  by_cases pol : header.toNat / 16 = 11
  · simp only [pol, if_true]
    split
    · rfl
    · rfl
    · apply policy_other <;> assumption
  · simp only [pol, if_false, atom_eq]

theorem step_eq (ctx : Context) (wire : Bytes) (code : List Wire.Instr)
    (h : Wire.scan wire = .program code) (ords : List Nat) (offset : Nat) (header : UInt8)
    (args : Bytes) (st : Machine) :
    step ctx wire ords offset header args st =
      if header.toNat / 16 = 11 then
        policy ctx ⟨code, wire.length, ords⟩ offset (header.toNat % 16) args st
      else base ctx ords.head? header args st :=
  stepWithSite_eq ctx wire code ords offset header args st _ (funext (selectAt_eq wire code h ords offset))

end RegScript.Walker

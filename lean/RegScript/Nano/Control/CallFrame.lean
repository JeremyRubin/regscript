import RegScript.Nano.Encoding.Uleb
import RegScript.Nano.Program.ScheduleToken
import RegScript.ReleaseControl

namespace RegScript.NanoBase.CallFrame
open ScheduleToken

/-- Compare a zero-extended byte with the directory count. Counts at or
above 256 admit every byte and have the same nine-bit representation. -/
private def numberPin (i : Fin 9) : Fin 19 := ⟨i.val,by omega⟩
private def countPin (i : Fin 9) : Fin 19 := ⟨9+i.val,by omega⟩

def body : Body 19 :=
  .branch 18 .reject (compare numberPin countPin .skip .reject 9 (Nat.le_refl _))

def inputFrame (count : Nat) (forbidden : Bool) (id : UInt8) : Frame 19 := fun j =>
  if j.val < 9 then id.toNat.testBit j.val
  else if j.val < 18 then (min count 256).testBit (j.val-9)
  else forbidden

theorem body_eq (count : Nat) (forbidden : Bool) (id : UInt8) :
    run body (inputFrame count forbidden id) =
      if !forbidden ∧ id.toNat < count then some (inputFrame count forbidden id) else none := by
  let f := inputFrame count forbidden id
  have lhs : ∀ i, f (numberPin i) = id.toNat.testBit i.val := by
    intro i
    simp [f,inputFrame,numberPin,i.isLt]
  have rhs : ∀ i, f (countPin i) = (min count 256).testBit i.val := by
    intro i
    simp [f,inputFrame,countPin,show ¬9+i.val < 9 by omega,show 9+i.val < 18 by omega]
  have small := id.toNat_lt
  have bound : id.toNat % 2^9 < min count 256 % 2^9 ↔ id.toNat < count := by omega
  have flag : inputFrame count forbidden id 18 = forbidden := rfl
  rw [body,run,flag]
  unfold f at lhs rhs
  cases forbidden
  · rw [if_neg (by decide),compare_eq _ _ _ _ _ _ _ _ _ lhs rhs]
    simp [bound,run]
  · rfl

/-- The directory lookup consumes the complete record, including all
arguments, before testing the target against the enclosing body start. -/
def read (d : ReleaseControl.Directory) (definition : Option Nat) (restore : Bool)
    (bs : List UInt8) : Option ReleaseControl.Frame := do
  let (call, rest) ← ReleaseBatch.record (ReleaseControl.arities d) d.cursorBanks.length bs Uleb.u32
  let _ ← run body (inputFrame d.routines.length (restore && definition.isSome) call.id.toUInt8)
  if ReleaseControl.callMarker d definition call.id then return .ordinary .success
  let mask ← d.returns[call.id]?
  return .special (.call ⟨call, d.cursorBanks, if restore then some mask else none⟩) rest

theorem read_eq (d : ReleaseControl.Directory) (definition : Option Nat) (restore : Bool)
    (bs : List UInt8) :
    read d definition restore bs = ReleaseControl.directFrame d definition restore bs := by
  simp only [read, Uleb.u32_eq, ReleaseControl.directFrame, bind]
  cases record : ReleaseBatch.record (ReleaseControl.arities d) d.cursorBanks.length bs with
  | none => cases restore <;> cases definition <;> rfl
  | some pair =>
    obtain ⟨call, rest⟩ := pair
    have bound : call.id < 256 := by
      cases bs with
      | nil => contradiction
      | cons id bs =>
        simp only [ReleaseBatch.record, bind, Option.bind_eq_some_iff, Prod.exists, pure,
          Option.some.injEq, Prod.mk.injEq] at record
        obtain ⟨_,_,_,_,_,rfl,rfl⟩ := record
        exact id.toNat_lt
    cases restore <;> cases definition <;>
      by_cases active : call.id < d.routines.length <;>
      simp [body_eq, Nat.mod_eq_of_lt bound, guard, active, failure]

#guard (run body (inputFrame 129 false 128)).isSome
#guard (run body (inputFrame 128 false 128)).isNone
#guard (run body (inputFrame 1 true 0)).isNone

end RegScript.NanoBase.CallFrame

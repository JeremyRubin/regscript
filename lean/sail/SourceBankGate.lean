import SourceBankSelect

/-! Both bank paths check the unsigned bank id before the
  first descriptor load. Only the loop path still needs the machine pointer. -/
namespace RegScript.RV64.SailProof.SourceOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {domain : Nat → Prop} {v w t u : Registers} {s : Cpu} {m a : RAM}
  {text bytes : List Nat} {pc source fuel addr p len pool : Nat}
  {sel : UInt8} {bs : List UInt8}
variable {workspace index width dirty shadow : Nat}
variable {id mode count age first capacity stride lengths arena forward offset : Nat}
  {ord : Option Nat} {bank : ReleaseMachine.Bank} {st : ReleaseMachine.State}
variable {banks : List ReleaseMachine.Bank} {b : ReleaseDirectory.Bank}
  {row i : Nat}
variable {loop : Bool}

def Indexed (text : List Nat) (domain : Nat → Prop) (s : Cpu) (v : Registers)
    (m : RAM) (pool : Nat) (sel : UInt8) (source : Nat) (loop : Bool) :=
  ∃ fuel w, Preserved v w ∧ (loop = true → w 10 = v 10) ∧ w 12 = bankId sel ∧
    w (if loop then 11 else 10) = pool ∧ w 13 = v 12 ∧ w 15 = bankMode sel ∧
    Link.AtPC text domain s fuel (source + if loop then 122 else 87) w m

private theorem countStep (code : BankCode (loadLinked text 0) source) (image : Link.Image text)
    (start : Link.AtPC text domain s fuel (source + if loop then 119 else 84) w m)
    (fields : BankFields v w sel) (abi : Args v pc sel)
    (ptr : Mapped domain 8 (v 10+344)) (read : readLE m 8 (v 10+344) = pool)
    (memory : Banks domain m v pool lengths arena banks) :
    Link.AtPC text domain s (fuel+3)
      (if bankId sel ≥ banks.length then source+158 else source + if loop then 122 else 87)
      (put (put w (if loop then 11 else 10) pool) (if loop then 14 else 11) banks.length) m := by
  have := memory.room
  have := memory.bound
  have signed : rv.signed 32 banks.length = banks.length := if_pos (by omega)
  have addr : rv.plus (w 10) 344 = v 10+344 := by
    rw [fields.machine]
    exact Nat.mod_eq_of_lt (by have := abi.machine; omega)
  have len : rv.plus pool 1540 = pool+1540 := Nat.mod_eq_of_lt (by omega)
  have mapped : Mapped domain 4 (pool+1540) := fun k a b => memory.mapped k (by omega) (by omega)
  apply start.then_segment image (by decide)
  cases loop <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · rw [code.count, addr]
    refine Link.Reaches.load ptr read ?_
    rw [len]
    refine Link.Reaches.load mapped memory.count ?_
    dsimp only
    rw [signed]
    change Link.Reaches _ (if w 12 ≥ banks.length then _ else _) _ _
    rw [fields.id]
    split <;> exact Link.Reaches.tail _ _ _ _
  rw [code.banks, addr]
  refine Link.Reaches.load ptr read ?_
  rw [len]
  refine Link.Reaches.load mapped memory.count ?_
  dsimp only
  rw [signed]
  change Link.Reaches _ (if w 12 ≥ banks.length then _ else _) _ _
  rw [fields.id]
  split <;> exact Link.Reaches.tail _ _ _ _

theorem BankCode.checkId (code : BankCode (loadLinked text 0) source)
    (common : Code (loadLinked text 0) source) (image : Link.Image text)
    (hit : BankAt text domain s v m pool sel (source + if loop then 119 else 84))
    (abi : Args v pc sel) (memory : Banks domain m v pool lengths arena banks) :
    if bankId sel < banks.length then Indexed text domain s v m pool sel source loop
    else Reads text domain s v pc m none := by
  obtain ⟨_, w, fields, ptr, read, entry⟩ := hit
  have step := countStep (loop := loop) code image entry fields abi ptr read memory
  have saved : Preserved v (put (put w (if loop then 11 else 10) pool) (if loop then 14 else 11) banks.length) := by
    cases loop <;> exact (fields.saved.trans (.put_reg _ _ _ rfl)).trans (.put_reg _ _ _ rfl)
  split
  · rw [if_neg (by omega)] at step
    refine ⟨_, _, saved, ?_, ?_, ?_, ?_, ?_, step⟩
    · rintro rfl
      exact fields.machine
    · cases loop <;> exact fields.id
    · cases loop <;> rfl
    · cases loop <;> exact fields.dest
    cases loop <;> exact fields.mode
  rw [if_pos (by omega)] at step
  exact common.missing image step abi saved

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.SourceOp

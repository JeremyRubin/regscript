import SourceBankMemory

/-! Extract the bank and mode and branch to the fixed or
  ordinal path. The selector byte bounds the bank number to eight choices. -/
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

structure BankFields (v w : Registers) (sel : UInt8) : Prop where
  saved : Preserved v w
  machine : w 10 = v 10
  id : w 12 = bankId sel
  dest : w 13 = v 12
  mode : w 15 = bankMode sel

def BankAt (text : List Nat) (domain : Nat → Prop) (s : Cpu) (v : Registers)
    (m : RAM) (pool : Nat) (sel : UInt8) (addr : Nat) :=
  ∃ fuel w, BankFields v w sel ∧ Mapped domain 8 (v 10+344) ∧
    readLE m 8 (v 10+344) = pool ∧ Link.AtPC text domain s fuel addr w m

private theorem extract (op : Alu) (w : Registers) :
    let t := bankRegs op w
    t 12 = op.shift (op.plus (w 11) (2^64-64)) 3 ∧ t 15 = op.mask (w 11) 7 :=
  ⟨rfl, rfl⟩

private theorem parts (fields : Fields v w sel) (lo : 64 ≤ sel.toNat) (hi : sel.toNat < 128) :
    BankFields v (bankRegs rv w) sel := by
  obtain ⟨id, mode⟩ := extract rv w
  rw [fields.selector] at id mode
  have bits : rv.shift (rv.plus sel.toNat (2^64-64)) 3 = bankId sel := by
    simp only [rv, srlw, add, Nat.shiftRight_eq_div_pow, show 3 % 32 = 3 from rfl, sx, bankId]
    split <;> omega
  have low : rv.mask sel.toNat 7 = bankMode sel := Nat.and_two_pow_sub_one_eq_mod _ 3
  refine ⟨?_, fields.machine, id.trans bits, fields.dest, mode.trans low⟩
  unfold bankRegs
  iterate 4 refine Preserved.trans ?_ (.put_reg _ _ _ rfl)
  exact fields.saved

theorem BankCode.select (code : BankCode (loadLinked text 0) source) (image : Link.Image text)
    (hit : Selected text domain s v m sel (source+79)) (abi : Args v pc sel)
    (data : Inputs domain v m ord) (memory : Banks domain m v pool lengths arena banks)
    (lo : 64 ≤ sel.toNat) (hi : sel.toNat < 128) :
    BankAt text domain s v m pool sel
      (if bankMode sel ≤ 5 then source+84 else source+117) := by
  obtain ⟨fuel, w, fields, start⟩ := hit
  have := abi.machine
  have mapped : Mapped domain 8 (v 10+344) := fun k a b => data.machine k (by omega) (by omega)
  have splitFields := parts fields lo hi
  have step := code.mode rv w
  dsimp only at step
  rw [splitFields.mode, show bankRegs rv w 11 = 5 from rfl] at step
  split
  · rw [if_neg (by omega)] at step
    exact ⟨_, _, splitFields, mapped, memory.pointer, start.then_tail image (by decide) step⟩
  rw [if_pos (by omega)] at step
  exact ⟨_, _, splitFields, mapped, memory.pointer, start.then_tail image (by decide) step⟩

theorem BankFields.put11 (fields : BankFields v w sel) (n : Nat) :
    BankFields v (put w 11 n) sel :=
  ⟨fields.saved.trans (.put_reg _ _ _ rfl), fields.machine, fields.id, fields.dest, fields.mode⟩

theorem BankCode.checkActive (code : BankCode (loadLinked text 0) source)
    (common : Code (loadLinked text 0) source) (image : Link.Image text)
    (hit : BankAt text domain s v m pool sel (source+117))
    (abi : Args v pc sel) (data : Inputs domain v m ord) :
    if ord = none then Reads text domain s v pc m none
    else BankAt text domain s v m pool sel (source+119) := by
  obtain ⟨fuel, w, fields, mapped, pointer, start⟩ := hit
  let flag := readLE m 1 (v 10+65)
  have := abi.machine
  have next : Link.AtPC text domain s (fuel+2)
      (if ord = none then source+158 else source+119) (put w 11 flag) m := by
    apply start.then_segment image (by decide)
    rw [code.active, fields.machine,
      show rv.plus (v 10) 65 = v 10+65 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun k a b => data.machine k (by omega) (by omega))
      (rfl : readLE m 1 (v 10+65) = flag) ?_
    split <;> rename_i test
    · rw [if_pos (data.active.mp test)]
      exact Link.Reaches.tail _ _ _ _
    rw [if_neg (mt data.active.mpr test)]
    exact Link.Reaches.tail _ _ _ _
  split <;> rename_i test
  · rw [if_pos test] at next
    exact common.missing image next abi (fields.put11 _).saved
  rw [if_neg test] at next
  exact ⟨_, _, fields.put11 _, mapped, pointer, next⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.SourceOp

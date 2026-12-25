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

structure BankFields (v w : Registers) (pool : Nat) (sel : UInt8) : Prop where
  saved : Preserved v w
  machine : w 10 = v 10
  id : w 11 = bankId sel
  base : w 12 = pool
  dest : w 13 = v 12
  mode : w 15 = bankMode sel

def BankAt (text : List Nat) (domain : Nat → Prop) (s : Cpu) (v : Registers)
    (m : RAM) (pool : Nat) (sel : UInt8) (addr : Nat) :=
  ∃ fuel w, BankFields v w pool sel ∧ Link.AtPC text domain s fuel addr w m

private theorem extract (op : Alu) (w : Registers) (pool : Nat) :
    let t := bankRegs op (put w 12 pool)
    t 11 = op.shift (op.plus (w 11) (2^64-64)) 3 ∧ t 15 = op.mask (w 11) 7 :=
  ⟨rfl, rfl⟩

private theorem parts (fields : Fields v w sel) (lo : 64 ≤ sel.toNat) (hi : sel.toNat < 128) :
    BankFields v (bankRegs rv (put w 12 pool)) pool sel := by
  obtain ⟨id, mode⟩ := extract rv w pool
  rw [fields.selector] at id mode
  have bits : rv.shift (rv.plus sel.toNat (2^64-64)) 3 = bankId sel := by
    simp only [rv, srlw, add, Nat.shiftRight_eq_div_pow, show 3 % 32 = 3 from rfl, sx, bankId]
    split <;> omega
  have low : rv.mask sel.toNat 7 = bankMode sel := Nat.and_two_pow_sub_one_eq_mod _ 3
  refine ⟨?_, fields.machine, id.trans bits, rfl, fields.dest, mode.trans low⟩
  unfold bankRegs
  iterate 4 refine Preserved.trans ?_ (.put_reg _ _ _ rfl)
  exact (fields.put12 _).saved

theorem BankCode.select (code : BankCode (loadLinked text 0) source) (image : Link.Image text)
    (hit : Selected text domain s v m sel (source+74)) (abi : Args v pc sel)
    (data : Inputs domain v m ord) (memory : Banks domain m v pool lengths arena banks)
    (lo : 64 ≤ sel.toNat) (hi : sel.toNat < 128) :
    BankAt text domain s v m pool sel
      (if bankMode sel ≤ 5 then source+81 else source+120) := by
  obtain ⟨fuel, w, fields, start⟩ := hit
  have := abi.machine
  have ptr : Link.AtPC text domain s (fuel+2) (source+76) (put w 12 pool) m := by
    apply start.then_segment image (by decide)
    rw [code.pool, fields.machine,
      show rv.plus (v 10) 352 = v 10+352 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun k a b => data.machine k (by omega) (by omega)) memory.pointer ?_
    rw [if_neg (show pool ≠ 0 by rw [← memory.pointer]; exact data.deque)]
    exact Link.Reaches.tail _ _ _ _
  have splitFields := parts (pool := pool) fields lo hi
  have step := code.mode rv (put w 12 pool)
  dsimp only at step
  rw [splitFields.mode, show bankRegs rv (put w 12 pool) 16 = 5 from rfl] at step
  split
  · rw [if_neg (by omega)] at step
    exact ⟨_, _, splitFields, ptr.then_tail image (by decide) step⟩
  rw [if_pos (by omega)] at step
  exact ⟨_, _, splitFields, ptr.then_tail image (by decide) step⟩

theorem BankFields.put14 (fields : BankFields v w pool sel) (n : Nat) :
    BankFields v (put w 14 n) pool sel :=
  ⟨fields.saved.trans (.put_reg _ _ _ rfl), fields.machine, fields.id, fields.base,
    fields.dest, fields.mode⟩

theorem BankCode.checkActive (code : BankCode (loadLinked text 0) source)
    (common : Code (loadLinked text 0) source) (image : Link.Image text)
    (hit : BankAt text domain s v m pool sel (source+120))
    (abi : Args v pc sel) (data : Inputs domain v m ord) :
    if ord = none then Reads text domain s v pc m none
    else BankAt text domain s v m pool sel (source+122) := by
  obtain ⟨fuel, w, fields, start⟩ := hit
  let flag := readLE m 1 (v 10+73)
  have := abi.machine
  have next : Link.AtPC text domain s (fuel+2)
      (if ord = none then source+141 else source+122) (put w 14 flag) m := by
    apply start.then_segment image (by decide)
    rw [code.active, fields.machine,
      show rv.plus (v 10) 73 = v 10+73 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun k a b => data.machine k (by omega) (by omega))
      (rfl : readLE m 1 (v 10+73) = flag) ?_
    split <;> rename_i test
    · rw [if_pos (data.active.mp test)]
      exact Link.Reaches.tail _ _ _ _
    rw [if_neg (mt data.active.mpr test)]
    exact Link.Reaches.tail _ _ _ _
  split <;> rename_i test
  · rw [if_pos test] at next
    exact common.missing image next abi (fields.put14 _).saved
  rw [if_neg test] at next
  exact ⟨_, _, fields.put14 _, next⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.SourceOp

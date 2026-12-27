import WalkPacked

/-! After the marker test, both execution modes use the same dispatch. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def AtHandler (text : List Nat) (domain : Nat → Prop) (s : Cpu) (start pc : Nat)
    (v w : Registers) (m : RAM) (offset : Nat) :=
  ∃ cost t, Stable w t ∧ Frame domain v pc t m ∧ Link.AtPC text domain s cost (start+offset) t m

variable {domain : Nat → Prop} {v w t : Registers} {pc p len start d fuel addr : Nat}
  {m a : RAM} {s : Cpu} {text bytes : List Nat} {work : CSource.Charge.Work} {calls : UInt32}
  {b : UInt8} {bs : List UInt8}

abbrev Pending (b : UInt8) := handler b ≠ 440

theorem Headers.scan (code : Headers text bytes addr start) (entry : Ready s v (ptr start))
    (ram : Covers s m domain) (h : Caller domain v pc p len)
    (input : OperandReader (v 12) p len m (b::bs))
    (scan : v 11 ≠ 0) (normal : Pending b)
    (table : Link.Rodata domain addr bytes m ∧ Protected v) :
    AtHandler text domain s start pc v (fetched v p len b bs)
      (consumed v len b bs m) (handler b) := by
  have result := code.scanHeader entry ram h input scan table.1 table.2
  rw [Routed, if_neg normal] at result
  exact result

open CSource.Charge

theorem Headers.execute (code : Headers text bytes addr start) (entry : Ready s v (ptr start))
    (ram : Covers s m domain) (h : Caller domain v pc p len)
    (input : OperandReader (v 12) p len m (b::bs))
    (exec : v 11 = 0) (normal : Pending b)
    (meter : Meter domain v (consumed v len b bs m) work calls)
    (nz : work.remaining.toNat ≠ 0) (sep : SeparateMeter v)
    (table : Link.Rodata domain addr bytes m ∧ Protected v) :
    debit 1 work = some (true, Batch.unitCost work) ∧
    AtHandler text domain s start pc v (fetched v p len b bs)
      (Batch.update v (consumed v len b bs m) (Batch.unitCost work) (calls+1)) (handler b) := by
  have result := code.executeHeader entry ram h input exec meter
    (fun _ => ⟨table.1, table.2, sep⟩)
  rw [Executed, if_neg nz, Routed, if_neg normal] at result
  exact result

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch

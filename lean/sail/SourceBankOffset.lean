import SourceBankGate

/-! Both paths use the same two pointers and the same
  complemented age, with different register assignments. -/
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

structure Descriptor (loop : Bool) (v w : Registers) (pool row : Nat) : Prop where
  saved : Preserved v w
  base : w (if loop then 11 else 10) = pool
  dest : w 13 = v 12
  descriptor : w 12 = row

def AgeAt (text : List Nat) (domain : Nat → Prop) (s : Cpu) (v : Registers)
    (m : RAM) (pool row source count age : Nat) (loop : Bool) :=
  ∃ fuel w, Descriptor loop v w pool row ∧ w (if loop then 14 else 11) = count ∧
    w (if loop then 10 else 15) = age ∧
    Link.AtPC text domain s fuel (source + if loop then 134 else 93) w m

private def offsetRegs (op : Alu) (w : Registers) (loop : Bool) (lengths arena : Nat) :=
  let i := op.xor (w (if loop then 10 else 15)) (2^64-1)
  let t := put w (if loop then 10 else 15) i
  let u := put (put t (if loop then 15 else 14) lengths) (if loop then 11 else 16) arena
  put u (if loop then 14 else 11) (op.plus (w (if loop then 14 else 11)) i)

private theorem offsetStep (code : BankCode (loadLinked text 0) source)
    (op : Alu) (w : Registers) (loop : Bool) :
    runSegment (loadLinked text 0) op 4
      (source + if loop then 134 else 93) w =
    .read 8 (op.plus (w (if loop then 11 else 10)) 1560) fun lengths =>
    .read 8 (op.plus (w (if loop then 11 else 10)) 1584) fun arena =>
      .tail (address (source+rowStart loop)) (offsetRegs op w loop lengths arena) := by
  cases loop
  · exact code.offset op w
  exact code.forward op w

theorem BankCode.toSlot (code : BankCode (loadLinked text 0) source) (image : Link.Image text)
    (hit : AgeAt text domain s v m pool row source count age loop)
    (memory : Banks domain m v pool lengths arena banks) (small : count ≤ 520000) (live : age < count) :
    ReadySlot text domain s v m source row arena lengths (count-1-age) := by
  obtain ⟨fuel, w, fields, n, i, entry⟩ := hit
  have := memory.room
  let t := offsetRegs rv w loop lengths arena
  have saved : Preserved v t := by
    unfold t offsetRegs
    cases loop <;> (iterate 4 refine Preserved.trans ?_ (.put_reg _ _ _ rfl)
                    exact fields.saved)
  have pos (op : Alu) : offsetRegs op w loop lengths arena (if loop then 14 else 11) =
      op.plus (w (if loop then 14 else 11))
        (op.xor (w (if loop then 10 else 15)) (2^64-1)) := by cases loop <;> rfl
  have index : t (if loop then 14 else 11) = count-1-age := by
    rw [show t (if loop then 14 else 11) = _ from pos rv, n, i, newest small live]
  refine ⟨loop, fuel+4, t, ⟨saved, index, ?_, ?_, ?_, ?_⟩, ?_⟩
  · cases loop <;> rfl
  · cases loop <;> exact fields.dest
  · cases loop <;> exact fields.descriptor
  · cases loop <;> rfl
  apply entry.then_segment image (by decide)
  rw [offsetStep code, fields.base,
    show rv.plus pool 1560 = pool+1560 from Nat.mod_eq_of_lt (by omega),
    show rv.plus pool 1584 = pool+1584 from Nat.mod_eq_of_lt (by omega)]
  exact Link.Reaches.load (fun k a b => memory.mapped k (by omega) (by omega)) memory.table
    (Link.Reaches.load (fun k a b => memory.mapped k (by omega) (by omega)) memory.base
      (Link.Reaches.tail _ _ _ _))

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.SourceOp

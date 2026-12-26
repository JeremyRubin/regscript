import SourceBankOffset

/-! Compare the live loop ordinal to the current element count
  before computing either direction of the bank traversal. -/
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

def OrdinalAt (text : List Nat) (domain : Nat → Prop) (s : Cpu) (v : Registers)
    (m : RAM) (pool row source count i mode : Nat) :=
  ∃ fuel w, Descriptor true v w pool row ∧ w 10 = i ∧ w 14 = count ∧ w 15 = mode ∧
    Link.AtPC text domain s fuel (source+129) w m

private theorem loopDescriptor (id : w 12 = bankId sel) (base : w 11 = pool)
    (hi : sel.toNat < 128) (room : pool+1592 ≤ 2^64) :
    loopRow rv w 12 = pool+24 * bankId sel := by
  have formula (op : Alu) : loopRow op w 12 =
    op.plus (w 11) (op.minus (op.left (w 12) 5) (op.left (w 12) 3)) := rfl
  rw [formula, id, base, rowOffset (by unfold bankId; omega) room]

private theorem held (op : Alu) (w : Registers) (count i : Nat) :
    let t := put (put (loopRow op w) 14 count) 10 i
    Preserved w t ∧ t 11 = w 11 ∧ t 13 = w 13 ∧ t 12 = loopRow op w 12 ∧ t 15 = w 15 ∧
      t 10 = i ∧ t 14 = count := by
  refine ⟨?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  unfold loopRow
  iterate 5 refine Preserved.trans ?_ (.put_reg _ _ _ rfl)
  exact .put_reg _ _ _ rfl

theorem BankCode.checkLoop (code : BankCode (loadLinked text 0) source)
    (common : Code (loadLinked text 0) source) (image : Link.Image text)
    (hit : Indexed text domain s v m pool sel source true) (abi : Args v pc sel)
    (input : Inputs domain v m (some i)) (hi : sel.toNat < 128)
    (data : Row domain m (pool+24 * bankId sel) arena b first count)
    (room : pool+1592 ≤ 2^64) :
    if i < count then
      OrdinalAt text domain s v m pool (pool+24 * bankId sel) source count i (bankMode sel)
    else Reads text domain s v pc m none := by
  obtain ⟨fuel, w, saved, machine, id, base, dest, mode, entry⟩ := hit
  let t := put (put (loopRow rv w) 14 count) 10 i
  obtain ⟨same, p, out, desc, kind, ord, n⟩ := held rv w count i
  have kept := saved.trans same
  have row := loopDescriptor id base hi room
  have fields : Descriptor true v t pool (pool+24 * bankId sel) :=
    ⟨kept, p.trans base, out.trans dest, desc.trans row⟩
  have signed : rv.signed 32 count = count := if_pos (by have := data.countBound; omega)
  have next : Link.AtPC text domain s (fuel+7)
      (if i < count then source+129 else source+158) t m := by
    change Link.AtPC text domain s fuel (source+122) w m at entry
    apply entry.then_segment image (by decide)
    rw [code.loop]
    dsimp only
    rw [row, show rv.plus (pool+24 * bankId sel) 12 = pool+24 * bankId sel+12 from
      Nat.mod_eq_of_lt (by have := data.room; omega),
      show loopRow rv w 10 = v 10 from machine rfl,
      show rv.plus (v 10) 64 = v 10+64 from Nat.mod_eq_of_lt (by have := abi.machine; omega)]
    refine Link.Reaches.load (fun k a b => data.mapped k (by omega) (by omega)) data.countEq ?_
    refine Link.Reaches.load (fun k a b => input.machine k (by omega) (by omega)) (input.ordinal i rfl) ?_
    rw [signed]
    change Link.Reaches _ (if i ≥ count then _ else _) _ _
    split
    · rw [if_neg (by omega)]
      exact Link.Reaches.tail _ _ _ _
    rw [if_pos (by omega)]
    exact Link.Reaches.tail _ _ _ _
  split <;> rename_i h
  · rw [if_pos h] at next
    exact ⟨_, _, fields, ord, n, kind.trans mode, next⟩
  rw [if_neg h] at next
  exact common.missing image next abi kept

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.SourceOp

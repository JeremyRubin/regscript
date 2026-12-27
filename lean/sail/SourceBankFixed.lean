import SourceBankOffset

/-! Fixed selectors count back from the newest live value.
  Check the current count, including a completely empty bank. -/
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

private theorem fixedDescriptor (id : w 12 = bankId sel) (base : w 10 = pool)
    (hi : sel.toNat < 128) (room : pool+1592 ≤ 2^64) :
    fixedRow rv w 12 = pool+24 * bankId sel := by
  have formula (op : Alu) : fixedRow op w 12 =
    op.plus (w 10) (op.minus (op.left (w 12) 5) (op.left (w 12) 3)) := rfl
  rw [formula, id, base, rowOffset (by unfold bankId; omega) room]

private theorem held (op : Alu) (w : Registers) (count : Nat) :
    let t := put (fixedRow op w) 11 count
    Preserved w t ∧ t 10 = w 10 ∧ t 13 = w 13 ∧ t 12 = fixedRow op w 12 ∧ t 15 = w 15 ∧
      t 11 = count := by
  refine ⟨?_, rfl, rfl, rfl, rfl, rfl⟩
  unfold fixedRow
  iterate 4 refine Preserved.trans ?_ (.put_reg _ _ _ rfl)
  exact .put_reg _ _ _ rfl

theorem BankCode.checkFixed (code : BankCode (loadLinked text 0) source)
    (common : Code (loadLinked text 0) source) (image : Link.Image text)
    (hit : Indexed text domain s v m pool sel source false) (abi : Args v pc sel)
    (hi : sel.toNat < 128)
    (data : Row domain m (pool+24 * bankId sel) arena b first count)
    (room : pool+1592 ≤ 2^64) :
    if bankMode sel < count then
      AgeAt text domain s v m pool (pool+24 * bankId sel) source count (bankMode sel) false
    else Reads text domain s v pc m none := by
  obtain ⟨fuel, w, saved, _, id, base, dest, mode, entry⟩ := hit
  let t := put (fixedRow rv w) 11 count
  obtain ⟨same, p, out, desc, kind, n⟩ := held rv w count
  have kept := saved.trans same
  have row := fixedDescriptor id base hi room
  have fields : Descriptor false v t pool (pool+24 * bankId sel) :=
    ⟨kept, p.trans base, out.trans dest, desc.trans row⟩
  have signed : rv.signed 32 count = count := if_pos (by have := data.countBound; omega)
  have next : Link.AtPC text domain s (fuel+6)
      (if bankMode sel < count then source+93 else source+158) t m := by
    change Link.AtPC text domain s fuel (source+87) w m at entry
    apply entry.then_segment image (by decide)
    rw [code.fixed]
    dsimp only
    rw [row, show rv.plus (pool+24 * bankId sel) 12 = pool+24 * bankId sel+12 from
      Nat.mod_eq_of_lt (by have := data.room; omega)]
    refine Link.Reaches.load (fun k a b => data.mapped k (by omega) (by omega)) data.countEq ?_
    rw [signed]
    change Link.Reaches _ (if w 15 ≥ count then _ else _) _ _
    rw [mode]
    split
    · rw [if_neg (by omega)]
      exact Link.Reaches.tail _ _ _ _
    rw [if_pos (by omega)]
    exact Link.Reaches.tail _ _ _ _
  split <;> rename_i h
  · rw [if_pos h] at next
    exact ⟨_, _, fields, n, kind.trans mode, next⟩
  rw [if_neg h] at next
  exact common.missing image next abi kept

theorem BankCode.direct (code : BankCode (loadLinked text 0) source)
    (common : Code (loadLinked text 0) source) (slots : SlotCode (loadLinked text 0) source)
    (image : Link.Image text) (hit : BankAt text domain s v m pool sel (source+84))
    (abi : Args v pc sel) (memory : Banks domain m v pool lengths arena banks)
    (hi : sel.toNat < 128) (direct : bankMode sel ≤ 5) :
    Reads text domain s v pc m (bankValue banks ord sel) := by
  rw [bankValue, requested, if_pos direct, Option.bind_some]
  have gate := code.checkId (loop := false) common image hit abi memory
  by_cases existsId : bankId sel < banks.length
  · rw [if_pos existsId] at gate
    obtain ⟨_, _, cells⟩ := memory.cells _ _ (List.getElem?_eq_getElem existsId)
    rw [List.getElem?_eq_getElem existsId, Option.bind_some]
    have bounds := code.checkFixed common image gate abi hi cells.data memory.room
    split <;> rename_i h
    · rw [if_pos h] at bounds
      rw [position, if_neg (by omega)]
      exact cells.read slots image abi (code.toSlot image bounds memory cells.data.countBound h)
        (by omega)
    rw [if_neg h] at bounds
    exact bounds
  rw [if_neg existsId] at gate
  rw [List.getElem?_eq_none (by omega)]
  exact gate

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.SourceOp

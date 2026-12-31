import ExecTapBudget

/-! The debit writes the spent and remaining words and leaves the node, saved registers and ring data live. A zero depth reaches the identity arm. -/
namespace RegScript.RV64.SailProof.ExtensionOp.Tap

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1900000

open Verifier Extensions

variable {domain : Nat → Prop} {v w t u r : Registers} {s : Cpu} {m a z : RAM}
  {text : List Nat} {pc fuel start byte operand word sha update writer : Nat}
  {sp machine pool idx p q n i : Nat} {xs ys : Bytes}
  {first : Bool} {post : Cpu → Prop} {raw : RAM} {len depth cap count : Nat}
  {siblings : List Bytes}
  {row storage offset : Nat}
  {d : Ring}
  {id banks : Nat} {b : ReleaseDirectory.Bank}

open CSource.Charge WalkBatch WalkBatch.Preflight
variable {work : Work}

def paid (v : Registers) (m : RAM) (work : Work) (n : Nat) :=
  receipt v m (bodyCost work (Compute.path 128 n 0))

theorem paid.keep {j : Nat} (away : j < v 10+16 ∨ v 10+24 ≤ j) :
    paid v m work n j = m j := receipt_outside _ _ _ _ away

theorem Node.paid (h : Node domain (base v) m p xs) (stack : Stack domain v pc)
    (meter : Meter domain v m work)
    (clear : SourceOp.MeterClear (v 10) p xs.length) :
    Node domain (base v) (Tap.paid v m work n) p xs := by
  have := meter.high
  have := h.size
  have := stack.top
  unfold SourceOp.MeterClear at clear
  refine ⟨⟨h.size,h.source.keep (fun j lo hi => paid.keep (by omega)),h.separate⟩,?_,?_⟩
  all_goals
    refine (read_same _ _ (fun j lo hi => paid.keep (by omega))).trans ?_
  exact h.ptr
  exact h.width

def startPC (start n : Nat) := if n = 0 then start+96 else start+74

theorem Code.pay (code : Code (loadLinked text 0) start byte operand word sha writer)
    (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+67) w m)
    (live : Active domain v w pc m d n) (meter : Meter domain v m work)
    (fee : w 11 = Compute.path 128 n 0) (balance : w 12 = work.remaining.toNat)
    (available : w 10 = count) (funded : Compute.path 128 n 0 ≤ work.remaining.toNat)
    (data : SourceOp.Row domain m d.row storage b idx count) :
    ∃ t, Link.AtPC text domain s (fuel+7) (startPC start n) t (paid v m work n) ∧
      Active domain v t pc (paid v m work n) d n ∧ t 23 = idx ∧ t 10 = count := by
  have := meter.high
  have := live.stack.top
  have := data.room
  let t := debitRegs rv w work.spent.toNat idx
  have debit : rv.low (rv.plus (rv.signed 32 work.spent.toNat) (w 11)) =
      (bodyCost work (Compute.path 128 n 0)).spent.toNat := by
    rw [fee]
    exact PolicyOp.addPrice _ (Nat.lt_of_le_of_lt funded work.remaining.toNat_lt)
  have credit : rv.low (rv.subWord (w 12) (w 11)) =
      (bodyCost work (Compute.path 128 n 0)).remaining.toNat := by
    rw [fee,balance]
    exact sub_units _ funded
  have cursor : t 23 = idx := by
    have := data.cursor
    have := data.small
    exact if_pos (show idx < 2^(32-1) by omega)
  have retained : Active domain v w pc (paid v m work n) d n := by
    have frame := live.toFrame.keep (Preserved.refl w)
      (a := paid v m work n) (fun j lo hi => paid.keep (by omega))
    exact ⟨frame,live.state,live.dst,live.array,live.levels,live.row⟩
  have current : Active domain v t pc (paid v m work n) d n := by
    unfold t debitRegs
    iterate 4 refine Active.put ?_ _ _ (by decide)
    exact retained
  refine ⟨t,?_,current,cursor,available⟩
  apply hit.then_segment image (by decide)
  rw [code.debit,live.state,live.array,
    show rv.plus d.row 8 = d.row+8 from Nat.mod_eq_of_lt (by omega)]
  simp (disch := decide) only [meter.addr]
  refine Link.Reaches.load (meter.slot (by decide)) meter.spent ?_
  refine Link.Reaches.load (fun j lo hi => data.mapped j (by omega) (by omega)) data.start ?_
  rw [debit,credit]
  iterate 2 refine Link.Reaches.store rfl ?_
  rw [live.levels,startPC]
  split <;> exact Link.Reaches.tail _ _ _ _

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ExtensionOp.Tap

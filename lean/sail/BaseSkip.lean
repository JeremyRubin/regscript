import BaseSelect
import RegScript.RV.Transfer

/-! The final null-output rs_take call serves every fixed, counted
  and equality arm. A failed span leaves the prior cursor intact. -/
namespace RegScript.RV64.SailProof.Base

open Verifier CSource.BaseScan

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def takeArgs (op : Alu) (w : Registers) :=
  put (put w 10 (op.plus (w 8) 0)) 12 (op.plus 0 0)

structure Skip (code : List Insn) (l : Site) : Prop where
  fields : ∀ op w, runSegment code op 4 (l.start+45) w =
    runSegment code op 2 (l.start+47) (takeArgs op w)
  call : Replay.callTarget code (l.start+47) = some (address l.take)

variable {domain : Nat → Prop} {v w : Registers} {pc p len fuel k : Nat}
  {s : Cpu} {m a : RAM} {text : List Nat} {l : Site} {bs : List UInt8}

theorem Active.advance {s0 : Nat} (h : Active v m w a s0) (r : Resources domain v p len pc) :
    Active v m w (OperandReader.advance (v 10) len bs k a) s0 := by
  have := r.reader
  have := r.top
  refine ⟨h.toLive, fun i away cursor =>
    (store_outside _ _ _ _ _ cursor).trans (h.kept i away cursor), ?_⟩
  intro i lo hi
  exact (store_outside _ _ _ _ _ (by omega)).trans (h.intact i lo hi)

theorem Active.arg (h : Active v m w a) (r : Resources domain v p len pc) :
    rv.plus (w 8) 0 = v 10 := by
  rw [h.rd]; exact Nat.mod_eq_of_lt (r.fits 10)

theorem Skip.run (code : Skip (loadLinked text 0) l)
    (leaf : Link.Leaf text l.take rsTakeBytes)
    (hit : Link.AtPC text domain s fuel (l.start+45) w a)
    (h : Active v m w a) (r : Resources domain v p len pc)
    (input : OperandReader (v 10) p len a bs) (count : w 11 = k) :
    Done text domain s l v m p len (CSource.BaseScan.skip k bs) := by
  have setup := code.fields rv w
  rw [Replay.direct_call code.call] at setup
  have first := hit.then_tail leaf.toImage (by decide) setup
  have args : Active v m (put (takeArgs rv w) 1 (address (l.start+49))) a := by
    unfold takeArgs
    repeat first | exact h | refine Active.write ?_ _ _ (by decide)
  obtain ⟨u, abi, next⟩ := operand_skip leaf first (pc := l.start+49) rfl
    (h.arg r) count rfl r.header input
  unfold CSource.BaseScan.skip
  split
  · rename_i fits
    rw [if_pos fits] at next
    exact ⟨_, u, _, (args.resume abi).advance r, ⟨next.1, next.2.2⟩, next.2.1⟩
  rename_i short
  rw [if_neg short] at next
  exact ⟨_, u, _, args.resume abi, next.1, next.2⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Base

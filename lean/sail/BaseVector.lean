import BaseByte

/-! HASH, JOIN and CHAIN first skip a fixed prefix. The linked JOIN
  emits the register moves in a different order and skips zero bytes. -/
namespace RegScript.RV64.SailProof.Base

open Verifier CSource.BaseScan

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def vectorArgs (op : Alu) (w : Registers) (k : Nat) :=
  let t := if k = 0 then put (put w 10 (op.plus (w 8) 0)) 11 (op.plus 0 0)
    else put (put w 11 (op.plus 0 k)) 10 (op.plus (w 8) 0)
  put t 12 (op.plus 0 0)

structure VectorCode (code : List Insn) (l : Site) (off k dst : Nat) : Prop where
  args : ∀ op w, runSegment code op 5 (l.start+off) w =
    runSegment code op 2 (l.start+off+3) (vectorArgs op w k)
  call : Replay.callTarget code (l.start+off+3) = some (address l.take)
  test : ∀ w, runSegment code rv 1 (l.start+off+5) w =
    if w 10 = 0 then .tail (address (l.start+78)) w else .tail (address (l.start+off+6)) w
  count : Count code l (off+6) dst

variable {domain : Nat → Prop} {v w : Registers} {pc p len fuel off dst k : Nat}
  {s : Cpu} {m a : RAM} {text : List Nat} {l : Site} {bs : List UInt8}

theorem VectorCode.run (code : VectorCode (loadLinked text 0) l off k dst)
    (tail : Skip (loadLinked text 0) l)
    (byte : Link.Leaf text l.byte rsByteBytes) (take : Link.Leaf text l.take rsTakeBytes)
    (hit : Link.AtPC text domain s fuel (l.start+off) w a)
    (h : Active v m w a) (r : Resources domain v p len pc)
    (input : OperandReader (v 10) p len a bs) (small : k < 2^64) (low : dst < 16) :
    Done text domain s l v m p len (suffix (.special (.vector k)) bs) := by
  have setup := code.args rv w
  rw [Replay.direct_call code.call] at setup
  have first := hit.then_tail take.toImage (by decide) setup
  have args : Active v m (put (vectorArgs rv w k) 1 (address (l.start+off+5))) a := by
    unfold vectorArgs
    split <;> repeat first | exact h | refine Active.write ?_ _ _ (by decide)
  have fields : vectorArgs rv w k 10 = v 10 ∧ vectorArgs rv w k 11 = k := by
    unfold vectorArgs
    split
    · rename_i zero
      exact ⟨h.arg r, zero.symm⟩
    refine ⟨h.arg r, ?_⟩
    change (0+k) % 2^64 = k
    rw [Nat.zero_add, Nat.mod_eq_of_lt small]
  obtain ⟨u, abi, out⟩ := operand_skip take first (pc := l.start+off+5) rfl
    fields.1 fields.2 rfl r.header input
  have branch := code.test u
  rw [suffix_vector, CSource.BaseScan.skip]
  by_cases fits : k ≤ bs.length
  · rw [if_pos fits] at out ⊢
    obtain ⟨one, path, rest⟩ := out
    rw [if_neg (by omega), Nat.add_assoc l.start off 6] at branch
    exact code.count.run tail byte take (path.then_tail byte.toImage (by decide) branch)
      ((args.resume abi).advance r) r rest low
  rw [if_neg fits] at out ⊢
  rw [if_pos out.1] at branch
  exact ⟨_, u, a, args.resume abi, out.1, out.2.then_tail byte.toImage (by decide) branch⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Base

import ExecShaResumeSave

/-! Padding through the first update ends eight bytes short of a block. The length stored in the context before this update survives in s1 and s2. -/
namespace RegScript.RV64.SailProof.ExtensionOp.Sha.Resume

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1700000

open Extensions.StreamingSha

variable {domain : Nat → Prop} {text : List Nat} {v w t u : Registers}
  {m a z : RAM} {s : Cpu} {start update fuel sp ctx pc p i : Nat}
  {st : Extensions.StreamingSha.State} {saved xs ys : Bytes} {parts : List Bytes}
  {finish framed : Bool}
  {base : RAM} {n table ret : Nat}
  {out : Option Bytes}

def pad (n : Nat) : Bytes := 0x80 :: List.replicate ((119 - n%64)%64) 0

theorem pad.bound (n : Nat) : (pad n).length ≤ 64 := by
  simp only [pad,List.length_cons,List.length_replicate]
  omega

theorem pad.source (ro : Constants domain m) (n : Nat) :
    SourceOp.Borrow domain m 0x1bba0 (pad n) := by
  have src := ro.pad.take ((119-n%64)%64+1)
  rw [List.take_cons (by omega),Nat.add_sub_cancel,List.take_replicate,Nat.min_eq_left (by omega)] at src
  exact src

theorem pad.size (small : n < 2^61) :
    rv.plus (rv.mask (rv.subWord (rv.plus 0 55) n) 63) 1 = (pad n).length := by
  rw [show rv.plus 0 55 = 55 from rfl]
  change ((subw 55 n &&& 63)+1)%2^64 = _
  rw [show subw 55 n &&& 63 = subw 55 n%64 from Nat.and_two_pow_sub_one_eq_mod _ 6]
  simp only [pad,List.length_cons,List.length_replicate,subw,sx]
  split <;> omega

theorem Code.pad (code : Code (loadLinked text 0) start update) (image : Link.Image text)
    (sha : Update.Code (loadLinked text 0) update)
    (hit : Link.AtPC text domain s fuel (start+203) w m)
    (live : Live domain v w pc sp base m st) (pending : w 19 = sp+104)
    (ok : valid st) (ro : Constants domain base)
    (resume : ∀ back f t a, Link.AtPC text domain back f (start+215) t a →
      Live domain v t pc sp base a (Extensions.StreamingSha.extend st (pad st.count)) →
      t 8 = sp+72 → t 9 = st.count → t 18 = 8*st.count → t 19 = sp+104 →
      Answer text domain back v pc base out) : Answer text domain s v pc base out := by
  have := ok.1
  have := pad.bound st.count
  have := live.stack.below
  let r := paddingRegs rv w st.count
  let t := put r 1 (address (start+215))
  have prep : Link.AtPC text domain s (fuel+10) (start+213) r m := by
    apply hit.then_segment image (by decide)
    rw [code.padding,live.ptr,live.stack.addr (by decide)]
    exact Link.Reaches.load (fun j lo hi => live.stack.here j (by omega) (by omega))
      live.state.count (.tail _ _ _ _)
  have call : Link.AtPC text domain s (fuel+10+2) update t m :=
    prep.then_tail image (by decide) (Replay.direct_call code.padUpdate _)
  have kept : Live domain v t pc sp base m st := by
    unfold t r paddingRegs
    iterate 11 refine Live.put ?_ _ _ (by decide)
    exact live
  have ctx : rv.plus (w 2) 72 = sp+72 := by rw [live.ptr,live.stack.addr (by decide)]
  have shifted : rv.left st.count 3 = 8*st.count := by
    change (st.count <<< 3)%2^64 = _
    rw [Nat.shiftLeft_eq]
    omega
  refine kept.invoke sha image call ro (ret := start+215) (p := 0x1bba0) rfl ctx rfl (pad.size ok.1)
    (pad.source (live.writes.ro live.stack ro) st.count)
    (fun _ => .inl (by omega)) (by omega) ?_
  intro back f u a next after regs
  exact resume _ _ _ _ next after ((regs 8 rfl).trans ctx) (regs 9 rfl)
    ((regs 18 rfl).trans shifted) ((regs 19 rfl).trans pending)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ExtensionOp.Sha.Resume

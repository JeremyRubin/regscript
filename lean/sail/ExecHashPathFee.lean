import ExecHashPathHeader
import ExecHashPathNode

/-! A resolved prefix is at most 520 bytes, so adding two addresses
  and two nodes cannot overflow the preimage limit. The balance test
  still rejects an underfunded traversal before any digest call. -/
namespace RegScript.RV64.SailProof.HashOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 700000

open CSource.Charge

variable {domain : Nat → Prop} {text : List Nat} {v w : Registers} {m : RAM} {s : Cpu}
  {pc start fuel index width size pre : Nat} {mode : UInt8} {work : Work}

private theorem pathMeasure.frame (op : Alu) (pre : Nat)
    (frame : Frame domain v w pc m) : Frame domain v (pathMeasure op w pre) pc m := by
  unfold pathMeasure
  iterate 7 refine Frame.put ?_ _ _ (by decide)
  exact frame

private theorem pathPrice.held (op : Alu) (w : Registers) (left : Nat) :
    Preserved w (pathBalance op (pathPrice op w) left) := by
  unfold pathBalance pathPrice
  iterate 10 refine Preserved.trans ?_ (.put_reg _ _ _ rfl)
  exact .put_reg _ _ _ rfl

structure PathPriced (domain : Nat → Prop) (v w : Registers) (pc : Nat) (m : RAM)
    (index width size : Nat) (mode : UInt8) (total : Nat) (work : Work) : Prop
    extends PathLive domain v w pc m index width size (mode.toNat%128) where
  bytes : w 22 = width
  flags : w 10 = mode.toNat
  amount : w 12 = Compute.path total (mode.toNat%128) (mode.toNat/128)
  left : w 11 = work.remaining.toNat

theorem PathFeeCode.approve (code : PathFeeCode (loadLinked text 0) start)
    (layout : Layout (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+375) w m)
    (args : PathArgs domain v w pc m index width size mode) (levels : w 20 = mode.toNat%128)
    (data : PolicyOp.VerifyMachine domain v m work) (length : readLE m 8 (base v+1232) = pre)
    (low : 1 ≤ width) (high : width ≤ 8) (small : size ≤ 32) (room : pre ≤ 520) :
    let total := pre + 2*width + 2*size
    let a := pathCounts v m (mode.toNat/128) (mode.toNat%128) total
    if Compute.path total (mode.toNat%128) (mode.toNat/128) ≤ work.remaining.toNat then
      ∃ t, PathPriced domain v t pc m index width size mode total work ∧
        Link.AtPC text domain s (fuel+7+2+10+6) (start+429) t a
    else PolicyOp.Answer text domain s v pc a false := by
  have := data.room
  have := args.stack.top
  have := args.stack.fits 2
  let total := pre+2*width+2*size
  let r := pathMeasure rv w pre
  obtain ⟨bytes,amount⟩ := pathMeasure.values args.high args.len low high small room
  have measured : Link.AtPC text domain s (fuel+7) (start+382) r m := by
    apply hit.then_segment image (by decide)
    rw [code.measure, args.sp, show rv.plus (base v) 1232 = base v+1232 from
      Nat.mod_eq_of_lt (by omega)]
    exact Link.Reaches.load (fun i lo hi => args.stack.mapped i (by omega) (by omega))
      length (.tail _ _ _ _)
  let u := put r 12 1024
  have bound : total ≤ 1024 := by omega
  have cap := code.cap rv r
  dsimp only at cap
  rw [if_neg (show ¬put r 12 (rv.plus 0 1024) 12 < r 11 from
    Nat.not_lt.mpr (Nat.le_trans (Nat.le_of_eq amount) bound))] at cap
  have checked := measured.then_tail image (by decide) cap
  have flags : u 10 = mode.toNat := by
    change rv.plus (w 21) 0 = _
    rw [args.flags]
    exact Nat.mod_eq_of_lt (by have := mode.toNat_lt; omega)
  have widthEq : u 21 = width-1 := by
    change rv.plus (w 22) 0 = _
    rw [args.high]
    exact Nat.mod_eq_of_lt (by omega)
  let z := pathRates v m (mode.toNat/128) total
  let a := pathCounts v m (mode.toNat/128) (mode.toNat%128) total
  let t := pathBalance rv (pathPrice rv u) work.remaining.toNat
  obtain ⟨flag,fee,pad,blocks,calls⟩ :=
    pathPrice.values (w := u) levels flags amount (by omega) bound work.remaining.toNat
  have addr (i : Nat) (small : i ≤ 48) : rv.plus (u 2) i = base v + i := by
    rw [show u 2 = base v from args.sp]
    exact Nat.mod_eq_of_lt (by omega)
  have priced : Link.AtPC text domain s (fuel+7+2+10) (start+394) (pathPrice rv u) z := by
    apply checked.then_segment image (by decide)
    change Link.Reaches _ (runSegment _ _ _ _ u) _ _
    rw [code.price,addr 32 (by decide),addr 48 (by decide),addr 24 (by decide)]
    exact Link.Reaches.store pad (.store flag (.store blocks (.tail _ _ _ _)))
  have next : Link.AtPC text domain s (fuel+7+2+10+6)
      (if Compute.path total (mode.toNat%128) (mode.toNat/128) ≤ work.remaining.toNat
        then start+429 else start+400) t a := by
    apply priced.then_segment image (by decide)
    rw [code.balance, show pathPrice rv u 9 = v 10 from args.machine,
      show rv.plus (v 10) 20 = v 10+20 from Nat.mod_eq_of_lt (by omega),
      show pathPrice rv u 2 = u 2 from rfl, addr 40 (by decide)]
    have := data.above
    have same : readLE z 4 (v 10+20) = work.remaining.toNat := by
      refine (read_same _ _ ?_).trans data.left
      intro i lo hi
      unfold z pathRates
      iterate 3 refine (store_outside _ _ _ _ _ (by omega)).trans ?_
      rfl
    refine Link.Reaches.load (fun i lo hi => data.mapped i (by omega) (by omega)) same ?_
    refine Link.Reaches.store calls ?_
    dsimp only
    rw [fee]
    split <;> exact Link.Reaches.tail _ _ _ _
  have held := pathPrice.held rv u work.remaining.toNat
  have frame : Frame domain v t pc m :=
    ((pathMeasure.frame rv pre args.toFrame).put 12 1024 (by decide)).keep held (fun _ _ _ => rfl)
  dsimp only
  split <;> rename_i enough
  · rw [if_pos enough] at next
    exact ⟨t, ⟨⟨frame,args.machine,args.dst,args.len,args.idx,levels,widthEq⟩,bytes,flags,fee,rfl⟩,next⟩
  rw [if_neg enough] at next
  exact (frame.keep (.refl _) (a := a) (fun _ _ _ => pathCounts.keep (by omega))).abort layout image next

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.HashOp

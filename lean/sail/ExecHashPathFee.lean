import ExecHashPathPrice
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

private theorem pathMeasure.held (op : Alu) (w : Registers) (pre : Nat) :
    Preserved w (pathMeasure op w pre) := by
  unfold pathMeasure
  iterate 4 refine Preserved.trans ?_ (.put_reg _ _ _ rfl)
  exact .put_reg _ _ _ rfl

private theorem pathPrice.held (op : Alu) (w : Registers) (left : Nat) :
    Preserved w (pathBalance op (pathPrice op w) left) := by
  unfold pathBalance pathPrice
  iterate 10 refine Preserved.trans ?_ (.put_reg _ _ _ rfl)
  exact .put_reg _ _ _ rfl

structure PathPriced (domain : Nat → Prop) (v w : Registers) (pc : Nat) (m : RAM)
    (index width size : Nat) (mode : UInt8) (total : Nat) (work : Work) : Prop
    extends PathArgs domain v w pc m index width size mode where
  levels : w 20 = mode.toNat%128
  bytes : w 10 = width
  leaf : w 11 = mode.toNat/128
  amount : w 12 = Compute.path total (mode.toNat%128) (mode.toNat/128)
  padded : w 13 = total+72
  blocks : w 14 = VM.blocks total
  calls : w 15 = mode.toNat%128+mode.toNat/128
  left : w 16 = work.remaining.toNat

theorem PathFeeCode.approve (code : PathFeeCode (loadLinked text 0) start)
    (layout : Layout (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+268) w m)
    (args : PathArgs domain v w pc m index width size mode) (levels : w 20 = mode.toNat%128)
    (data : PolicyOp.VerifyMachine domain v m work) (length : readLE m 8 (base v+1216) = pre)
    (low : 1 ≤ width) (high : width ≤ 8) (small : size ≤ 32) (room : pre ≤ 520) :
    let total := pre + 2*width + 2*size
    if Compute.path total (mode.toNat%128) (mode.toNat/128) ≤ work.remaining.toNat then
      ∃ t, PathPriced domain v t pc m index width size mode total work ∧
        Link.AtPC text domain s (fuel+5+2+7+5) (start+337) t m
    else PolicyOp.Answer text domain s v pc m false := by
  have := data.room
  have := args.stack.top
  have := args.stack.fits 2
  let total := pre+2*width+2*size
  let r := pathMeasure rv w pre
  obtain ⟨bytes,amount⟩ := pathMeasure.values args.high args.len low high small room
  have measured : Link.AtPC text domain s (fuel+5) (start+273) r m := by
    apply hit.then_segment image (by decide)
    rw [code.measure, args.sp, show rv.plus (base v) 1216 = base v+1216 from
      Nat.mod_eq_of_lt (by omega)]
    exact Link.Reaches.load (fun i lo hi => args.stack.mapped i (by omega) (by omega))
      length (.tail _ _ _ _)
  let u := put r 11 1024
  have bound : total ≤ 1024 := by omega
  have cap := code.cap rv r
  dsimp only at cap
  rw [if_neg (show ¬put r 11 (rv.plus 0 1024) 11 < r 12 from
    Nat.not_lt.mpr (Nat.le_trans (Nat.le_of_eq amount) bound))] at cap
  have checked := measured.then_tail image (by decide) cap
  have priced := checked.then_tail image (by decide) (code.price rv u)
  let t := pathBalance rv (pathPrice rv u) work.remaining.toNat
  obtain ⟨flag,fee,pad,blocks,calls⟩ :=
    pathPrice.values (w := u) levels args.flags amount (by omega) bound work.remaining.toNat
  have next : Link.AtPC text domain s (fuel+5+2+7+5)
      (if Compute.path total (mode.toNat%128) (mode.toNat/128) ≤ work.remaining.toNat
        then start+337 else start+287) t m := by
    apply priced.then_segment image (by decide)
    rw [code.balance, show pathPrice rv u 9 = v 10 from args.machine,
      show rv.plus (v 10) 20 = v 10+20 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun i lo hi => data.mapped i (by omega) (by omega)) data.left ?_
    dsimp only
    rw [fee]
    split <;> exact Link.Reaches.tail _ _ _ _
  have held : Preserved w t := (pathMeasure.held rv w pre).trans
    ((Preserved.put_reg r 11 1024 rfl).trans (pathPrice.held rv u work.remaining.toNat))
  have frame : PathArgs domain v t pc m index width size mode := args.keep held (fun _ _ _ => rfl)
  dsimp only
  split <;> rename_i enough
  · rw [if_pos enough] at next
    exact ⟨t, ⟨frame,levels,bytes,flag,fee,pad,blocks,calls,rfl⟩, next⟩
  rw [if_neg enough] at next
  exact frame.toFrame.abort layout image next

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.HashOp

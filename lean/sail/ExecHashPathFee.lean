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

private theorem pathMeasure.held (op : Alu) (w : Registers) (pre pool : Nat) :
    Preserved w (pathMeasure op w pre pool) := by
  intro j saved
  have reserved (k : Nat) (lo : 10 ≤ k) (hi : k ≤ 16) : j ≠ k := by
    simp [volatile] at saved
    omega
  simp only [pathMeasure, put, if_neg (reserved 10 (by decide) (by decide)),
    if_neg (reserved 11 (by decide) (by decide)), if_neg (reserved 12 (by decide) (by decide)),
    if_neg (reserved 13 (by decide) (by decide)), if_neg (reserved 14 (by decide) (by decide)),
    if_neg (reserved 15 (by decide) (by decide)), if_neg (reserved 16 (by decide) (by decide))]

private theorem pathPrice.held (op : Alu) (w : Registers) :
    Preserved w (pathPrice op w) := by
  unfold pathPrice
  iterate 3 refine Preserved.trans ?_ (.put_reg _ _ _ rfl)
  exact .put_reg _ _ _ rfl

private theorem PathFeeCode.lengths (code : PathFeeCode (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+284) w m)
    (args : PathArgs domain v w pc m index width size mode)
    (data : PolicyOp.VerifyMachine domain v m work)
    (length : readLE m 8 (base v+1200) = pre) :
    Link.AtPC text domain s (fuel+18) (start+302)
      (pathMeasure rv w pre (readLE m 8 (v 10+352))) m := by
  have := data.room
  have := args.stack.fits 2
  have := args.stack.top
  apply hit.then_segment image (by decide)
  rw [code.measure,args.sp,args.machine,
    show rv.plus (base v) 1200 = base v+1200 from Nat.mod_eq_of_lt (by omega),
    show rv.plus (v 10) 352 = v 10+352 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load (fun i lo hi => args.stack.mapped i (by omega) (by omega)) length ?_
  refine Link.Reaches.load (fun i lo hi => data.mapped i (by omega) (by omega)) rfl ?_
  dsimp only
  rw [if_neg data.packed]
  exact Link.Reaches.tail _ _ _ _

private theorem PathFeeCode.checkBalance {cost : Nat}
    (code : PathFeeCode (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+349) w m)
    (machine : w 9 = v 10) (data : PolicyOp.VerifyMachine domain v m work)
    (cap : w 13 ≤ 1024) (price : w 12 = cost) :
    Link.AtPC text domain s (fuel+2+2)
      (if cost ≤ work.remaining.toNat then start+389 else start+353)
      (put (put w 15 1024) 13 work.remaining.toNat) m := by
  have test : runSegment (loadLinked text 0) rv 2 (start+349) w =
      .tail (address (start+351)) (put w 15 1024) := by
    rw [code.cap]
    dsimp only
    rw [if_neg (show ¬put w 15 (rv.plus 0 1024) 15 < w 13 from Nat.not_lt_of_ge cap)]
    rfl
  have := data.room
  apply (hit.then_tail image (by decide) test).then_segment image (by decide)
  rw [code.balance, show put w 15 1024 9 = v 10 from machine,
    show rv.plus (v 10) 20 = v 10+20 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load (fun i lo hi => data.mapped i (by omega) (by omega)) data.left ?_
  dsimp only
  rw [show put w 15 1024 12 = cost from price]
  split <;> exact Link.Reaches.tail _ _ _ _

structure PathPriced (domain : Nat → Prop) (v w : Registers) (pc : Nat) (m : RAM)
    (index width size : Nat) (mode : UInt8) (total : Nat) (work : Work) : Prop
    extends PathArgs domain v w pc m index width size mode where
  levels : w 20 = mode.toNat%128
  bytes : w 10 = width
  leaf : w 11 = mode.toNat/128
  amount : w 12 = Compute.path total (mode.toNat%128) (mode.toNat/128)
  left : w 13 = work.remaining.toNat
  blocks : w 14 = pathBlocks total size (mode.toNat%128) (mode.toNat/128)

private theorem PathFeeCode.cost {total : Nat}
    (code : PathFeeCode (loadLinked text 0) start)
    (layout : Layout (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+302) w m)
    (args : PathArgs domain v w pc m index width size mode) (levels : w 20 = mode.toNat%128)
    (data : PolicyOp.VerifyMachine domain v m work)
    (bytes : w 10 = width) (leaf : w 11 = mode.toNat/128)
    (blocks : w 12 = VM.blocks total) (length : w 13 = total)
    (logical : w 14 = pathBlocks total size (mode.toNat%128) (mode.toNat/128))
    (setup : w 15 = 1+(2+mode.toNat%128+7)/8) (bound : total ≤ 1024) :
    if Compute.path total (mode.toNat%128) (mode.toNat/128) ≤ work.remaining.toNat then
      ∃ t, PathPriced domain v t pc m index width size mode total work ∧
        Link.AtPC text domain s (fuel+5+2+2) (start+389) t m
    else PolicyOp.Answer text domain s v pc m false := by
  let r := pathPrice rv w
  have := mode.toNat_lt
  have amount := pathPrice.value levels leaf blocks setup (by omega) (by omega) bound
  have priced := hit.then_tail image (by decide) (code.price rv w)
  have within : r 13 ≤ 1024 := Nat.le_trans (Nat.le_of_eq length) bound
  have next := code.checkBalance image priced args.machine data within amount
  have frame := ((args.keep (pathPrice.held rv w) (fun _ _ _ => rfl)).put 15 1024 (by decide)).put 13
    work.remaining.toNat (by decide)
  split <;> rename_i enough
  · rw [if_pos enough] at next
    exact ⟨_, ⟨frame,levels,bytes,leaf,amount,rfl,logical⟩, next⟩
  rw [if_neg enough] at next
  exact frame.toFrame.abort layout image next

theorem PathFeeCode.approve (code : PathFeeCode (loadLinked text 0) start)
    (layout : Layout (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+284) w m)
    (args : PathArgs domain v w pc m index width size mode) (levels : w 20 = mode.toNat%128)
    (data : PolicyOp.VerifyMachine domain v m work) (length : readLE m 8 (base v+1200) = pre)
    (low : 1 ≤ width) (high : width ≤ 8) (small : size ≤ 32) (room : pre ≤ 520) :
    let total := pre + 2*width + 2*size
    if Compute.path total (mode.toNat%128) (mode.toNat/128) ≤ work.remaining.toNat then
      ∃ t, PathPriced domain v t pc m index width size mode total work ∧
        Link.AtPC text domain s (fuel+18+5+2+2) (start+389) t m
    else PolicyOp.Answer text domain s v pc m false := by
  let pool := readLE m 8 (v 10+352)
  have checked := code.lengths image hit args data length
  obtain ⟨bytes,leaf,blocks,total,logical,setup⟩ := pathMeasure.values pool args.high args.len
    levels args.flags low high small room
  have held := pathMeasure.held rv w pre pool
  exact code.cost layout image checked (args.keep held (fun _ _ _ => rfl))
    ((held 20 rfl).trans levels) data bytes leaf blocks total logical setup (by omega)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.HashOp

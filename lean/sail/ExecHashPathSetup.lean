import ExecHashPathFee
import ExecHashPathHeader

/-! The two activity words are spilled before the old balance is
  consumed. Save the still-live input pointers before preparing the
  four descriptors. -/
namespace RegScript.RV64.SailProof.HashOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 800000

open Verifier WalkBatch CSource.Charge

variable {domain : Nat → Prop} {text : List Nat} {v w : Registers} {m : RAM} {s : Cpu}
  {pc start fuel index width size pre preLen node : Nat} {mode : UInt8} {work : Work}

structure PathPrepared (domain : Nat → Prop) (v w : Registers) (pc : Nat) (m : RAM)
    (index width size : Nat) (mode : UInt8) (paid : Work) : Prop
    extends PathLive domain v w pc m index width size (mode.toNat%128) where
  flags : w 22 = mode.toNat
  buffer : w 11 = base v+64
  spent : rv.low (w 12) = paid.spent.toNat
  left : rv.low (w 13) = paid.remaining.toNat

private theorem PathStartCode.read (code : PathStartCode (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+389) w m)
    (args : PathPriced domain v w pc m index width size mode (preLen+2*width+2*size) work)
    (data : PolicyOp.VerifyMachine domain v m work)
    (ptr : readLE m 8 (base v+1192) = pre) (length : readLE m 8 (base v+1200) = preLen)
    (seed : readLE m 8 (base v+104) = node) (len : readLE m 8 (base v+112) = size) :
    let blocks := pathBlocks (preLen+2*width+2*size) size (mode.toNat%128) (mode.toNat/128)
    Link.AtPC text domain s (fuel+11) (start+400)
      (pathStart rv w work.spent.toNat pre preLen node size)
      (pathCounts v m (mode.toNat/128) blocks) := by
  have := data.room
  have := data.above
  have := args.stack.top
  have := args.stack.fits 2
  have addr (i : Nat) (small : i ≤ 1200) : rv.plus (w 2) i = base v + i := by
    rw [args.sp]
    exact Nat.mod_eq_of_lt (by omega)
  have same (off : Nat) (lo : 32 ≤ off) :
      readLE (pathCounts v m (mode.toNat/128)
        (pathBlocks (preLen+2*width+2*size) size (mode.toNat%128) (mode.toNat/128))) 8
          (base v+off) = readLE m 8 (base v+off) :=
    read_same _ _ fun j l h => pathCounts.keep (by omega)
  apply hit.then_segment image (by decide)
  rw [code.setup, addr 24 (by decide), addr 16 (by decide), addr 1192 (by decide),
    addr 1200 (by decide), addr 104 (by decide), addr 112 (by decide), args.machine,
    show rv.plus (v 10) 16 = v 10+16 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.store args.blocks (.store args.leaf ?_)
  refine Link.Reaches.load (fun j l h => data.mapped j (by omega) (by omega))
    ((read_same _ _ fun j l h => pathCounts.keep (by omega)).trans data.spent) ?_
  refine Link.Reaches.load (fun j l h => args.stack.mapped j (by omega) (by omega))
    ((same 1192 (by decide)).trans ptr) ?_
  refine Link.Reaches.load (fun j l h => args.stack.mapped j (by omega) (by omega))
    ((same 1200 (by decide)).trans length) ?_
  refine Link.Reaches.load (fun j l h => args.stack.mapped j (by omega) (by omega))
    ((same 104 (by decide)).trans seed) ?_
  exact Link.Reaches.load (fun j l h => args.stack.mapped j (by omega) (by omega))
    ((same 112 (by decide)).trans len) (.tail _ _ _ _)

private theorem pathStart.held (op : Alu) (w : Registers) (spent p n q size : Nat) :
    Preserved w (pathStart op w spent p n q size) := by
  unfold pathStart
  iterate 8 refine Preserved.trans ?_ (.put_reg _ _ _ rfl)
  exact .put_reg _ _ _ rfl

private theorem pathStart.fields (op : Alu) (w : Registers) (spent p n q size : Nat) :
    let t := pathStart op w spent p n q size
    t 12 = op.plus (op.signed 32 spent) (w 12) ∧ t 13 = op.subWord (w 13) (w 12) ∧
      t 11 = op.plus (w 2) 64 ∧ t 15 = p ∧ t 16 = n ∧ t 17 = op.plus (w 2) 72 ∧
      t 10 = w 10 ∧ t 14 = q ∧ t 5 = size := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem PathStartCode.prepare (code : PathStartCode (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+389) w m)
    (args : PathPriced domain v w pc m index width size mode (preLen+2*width+2*size) work)
    (data : PolicyOp.VerifyMachine domain v m work)
    (ptr : readLE m 8 (base v+1192) = pre) (length : readLE m 8 (base v+1200) = preLen)
    (seed : readLE m 8 (base v+104) = node) (len : readLE m 8 (base v+112) = size)
    (funded : Compute.path (preLen+2*width+2*size) (mode.toNat%128) (mode.toNat/128) ≤
      work.remaining.toNat) :
    let total := preLen+2*width+2*size
    let blocks := pathBlocks total size (mode.toNat%128) (mode.toNat/128)
    let a := pathCounts v m (mode.toNat/128) blocks
    let paid := bodyCost work (Compute.path total (mode.toNat%128) (mode.toNat/128))
    ∃ t, PathPrepared domain v t pc a index width size mode paid ∧ t 15 = pre ∧
      t 16 = preLen ∧ t 17 = base v+72 ∧ t 10 = width ∧ t 14 = node ∧ t 5 = size ∧
      Link.AtPC text domain s (fuel+11) (start+400) t a := by
  have := args.stack.top
  have := args.stack.fits 2
  let t := pathStart rv w work.spent.toNat pre preLen node size
  obtain ⟨spend,balance,buffer,x,n,level,wide,y,lenEq⟩ :=
    pathStart.fields rv w work.spent.toNat pre preLen node size
  rw [args.amount] at spend balance
  rw [args.left] at balance
  have spent := (congrArg rv.low spend).trans
    (PolicyOp.addPrice work.spent (Nat.lt_of_le_of_lt funded work.remaining.toNat_lt))
  have left := (congrArg rv.low balance).trans (sub_units work.remaining funded)
  have addr (i : Nat) (small : i ≤ 72) : rv.plus (w 2) i = base v + i := by
    rw [args.sp]
    exact Nat.mod_eq_of_lt (by omega)
  have held : Preserved w t := pathStart.held rv w work.spent.toNat pre preLen node size
  let a := pathCounts v m (mode.toNat/128)
    (pathBlocks (preLen+2*width+2*size) size (mode.toNat%128) (mode.toNat/128))
  have live : Frame domain v t pc a := args.toFrame.keep held (a := a)
    (fun j lo hi => pathCounts.keep (by omega))
  have state : PathLive domain v t pc a index width size (mode.toNat%128) :=
    ⟨live, (held 9 rfl).trans args.machine, (held 8 rfl).trans args.dst,
      (held 18 rfl).trans args.len, (held 19 rfl).trans args.idx,
      (held 20 rfl).trans args.levels, (held 21 rfl).trans args.high⟩
  have priced : PathPrepared domain v t pc a index width size mode (bodyCost work
      (Compute.path (preLen+2*width+2*size) (mode.toNat%128) (mode.toNat/128))) :=
    ⟨state, (held 22 rfl).trans args.flags, buffer.trans (addr 64 (by decide)), spent, left⟩
  exact ⟨t, priced, x, n, level.trans (addr 72 (by decide)), wide.trans args.bytes,
    y, lenEq, code.read image hit args data ptr length seed len⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.HashOp

import ExecHashFrame
import WalkExecAllHashCounters

/-! Pass the span array and digest buffer to the HASH callback. Only
  a successful reply updates the counters and invokes the value writer. -/
namespace RegScript.RV64.SailProof.HashOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier WalkBatch.Preflight

def vectorArgs (op : Alu) (w : Registers) (user start : Nat) :=
  let u := put (put w 10 user) 12 (op.plus (w 2) 168)
  let u := put (put u 14 (op.plus (w 2) 136)) 11 (op.plus 0 0)
  put u 1 (address (start+255))

def vectorTotals (op : Alu) (w : Registers) (blocks calls width : Nat) :=
  let u := put (put w 10 (op.signed 32 blocks)) 11 (op.signed 32 calls)
  let t := put (put u 10 (op.plus (u 10) (w 18))) 13 width
  put t 11 (op.plus (u 11) 1)

def vectorWriter (op : Alu) (w : Registers) :=
  let u := put (put w 12 (op.plus (w 2) 136)) 10 (op.plus (w 9) 0)
  put u 11 (op.plus (w 8) 0)

structure VectorCallCode (code : List Insn) (start writer : Nat) : Prop where
  lookup : ∀ op w, runSegment code op 2 (start+248) w =
    .read 8 (op.plus (w 12) 40) fun callback =>
      let t := put w 15 callback
      if callback = 0 then .tail (address (start+353)) t else .tail (address (start+250)) t
  invokeHost : ∀ op w, runSegment code op 5 (start+250) w =
    .read 8 (op.plus (w 12) 0) fun user =>
    dispatch code.length (jalrTarget (w 15) 0) (vectorArgs op w user start)
      (runSegment code op 0)
  status : ∀ w, runSegment code rv 1 (start+255) w =
    if w 10 = 0 then .tail (address (start+354)) w else .tail (address (start+256)) w
  totals : ∀ op w, runSegment code op 7 (start+256) w =
    .read 4 (op.plus (w 9) 32) fun blocks =>
    .read 4 (op.plus (w 9) 28) fun calls =>
    .read 1 (op.plus (w 2) 1192) fun width =>
      let t := vectorTotals op w blocks calls width
      .write 4 (op.plus (w 9) 28) (op.low (t 11)) <|
      .write 4 (op.plus (w 9) 32) (op.low (t 10)) <|
        .tail (address (start+263)) t
  setup : ∀ op w, runSegment code op 3 (start+263) w =
    .tail (address (start+266)) (vectorWriter op w)
  call : Replay.callTarget code (start+266) = some (address writer)

structure VectorRequest (domain : Nat → Prop) (v w : Registers) (pc : Nat) (m : RAM)
    (start user n blocks : Nat) : Prop extends Frame domain v w pc m where
  machine : w 9 = v 10
  dst : w 8 = v 13
  blocks : w 18 = blocks
  link : w 1 = address (start+255)
  context : w 10 = user
  mode : w 11 = 0
  spans : w 12 = base v+168
  count : w 13 = n
  output : w 14 = base v+136

variable {domain : Nat → Prop} {text : List Nat} {v w t : Registers} {s : Cpu} {m a : RAM}
  {pc fuel start writer table user n blocks digestPC width : Nat} {ok : Bool}

theorem VectorCallCode.invoke (code : VectorCallCode (loadLinked text 0) start writer)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+248) w m)
    (frame : Frame domain v w pc m) (machine : w 9 = v 10) (dst : w 8 = v 13)
    (ptr : w 12 = table) (count : w 13 = n) (amount : w 18 = blocks)
    (room : table+40 < 2^64) (mapped : Mapped domain 72 table)
    (context : readLE m 8 table = user) (target : readLE m 8 (table+40) = address digestPC) :
    ∃ u, VectorRequest domain v u pc m start user n blocks ∧
      Link.AtPC text domain s (fuel+7) digestPC u m := by
  let r := put w 15 (address digestPC)
  have check : Link.AtPC text domain s (fuel+2) (start+250) r m := by
    apply hit.then_segment image (by decide)
    rw [code.lookup,ptr,show rv.plus table 40 = table+40 from Nat.mod_eq_of_lt room]
    refine Link.Reaches.load (fun i lo hi => mapped i (by omega) (by omega)) target ?_
    dsimp only
    rw [if_neg (show address digestPC ≠ 0 by unfold address origin; omega)]
    exact Link.Reaches.tail _ _ _ _
  have top := frame.stack.top
  have fits := frame.stack.fits 2
  have addr (i : Nat) (small : i ≤ 168) : rv.plus (w 2) i = base v + i := by
    rw [frame.sp]
    exact Nat.mod_eq_of_lt (by omega)
  refine ⟨vectorArgs rv r user start,
    ⟨?_,machine,dst,amount,rfl,rfl,rfl,addr 168 (by decide),count,addr 136 (by decide)⟩,?_⟩
  · unfold vectorArgs r
    iterate 6 refine Frame.put ?_ _ _ (by decide)
    exact frame
  have word : address digestPC < 2^64 := by
    rw [← target]
    exact read_fits _ _ _
  have align : address digestPC % 4 = 0 := by unfold address origin; omega
  apply check.then_segment (k := 5) image (by decide)
  rw [code.invokeHost,show r 12 = table from ptr,
    show rv.plus table 0 = table from Nat.mod_eq_of_lt (by omega),
    show r 15 = address digestPC from rfl,target_aligned word align]
  refine Link.Reaches.load (fun i lo hi => mapped i lo (by omega)) context ?_
  rw [dispatch_zero]
  exact Link.Reaches.tail _ _ _ _

private theorem VectorCallCode.record (code : VectorCallCode (loadLinked text 0) start writer)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+256) w m)
    (frame : Frame domain v w pc m) (machine : w 9 = v 10) (dst : w 8 = v 13)
    (amount : w 18 = blocks) (len : readLE m 1 (base v+1192) = width)
    (above : v 2 ≤ v 10) (room : v 10+36 ≤ 2^64) (mapped : Mapped domain 360 (v 10)) :
    ∃ u, Frame domain v u pc (hashReceipt v m 1 blocks) ∧ u 9 = v 10 ∧ u 8 = v 13 ∧
      u 13 = width ∧ Link.AtPC text domain s (fuel+7) (start+263) u (hashReceipt v m 1 blocks) := by
  have top := frame.stack.top
  let t := vectorTotals rv w (readLE m 4 (v 10+32)) (readLE m 4 (v 10+28)) width
  have held : Preserved w t := by
    unfold t vectorTotals
    iterate 4 refine Preserved.trans ?_ (.put_reg _ _ _ rfl)
    exact .put_reg _ _ _ rfl
  refine ⟨t,frame.keep held (fun i _ hi => hashReceipt.outside _ _ _ _ i (by omega)),
    machine,dst,rfl,?_⟩
  apply hit.then_segment image (by decide)
  rw [code.totals,machine,frame.sp,
    show rv.plus (v 10) 32 = v 10+32 from Nat.mod_eq_of_lt (by omega),
    show rv.plus (v 10) 28 = v 10+28 from Nat.mod_eq_of_lt (by omega),
    show rv.plus (base v) 1192 = base v+1192 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load (fun i lo hi => mapped i (by omega) (by omega)) rfl ?_
  refine Link.Reaches.load (fun i lo hi => mapped i (by omega) (by omega)) rfl ?_
  refine Link.Reaches.load (fun i lo hi => frame.stack.mapped i (by omega) (by omega)) len ?_
  have added : rv.low (t 10) = addCounter m (v 10+32) blocks := by
    rw [← amount]
    exact addCounter.word _ _ _
  exact Link.Reaches.store (addCounter.word m (v 10+28) 1)
    (.store added (.tail _ _ _ _))

theorem VectorCallCode.resume (code : VectorCallCode (loadLinked text 0) start writer)
    (layout : Layout (loadLinked text 0) start) (image : Link.Image text)
    (req : VectorRequest domain v w pc m start user n blocks)
    (ready : Ready s t (ptr (start+255))) (mem : Covers s a domain) (held : Restores w t)
    (same : ∀ i, base v+1192 ≤ i → i < v 2 → a i = m i)
    (status : t 10 = ok.toNat) (len : readLE m 1 (base v+1192) = width)
    (above : v 2 ≤ v 10) (room : v 10+36 ≤ 2^64) (mapped : Mapped domain 360 (v 10)) :
    if ok then
      ∃ u, Frame domain v u pc (hashReceipt v a 1 blocks) ∧ u 1 = address (start+268) ∧
        u 10 = v 10 ∧ u 11 = v 13 ∧ u 12 = base v+136 ∧ u 13 = width ∧
        Link.AtPC text domain s 13 writer u (hashReceipt v a 1 blocks)
    else PolicyOp.Answer text domain s v pc a false := by
  have frame := req.toFrame.resume held (a := a) (fun i lo hi => same i (by omega) hi)
  have branch : Link.AtPC text domain s 1
      (if t 10 = 0 then start+354 else start+256) t a := by
    apply image.segment (by decide) ready mem
    rw [code.status]
    split <;> exact Link.Reaches.tail _ _ _ _
  cases ok
  · change t 10 = 0 at status
    rw [if_pos status] at branch
    exact frame.answer layout image branch status
  change t 10 = 1 at status
  rw [status, if_neg (by decide)] at branch
  have top := req.stack.top
  have widthNow : readLE a 1 (base v+1192) = width :=
    (read_same _ _ (fun i lo hi => same i lo (by omega))).trans len
  obtain ⟨r,live,machine,dst,size,atSetup⟩ := code.record image branch frame
    ((held 9 (by decide) rfl).trans req.machine) ((held 8 (by decide) rfl).trans req.dst)
    ((held 18 (by decide) rfl).trans req.blocks) widthNow above room mapped
  have setup := atSetup.then_tail image (by decide) (code.setup rv r)
  have call := setup.then_tail image (by decide) (Replay.direct_call code.call _)
  have addr : rv.plus (r 2) 136 = base v+136 := by
    rw [live.sp]
    exact Nat.mod_eq_of_lt (by omega)
  refine ⟨put (vectorWriter rv r) 1 (address (start+268)),?_,rfl,?_,?_,addr,size,call⟩
  · unfold vectorWriter
    iterate 4 refine Frame.put ?_ _ _ (by decide)
    exact live
  · exact (congrArg (rv.plus · 0) machine).trans (Nat.mod_eq_of_lt (req.stack.fits 10))
  exact (congrArg (rv.plus · 0) dst).trans (Nat.mod_eq_of_lt (req.stack.fits 13))

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.HashOp

import ExecHashHeader
import ExecHashCounters

/-! Pass the span array and digest buffer to the HASH callback. Only
  a successful reply updates the counters and invokes the value writer. -/
namespace RegScript.RV64.SailProof.HashOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier WalkBatch.Preflight

def vectorArgs (op : Alu) (w : Registers) (user start : Nat) :=
  let u := put (put w 10 user) 11 (op.plus (w 2) 184)
  let u := put u 13 (op.plus (w 2) 152)
  put u 1 (address (start+238))

def vectorTotals (op : Alu) (w : Registers) (blocks calls width : Nat) :=
  let u := put (put w 10 (op.signed 32 blocks)) 11 (op.signed 32 calls)
  let t := put (put u 10 (op.plus (u 10) (w 18))) 13 (op.mask (w 19) 31)
  put (put t 13 width) 11 (op.plus (u 11) 1)

def vectorWriter (op : Alu) (w : Registers) :=
  let u := put (put w 12 (op.plus (w 2) 152)) 10 (op.plus (w 9) 0)
  put u 11 (op.plus (w 8) 0)

structure VectorCallCode (code : List Insn) (start writer : Nat) : Prop where
  lookup : ∀ op w, runSegment code op 2 (start+232) w =
    .read 8 (op.plus (w 13) 40) fun callback =>
      let t := put w 14 callback
      if callback = 0 then .tail (address (start+287)) t else .tail (address (start+234)) t
  invokeHost : ∀ op w, runSegment code op 4 (start+234) w =
    .read 8 (op.plus (w 13) 0) fun user =>
    dispatch code.length (jalrTarget (w 14) 0) (vectorArgs op w user start)
      (runSegment code op 0)
  status : ∀ w, runSegment code rv 1 (start+238) w =
    if w 10 = 0 then .tail (address (start+288)) w else .tail (address (start+239)) w
  totals : ∀ op w, runSegment code op 8 (start+239) w =
    .read 4 (op.plus (w 9) 32) fun blocks =>
    .read 4 (op.plus (w 9) 28) fun calls =>
    let width := op.plus (op.mask (w 19) 31) 1
      let t := vectorTotals op w blocks calls width
      .write 4 (op.plus (w 9) 28) (op.low (t 11)) <|
      .write 4 (op.plus (w 9) 32) (op.low (t 10)) <|
        .tail (address (start+247)) t
  setup : ∀ op w, runSegment code op 3 (start+247) w =
    .tail (address (start+250)) (vectorWriter op w)
  call : Replay.callTarget code (start+250) = some (address writer)

structure VectorRequest (domain : Nat → Prop) (v w : Registers) (pc : Nat) (m : RAM)
    (start user n blocks : Nat) : Prop extends Frame domain v w pc m where
  machine : w 9 = v 10
  dst : w 8 = v 13
  blocks : w 18 = blocks
  link : w 1 = address (start+238)
  context : w 10 = user
  spans : w 11 = base v+184
  count : w 12 = n
  output : w 13 = base v+152

variable {domain : Nat → Prop} {text : List Nat} {v w t : Registers} {s : Cpu} {m a : RAM}
  {pc fuel start writer table user n blocks digestPC width : Nat} {ok : Bool}

theorem VectorCallCode.invoke (code : VectorCallCode (loadLinked text 0) start writer)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+232) w m)
    (frame : Frame domain v w pc m) (machine : w 9 = v 10) (dst : w 8 = v 13)
    (ptr : w 13 = table) (count : w 12 = n) (amount : w 18 = blocks)
    (room : table+40 < 2^64) (mapped : Mapped domain 72 table)
    (context : readLE m 8 table = user) (target : readLE m 8 (table+40) = address digestPC) :
    ∃ u, VectorRequest domain v u pc m start user n blocks ∧ u 19 = w 19 ∧
      Link.AtPC text domain s (fuel+6) digestPC u m := by
  let r := put w 14 (address digestPC)
  have check : Link.AtPC text domain s (fuel+2) (start+234) r m := by
    apply hit.then_segment image (by decide)
    rw [code.lookup,ptr,show rv.plus table 40 = table+40 from Nat.mod_eq_of_lt room]
    refine Link.Reaches.load (fun i lo hi => mapped i (by omega) (by omega)) target ?_
    dsimp only
    rw [if_neg (show address digestPC ≠ 0 by unfold address origin; omega)]
    exact Link.Reaches.tail _ _ _ _
  have top := frame.stack.top
  have fits := frame.stack.fits 2
  have addr (i : Nat) (small : i ≤ 184) : rv.plus (w 2) i = base v + i := by
    rw [frame.sp]
    exact Nat.mod_eq_of_lt (by omega)
  refine ⟨vectorArgs rv r user start,
    ⟨?_,machine,dst,amount,rfl,rfl,addr 184 (by decide),count,addr 152 (by decide)⟩,rfl,?_⟩
  · unfold vectorArgs r
    iterate 5 refine Frame.put ?_ _ _ (by decide)
    exact frame
  have word : address digestPC < 2^64 := by
    rw [← target]
    exact read_fits _ _ _
  have align : address digestPC % 4 = 0 := by unfold address origin; omega
  apply check.then_segment (k := 4) image (by decide)
  rw [code.invokeHost,show r 13 = table from ptr,
    show rv.plus table 0 = table from Nat.mod_eq_of_lt (by omega),
    show r 14 = address digestPC from rfl,target_aligned word align]
  refine Link.Reaches.load (fun i lo hi => mapped i lo (by omega)) context ?_
  rw [dispatch_zero]
  exact Link.Reaches.tail _ _ _ _

private theorem VectorCallCode.record (code : VectorCallCode (loadLinked text 0) start writer)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+239) w m)
    (frame : Frame domain v w pc m) (machine : w 9 = v 10) (dst : w 8 = v 13)
    (amount : w 18 = blocks) (len : Width w width)
    (above : v 2 ≤ v 10) (room : v 10+36 ≤ 2^64) (mapped : Mapped domain 352 (v 10)) :
    ∃ u, Frame domain v u pc (hashReceipt v m 1 blocks) ∧ u 9 = v 10 ∧ u 8 = v 13 ∧
      u 13 = width ∧ Link.AtPC text domain s (fuel+8) (start+247) u (hashReceipt v m 1 blocks) := by
  let t := vectorTotals rv w (readLE m 4 (v 10+32)) (readLE m 4 (v 10+28)) width
  have held : Preserved w t := by
    unfold t vectorTotals
    iterate 5 refine Preserved.trans ?_ (.put_reg _ _ _ rfl)
    exact .put_reg _ _ _ rfl
  refine ⟨t,frame.keep held (fun i _ hi => hashReceipt.outside _ _ _ _ i (by omega)),
    machine,dst,rfl,?_⟩
  apply hit.then_segment image (by decide)
  rw [code.totals,machine,
    show rv.plus (v 10) 32 = v 10+32 from Nat.mod_eq_of_lt (by omega),
    show rv.plus (v 10) 28 = v 10+28 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load (fun i lo hi => mapped i (by omega) (by omega)) rfl ?_
  refine Link.Reaches.load (fun i lo hi => mapped i (by omega) (by omega)) rfl ?_
  have size : rv.plus (rv.mask (w 19) 31) 1 = width := by
    have bound : (w 19 &&& 31) ≤ 31 := Nat.and_le_right
    exact (Nat.mod_eq_of_lt (show (w 19 &&& 31)+1 < 2^64 by omega)).trans len
  dsimp only
  rw [size]
  have added : rv.low (t 10) = addCounter m (v 10+32) blocks := by
    rw [← amount]
    exact addCounter.word _ _ _
  exact Link.Reaches.store (addCounter.word m (v 10+28) 1)
    (.store added (.tail _ _ _ _))

theorem VectorCallCode.resume (code : VectorCallCode (loadLinked text 0) start writer)
    (layout : Layout (loadLinked text 0) start) (image : Link.Image text)
    (req : VectorRequest domain v w pc m start user n blocks)
    (ready : Ready s t (ptr (start+238))) (mem : Covers s a domain) (held : Restores w t)
    (same : ∀ i, base v+1224 ≤ i → i < v 2 → a i = m i)
    (status : t 10 = ok.toNat) (len : Width w width)
    (above : v 2 ≤ v 10) (room : v 10+36 ≤ 2^64) (mapped : Mapped domain 352 (v 10)) :
    if ok then
      ∃ u, Frame domain v u pc (hashReceipt v a 1 blocks) ∧ u 1 = address (start+252) ∧
        u 10 = v 10 ∧ u 11 = v 13 ∧ u 12 = base v+152 ∧ u 13 = width ∧
        Link.AtPC text domain s 14 writer u (hashReceipt v a 1 blocks)
    else PolicyOp.Answer text domain s v pc a false := by
  have frame := req.toFrame.resume held (a := a) (fun i lo hi => same i (by omega) hi)
  have branch : Link.AtPC text domain s 1
      (if t 10 = 0 then start+288 else start+239) t a := by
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
  have widthNow : Width t width := by
    unfold Width
    rw [held 19 (by decide) rfl]
    exact len
  obtain ⟨r,live,machine,dst,size,atSetup⟩ := code.record image branch frame
    ((held 9 (by decide) rfl).trans req.machine) ((held 8 (by decide) rfl).trans req.dst)
    ((held 18 (by decide) rfl).trans req.blocks) widthNow above room mapped
  have setup := atSetup.then_tail image (by decide) (code.setup rv r)
  have call := setup.then_tail image (by decide) (Replay.direct_call code.call _)
  have addr : rv.plus (r 2) 152 = base v+152 := by
    rw [live.sp]
    exact Nat.mod_eq_of_lt (by omega)
  refine ⟨put (vectorWriter rv r) 1 (address (start+252)),?_,rfl,?_,?_,addr,size,call⟩
  · unfold vectorWriter
    iterate 4 refine Frame.put ?_ _ _ (by decide)
    exact live
  · exact (congrArg (rv.plus · 0) machine).trans (Nat.mod_eq_of_lt (req.stack.fits 10))
  exact (congrArg (rv.plus · 0) dst).trans (Nat.mod_eq_of_lt (req.stack.fits 13))

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.HashOp

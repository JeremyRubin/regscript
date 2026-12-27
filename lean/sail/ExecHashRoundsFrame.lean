import ExecPolicyFrame
import RegScript.RV.Transfer
import RegScript.RV.Verifier.OperandReader

/-! The internal digest loop keeps the output buffer below the eight-byte
  counter. Its two appended descriptors point into the helper frame and
  at the caller's seed respectively. -/
namespace RegScript.RV64.SailProof.HashOp.Rounds

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {domain : Nat → Prop} {v w t : Registers} {s : Cpu} {m a : RAM}
  {text : List Nat} {pc helper fuel i : Nat}

def slots : List (Nat × Nat) :=
  [(1,120), (8,112), (9,104), (18,96), (19,88), (20,80),
    (21,72), (22,64), (23,56), (24,48), (25,40)]

def base (v : Registers) := v 2 - 128
def last (v : Registers) := v 11 + 16*v 12
def saved (v : Registers) (m : RAM) := applyStores (Spill.saves v (base v) slots) m

/-- The caller reserves two extra spans for the counter and the current node. -/
def initial (v : Registers) (m : RAM) :=
  let a := storeLE (saved v m) 8 (base v+32) 0
  let b := storeLE (storeLE a 8 (last v) (base v+32)) 8 (last v+8) (v 17)
  storeLE (storeLE b 8 (last v+16) (v 13)) 8 (last v+24) (v 14)

def appendRegs (op : Alu) (w : Registers) :=
  let shift := op.left (w 12) 4
  let t := put (put w 24 shift) 25 (op.plus (w 2) 32)
  put (put t 24 (op.plus (w 11) shift)) 22 (op.plus 0 1)

def loopRegs (op : Alu) (w : Registers) :=
  let t := put (put w 8 (op.plus (w 28) 0)) 9 (op.plus (w 16) 0)
  let t := put (put t 18 (op.plus (w 15) 0)) 19 (op.plus (w 14) 0)
  let t := put (put t 20 (op.plus (w 11) 0)) 21 (op.plus (w 10) 0)
  let width := op.addWord (w 17) (2^64-1)
  let t := put (put t 17 width) 25 (op.plus (w 25) width)
  put t 23 (op.plus (w 12) 2)

structure Layout (code : List Insn) (helper : Nat) : Prop where
  push : ∀ op v, runSegment code op 12 helper v =
    let f := op.plus (v 2) (2^64-128)
    Spill.save op v f (.tail (address (helper+12)) (put v 2 f)) slots
  append : ∀ op w, runSegment code op 10 (helper+12) w =
    let t := appendRegs op w
    .write 8 (op.plus (w 2) 32) 0 <|
    .write 8 (op.plus (t 24) 0) (t 25) <|
    .write 8 (op.plus (t 24) 8) (w 17) <|
    .write 8 (op.plus (t 24) 16) (w 13) <|
    .write 8 (op.plus (t 24) 24) (w 14) <|
      if w 15 ≥ w 16 then .tail (address (helper+52)) t else .tail (address (helper+22)) t
  setup : ∀ op w, runSegment code op 9 (helper+22) w =
    .tail (address (helper+31)) (loopRegs op w)
  done : ∀ w, runSegment code rv 1 (helper+50) w = .tail (address (helper+52)) w
  fail : ∀ op w, runSegment code op 1 (helper+51) w =
    .tail (address (helper+52)) (put w 22 (op.plus 0 0))
  result : ∀ op w, runSegment code op 1 (helper+52) w =
    .tail (address (helper+53)) (put w 10 (op.plus (w 22) 0))
  pop : Link.Epilogue code (helper+53) 128 slots

structure Stack (domain : Nat → Prop) (v : Registers) (pc : Nat) : Prop where
  fits : ∀ i, v i < 2^64
  link : v 1 = address pc
  room : 128 ≤ v 2
  mapped : Mapped domain 128 (base v)

theorem slots.inside : ∀ x ∈ slots, 40 ≤ x.2 ∧ x.2+8 ≤ 128 := by decide

theorem saved.keep {k : Nat} (room : 128 ≤ v 2) (away : k < base v+40 ∨ v 2 ≤ k) :
    saved v m k = m k := by
  apply Spill.untouched_byte
  intro x present
  have := slots.inside x present
  unfold base at *
  omega

theorem Stack.top (stack : Stack domain v pc) : base v+128 = v 2 :=
  Nat.sub_add_cancel stack.room

structure Frame (domain : Nat → Prop) (v w : Registers) (pc : Nat) (m : RAM) : Prop where
  stack : Stack domain v pc
  sp : w 2 = base v
  fixed : ∀ i, volatile i = false → i ≠ 2 → i ∉ slots.map Prod.fst → w i = v i
  stored : ∀ x ∈ slots, readLE m 8 (base v+x.2) = v x.1

theorem Frame.put (h : Frame domain v w pc m) (i x : Nat)
    (ok : volatile i = true ∨ i ∈ slots.map Prod.fst) :
    Frame domain v (RV64.put w i x) pc m := by
  refine ⟨h.stack, ?_, ?_, h.stored⟩
  · have ne : 2 ≠ i := by rintro rfl; contradiction
    exact (if_neg ne).trans h.sp
  intro j quiet sp outside
  have ne : j ≠ i := by rintro rfl; simp [quiet, outside] at ok
  exact (if_neg ne).trans (h.fixed j quiet sp outside)

/-- A callback may clobber the link register. Its saved value is on the stack. -/
theorem Frame.resume (h : Frame domain v w pc m) (regs : Restores w t)
    (same : ∀ k, base v+40 ≤ k → k < v 2 → a k = m k) : Frame domain v t pc a := by
  have := h.stack.top
  refine ⟨h.stack, (regs 2 (by decide) rfl).trans h.sp, ?_, ?_⟩
  · intro i quiet sp outside
    exact (regs i (by rintro rfl; exact outside (by decide)) quiet).trans
      (h.fixed i quiet sp outside)
  intro x mem
  have := slots.inside x mem
  exact (read_same _ _ (fun k lo hi => same k (by omega) (by omega))).trans (h.stored x mem)

theorem Frame.keep (h : Frame domain v w pc m) (regs : Preserved w t)
    (same : ∀ k, base v+40 ≤ k → k < v 2 → a k = m k) : Frame domain v t pc a :=
  h.resume (fun i _ => regs i) same

structure Active (domain : Nat → Prop) (v w : Registers) (pc : Nat) (m : RAM) (i : Nat) : Prop
    extends Frame domain v w pc m where
  output : w 8 = v 28
  stop : w 9 = v 16
  index : w 18 = i
  size : w 19 = v 14
  spans : w 20 = v 11
  machine : w 21 = v 10
  status : w 22 = 1
  count : w 23 = v 12+2
  tail : w 24 = last v
  counter : w 25 = base v+32+(v 17-1)

theorem Active.resume (h : Active domain v w pc m i) (regs : Restores w t)
    (same : ∀ k, base v+40 ≤ k → k < v 2 → a k = m k) :
    Active domain v t pc a i :=
  ⟨h.toFrame.resume regs same, (regs 8 (by decide) rfl).trans h.output,
    (regs 9 (by decide) rfl).trans h.stop, (regs 18 (by decide) rfl).trans h.index,
    (regs 19 (by decide) rfl).trans h.size, (regs 20 (by decide) rfl).trans h.spans,
    (regs 21 (by decide) rfl).trans h.machine, (regs 22 (by decide) rfl).trans h.status,
    (regs 23 (by decide) rfl).trans h.count, (regs 24 (by decide) rfl).trans h.tail,
    (regs 25 (by decide) rfl).trans h.counter⟩

theorem Active.keep (h : Active domain v w pc m i) (regs : Preserved w t)
    (same : ∀ k, base v+40 ≤ k → k < v 2 → a k = m k) :
    Active domain v t pc a i := h.resume (fun j _ => regs j) same

theorem Active.put (h : Active domain v w pc m i) (d x : Nat)
    (ok : volatile d = true ∨ d = 1) : Active domain v (RV64.put w d x) pc m i := by
  apply h.resume _ (fun _ _ _ => rfl)
  intro j ne quiet
  exact if_neg (by rintro rfl; simp [quiet,ne] at ok)

theorem Active.advance (h : Active domain v w pc m i) (j : Nat) :
    Active domain v (RV64.put w 18 j) pc m j :=
  ⟨h.toFrame.put 18 j (by decide),h.output,h.stop,rfl,h.size,h.spans,
    h.machine,h.status,h.count,h.tail,h.counter⟩

theorem initial.keep {k : Nat} (room : 128 ≤ v 2) (stack : k < base v+32 ∨ v 2 ≤ k)
    (extra : k < last v ∨ last v+32 ≤ k) : initial v m k = m k := by
  have top : base v+128 = v 2 := Nat.sub_add_cancel room
  unfold initial
  iterate 5 refine (store_outside _ _ _ _ _ (by omega)).trans ?_
  exact saved.keep room (by omega)

theorem initial.words (stack : Stack domain v pc) (above : v 2 ≤ v 11) (m : RAM) :
    readLE (initial v m) 8 (base v+32) = 0 ∧ readLE (initial v m) 8 (last v) = base v+32 ∧
    readLE (initial v m) 8 (last v+8) = v 17 ∧ readLE (initial v m) 8 (last v+16) = v 13 ∧
    readLE (initial v m) 8 (last v+24) = v 14 := by
  have := stack.top
  have := stack.fits 2
  have high : v 2 ≤ last v := by unfold last; omega
  unfold initial
  refine ⟨?_,?_,?_,?_,?_⟩
  · iterate 4 refine (Verifier.read_disjoint _ _ _ _ _ _ (by omega)).trans ?_
    exact read_store _ _ _ _ (by decide)
  · iterate 3 refine (Verifier.read_disjoint _ _ _ _ _ _ (by omega)).trans ?_
    exact read_store _ _ _ _ (by omega)
  · iterate 2 refine (Verifier.read_disjoint _ _ _ _ _ _ (by omega)).trans ?_
    exact read_store _ _ _ _ (stack.fits 17)
  · exact (Verifier.read_disjoint _ _ _ _ _ _ (by omega)).trans (read_store _ _ _ _ (stack.fits 13))
  exact read_store _ _ _ _ (stack.fits 14)

private theorem Layout.save (code : Layout (loadLinked text 0) helper) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel helper v m) (stack : Stack domain v pc) :
    let w := put v 2 (base v)
    Frame domain v w pc (saved v m) ∧
      Link.AtPC text domain s (fuel+12) (helper+12) w (saved v m) := by
  have := stack.fits 2
  have := stack.room
  have top := stack.top
  have sp : rv.plus (v 2) (2^64-128) = base v := by
    simp only [rv,add,base]
    omega
  refine ⟨⟨stack,rfl,fun i _ ne _ => if_neg ne,
    Link.saved_words (size := 128) stack.fits (fun x h => (slots.inside x h).2) (by decide)⟩,?_⟩
  apply hit.then_segment image (by decide)
  rw [code.push]
  dsimp only
  rw [sp]
  exact Link.Reaches.save (size := 128) (by omega) (fun x h => (slots.inside x h).2)
    (Link.Reaches.tail _ _ _ _)

private theorem appendRegs.fields (stack : Stack domain v pc) (room : last v+32 ≤ 2^64)
    (bound : v 12 ≤ 62) :
    let r := appendRegs rv (put v 2 (base v))
    r 24 = last v ∧ r 25 = base v+32 := by
  have := stack.top
  have := stack.fits 2
  have shift : rv.left (v 12) 4 = 16*v 12 := by
    change ((v 12) <<< 4)%2^64 = _
    rw [Nat.shiftLeft_eq]
    omega
  refine ⟨?_,Nat.mod_eq_of_lt (show base v+32 < 2^64 by omega)⟩
  change rv.plus (v 11) (rv.left (v 12) 4) = _
  rw [shift]
  unfold last at *
  exact Nat.mod_eq_of_lt (by omega)

private theorem Layout.appendSpans (code : Layout (loadLinked text 0) helper)
    (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (helper+12) (put v 2 (base v)) (saved v m))
    (frame : Frame domain v (put v 2 (base v)) pc (saved v m))
    (above : v 2 ≤ v 11) (room : last v+32 ≤ 2^64) (bound : v 12 ≤ 62) (order : v 15 < v 16) :
    let r := appendRegs rv (put v 2 (base v))
    Frame domain v r pc (initial v m) ∧
      Link.AtPC text domain s (fuel+10) (helper+22) r (initial v m) := by
  have := frame.stack.top
  have := frame.stack.fits 2
  have high : v 2 ≤ last v := by unfold last; omega
  have same (k : Nat) (lo : base v+40 ≤ k) (hi : k < v 2) : initial v m k = saved v m k := by
    unfold initial
    iterate 5 refine (store_outside _ _ _ _ _ (by omega)).trans ?_
    rfl
  refine ⟨?_,?_⟩
  · unfold appendRegs
    iterate 4 refine Frame.put ?_ _ _ (by decide)
    exact frame.keep (.refl _) same
  obtain ⟨tail,counter⟩ := appendRegs.fields frame.stack room bound
  have addr (j : Nat) (small : j ≤ 24) : rv.plus (last v) j = last v+j :=
    Nat.mod_eq_of_lt (by omega)
  apply hit.then_segment image (by decide)
  rw [code.append]
  dsimp only
  rw [tail,counter,addr 0 (by decide),addr 8 (by decide),addr 16 (by decide),
    addr 24 (by decide),Nat.add_zero,
    show rv.plus (put v 2 (base v) 2) 32 = base v+32 from counter,
    if_neg (show ¬put v 2 (base v) 15 ≥ put v 2 (base v) 16 from Nat.not_le_of_lt order)]
  iterate 5 refine Link.Reaches.store rfl ?_
  exact Link.Reaches.tail _ _ _ _

private theorem loopRegs.frame (op : Alu) (frame : Frame domain v w pc m) :
    Frame domain v (loopRegs op w) pc m := by
  unfold loopRegs
  iterate 9 refine Frame.put ?_ _ _ (by decide)
  exact frame

private theorem loopRegs.fields (op : Alu) (w : Registers) :
    let t := loopRegs op w
    t 8 = op.plus (w 28) 0 ∧ t 9 = op.plus (w 16) 0 ∧ t 18 = op.plus (w 15) 0 ∧
    t 19 = op.plus (w 14) 0 ∧ t 20 = op.plus (w 11) 0 ∧ t 21 = op.plus (w 10) 0 ∧
    t 22 = w 22 ∧ t 23 = op.plus (w 12) 2 ∧ t 24 = w 24 ∧
    t 25 = op.plus (w 25) (op.addWord (w 17) (2^64-1)) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem Layout.enter (code : Layout (loadLinked text 0) helper) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel helper v m) (stack : Stack domain v pc)
    (above : v 2 ≤ v 11) (room : last v+32 ≤ 2^64) (bound : v 12 ≤ 62)
    (low : 1 ≤ v 17) (high : v 17 ≤ 8) (order : v 15 < v 16) :
    ∃ w, Active domain v w pc (initial v m) (v 15) ∧
      Link.AtPC text domain s (fuel+31) (helper+31) w (initial v m) := by
  obtain ⟨savedFrame,savedPC⟩ := code.save image hit stack
  obtain ⟨frame,next⟩ := code.appendSpans image savedPC savedFrame above room bound order
  have ready := next.then_tail image (by decide) (code.setup rv _)
  let r := appendRegs rv (put v 2 (base v))
  have clean (j : Nat) : rv.plus (v j) 0 = v j := Nat.mod_eq_of_lt (stack.fits j)
  have := stack.top
  have := stack.fits 2
  obtain ⟨tail,counter⟩ := appendRegs.fields stack room bound
  have shift : rv.addWord (v 17) (2^64-1) = v 17-1 := by
    simp only [rv,addw,sx]
    split <;> omega
  have ptr : rv.plus (r 25) (rv.addWord (v 17) (2^64-1)) = base v+32+(v 17-1) := by
    rw [shift,show r 25 = _ from counter]
    exact Nat.mod_eq_of_lt (by omega)
  have count : rv.plus (v 12) 2 = v 12+2 := Nat.mod_eq_of_lt (by omega)
  obtain ⟨out,stop,index,size,spans,machine,status,amount,extra,endAt⟩ := loopRegs.fields rv r
  rw [show r 17 = v 17 from rfl] at endAt
  exact ⟨_,⟨loopRegs.frame rv frame,out.trans (clean 28),stop.trans (clean 16),
    index.trans (clean 15),size.trans (clean 14),spans.trans (clean 11),machine.trans (clean 10),
    status,amount.trans count,extra.trans tail,endAt.trans ptr⟩,ready⟩

private theorem Frame.answer {ok : Bool} (frame : Frame domain v w pc m)
    (code : Layout (loadLinked text 0) helper) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (helper+52) w m) (bit : w 22 = ok.toNat) :
    PolicyOp.Answer text domain s v pc m ok := by
  have next := hit.then_tail image (by decide) (code.result rv w)
  have live := frame.put 10 (rv.plus (w 22) 0) (by decide)
  have clean : rv.plus (w 22) 0 = ok.toNat := by rw [bit]; cases ok <;> rfl
  have saved : ∀ x ∈ slots, x.2+8 ≤ 128 ∧ Mapped domain 8 (base v+x.2) ∧
      readLE m 8 (base v+x.2) = v x.1 := by
    intro x mem
    have := slots.inside x mem
    exact ⟨this.2, fun k lo hi => frame.stack.mapped k (by omega) (by omega), frame.stored x mem⟩
  obtain ⟨_,regs,result,done⟩ := code.pop.run image next
    (by rw [live.sp,live.stack.top]) (live.stack.fits 2) live.stack.link
    (by decide) (by decide) (by decide) live.fixed (by rw [live.sp]; exact saved)
  exact ⟨_,_,regs,result.trans clean,done⟩

theorem Frame.fail (frame : Frame domain v w pc m) (code : Layout (loadLinked text 0) helper)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (helper+51) w m) :
    PolicyOp.Answer text domain s v pc m false :=
  (frame.put 22 _ (by decide)).answer code image
    (hit.then_tail image (by decide) (code.fail rv w)) rfl

theorem Active.success (active : Active domain v w pc m i)
    (code : Layout (loadLinked text 0) helper) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (helper+50) w m) :
    PolicyOp.Answer text domain s v pc m true :=
  active.toFrame.answer code image (hit.then_tail image (by decide) (code.done w)) active.status

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.HashOp.Rounds

import ExecPolicySizeTail

/-! write_uint checks the width before entering its 16-byte frame.
  The byte loop grows downwards from the right edge of the output.
  The other eight bytes contain the caller's return address. -/
namespace RegScript.RV64.SailProof.Uint

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def tested (op : Alu) (v : Registers) :=
  put (put v 15 (op.addWord (v 13) (2^64-9))) 16 (op.plus 0 (2^64-8))

def setup (op : Alu) (w : Registers) (sp : Nat) :=
  let t := put (put (put w 2 sp) 15 (op.plus 0 0)) 16 (op.subWord 0 (w 13))
  put (put t 17 (op.plus (w 13) (2^64-1))) 5 (op.plus sp 0)

def choose (op : Alu) (w : Registers) :=
  put (put w 6 (op.plus (w 12) 0)) 12 (op.plus (w 15) 0)

def backwards (op : Alu) (w : Registers) :=
  put (choose op w) 12 (op.plus (w 17) 0)

def target (op : Alu) (w : Registers) :=
  op.plus (w 5) (op.right (op.left (w 12) 32) 32)

def next (op : Alu) (w : Registers) :=
  let high := op.left (w 12) 32
  let count := op.plus (w 15) 1
  let t := put (put (put w 7 high) 12 (op.right (w 6) 8)) 15 count
  let t := put (put t 7 (op.right high 32)) 7 (target op w)
  put (put t 7 (op.addWord (w 16) count)) 17 (op.plus (w 17) (2^64-1))

structure Code (code : List Insn) (site writer : Nat) : Prop where
  check : ∀ op w, runSegment code op 3 site w =
    let t := tested op w
    if t 15 ≥ t 16 then .tail (address (site+5)) t else .tail (address (site+3)) t
  reject : ∀ op w, runSegment code op 2 (site+3) w =
    dispatch code.length (jalrTarget (w 1) 0) (put w 10 (op.plus 0 0)) (runSegment code op 0)
  enter : ∀ op w, runSegment code op 7 (site+5) w =
    let sp := op.plus (w 2) (2^64-16)
    .write 8 (op.plus sp 8) (w 1) (.tail (address (site+21)) (setup op w sp))
  select : ∀ op w, runSegment code op 3 (site+21) w =
    if w 14 ≠ 0 then .tail (address (site+12)) (choose op w)
    else .tail (address (site+24)) (choose op w)
  big : ∀ op w, runSegment code op 2 (site+24) w =
    .tail (address (site+12)) (put w 12 (op.plus (w 17) 0))
  digit : ∀ op w, runSegment code op 9 (site+12) w =
    let t := next op w
    .write 1 (op.plus (target op w) 0) (op.byte (w 6))
      (if t 7 = 0 then .tail (address (site+26)) t else .tail (address (site+21)) t)
  overflow : ∀ op w, runSegment code op 2 (site+26) w =
    let t := put w 12 (op.plus 0 256)
    if w 6 ≥ t 12 then .tail (address (site+32)) t else .tail (address (site+28)) t
  args : ∀ op w, runSegment code op 1 (site+28) w =
    .tail (address (site+29)) (put w 12 (op.plus (w 2) 0))
  target : Replay.callTarget code (site+29) = some (address writer)
  resume : ∀ w, runSegment code rv 1 (site+31) w = .tail (address (site+33)) w
  zero : ∀ op w, runSegment code op 1 (site+32) w =
    .tail (address (site+33)) (put w 10 (op.plus 0 0))
  pop : Link.Epilogue code (site+33) 16 [(1,8)]

structure Frame (domain : Nat → Prop) (v w : Registers) (pc : Nat) (m : RAM) : Prop where
  valid : ∀ i, v i < 2^64
  returnPC : v 1 = address pc
  mapped : Mapped domain 16 (v 2-16)
  room : 16 ≤ v 2
  sp : w 2 = v 2-16
  fixed : ∀ i, volatile i = false → i ≠ 1 → i ≠ 2 → w i = v i
  saved : readLE m 8 (v 2-16+8) = v 1

structure Write (text : List Nat) (domain : Nat → Prop) (s : Cpu) (v u : Registers)
    (pc writer ret : Nat) (m : RAM) (xs : List UInt8) : Prop extends Frame domain v u pc m where
  fits : ∀ i, u i < 2^64
  link : u 1 = address ret
  arg : u 10 = v 10
  dst : u 11 = v 11
  ptr : u 12 = v 2-16
  len : u 13 = xs.length
  value : SourceOp.Borrow domain m (v 2-16) xs
  hit : ∃ n, Link.AtPC text domain s n writer u m

variable {domain : Nat → Prop} {s back : Cpu} {v w u : Registers} {m a r : RAM}
  {text : List Nat} {pc site writer fuel n width k : Nat} {xs : List UInt8} {ok : Bool}

theorem Frame.put (frame : Frame domain v w pc m) (i x : Nat)
    (ok : volatile i = true ∨ i = 1) : Frame domain v (RV64.put w i x) pc m := by
  refine ⟨frame.valid, frame.returnPC, frame.mapped, frame.room, ?_, ?_, frame.saved⟩
  · have ne : 2 ≠ i := by rintro rfl; contradiction
    exact (if_neg ne).trans frame.sp
  intro j quiet ra sp
  have ne : j ≠ i := by rintro rfl; simp [quiet, ra] at ok
  exact (if_neg ne).trans (frame.fixed j quiet ra sp)

theorem Frame.keep (frame : Frame domain v w pc m) (regs : Preserved w u)
    (same : ∀ i, v 2-16+8 ≤ i → i < v 2 → a i = m i) : Frame domain v u pc a := by
  have := frame.room
  exact ⟨frame.valid, frame.returnPC, frame.mapped, frame.room, (regs 2 rfl).trans frame.sp,
    fun i q ra sp => (regs i q).trans (frame.fixed i q ra sp),
    (read_same _ _ (fun i lo hi => same i lo (by omega))).trans frame.saved⟩

theorem Frame.finish (frame : Frame domain v w pc m)
    (code : Code (loadLinked text 0) site writer) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (site+33) w m) (status : w 10 = ok.toNat) :
    PolicyOp.Answer text domain s v pc m ok := by
  have := frame.room
  obtain ⟨_, kept, out, done⟩ := code.pop.run image hit (by rw [frame.sp]; omega)
    (frame.valid 2) frame.returnPC (by decide) (by decide) (by decide)
    (fun i quiet sp ra => frame.fixed i quiet (by simpa using ra) sp)
    (by
      intro x member
      obtain rfl := List.mem_singleton.mp member
      rw [frame.sp]
      exact ⟨by decide, fun i lo hi => frame.mapped i (by omega) (by omega), frame.saved⟩)
  exact ⟨_, _, kept, out.trans status, done⟩

theorem Code.finish (code : Code (loadLinked text 0) site writer)
    (image : Link.Image text) (call : Write text domain s v u pc writer (site+31) m xs)
    (result : Batch.CallResult text domain back u (site+31) r ok)
    (same : ∀ i, u 2 ≤ i → i < v 2 → r i = m i) :
    PolicyOp.Answer text domain back v pc r ok := by
  obtain ⟨_, t, held, status, hit⟩ := result
  have frame := call.toFrame.keep held (a := r)
    (fun i lo hi => same i (by rw [call.sp]; omega) hi)
  exact frame.finish code image (hit.then_tail image (by decide) (code.resume t)) status

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Uint

import ExecPolicySizeTail

/-! write_uint checks the width before entering its 16-byte frame.
  The byte loop grows downwards from the right edge of the output.
  The other eight bytes contain the caller's return address. -/
namespace RegScript.RV64.SailProof.Uint

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def tested (op : Alu) (v : Registers) :=
  put (put v 14 (op.addWord (v 13) (2^64-9))) 15 (op.plus 0 (2^64-8))

def setup (op : Alu) (w : Registers) (sp : Nat) :=
  let shifted := op.left (w 13) 32
  let width := op.right shifted 32
  let stop := op.plus sp (2^64-1)
  let t := put (put (put w 2 sp) 13 shifted) 13 width
  put (put t 14 stop) 15 (op.plus stop width)

def next (op : Alu) (w : Registers) :=
  let t := put w 16 (op.plus (w 12) 0)
  put (put t 15 (op.plus (w 15) (2^64-1))) 12 (op.right (w 12) 8)

structure Code (code : List Insn) (site writer : Nat) : Prop where
  check : ∀ op w, runSegment code op 3 site w =
    let t := tested op w
    if t 14 ≥ t 15 then .tail (address (site+5)) t else .tail (address (site+3)) t
  reject : ∀ op w, runSegment code op 2 (site+3) w =
    dispatch code.length (jalrTarget (w 1) 0) (put w 10 (op.plus 0 0)) (runSegment code op 0)
  enter : ∀ op w, runSegment code op 6 (site+5) w =
    let sp := op.plus (w 2) (2^64-16)
    .write 8 (op.plus sp 8) (w 1) (.tail (address (site+11)) (setup op w sp))
  digit : ∀ op w, runSegment code op 5 (site+11) w =
    let t := next op w
    .write 1 (op.plus (w 15) 0) (op.byte (w 12))
      (if t 15 ≠ w 14 then .tail (address (site+11)) t else .tail (address (site+16)) t)
  overflow : ∀ op w, runSegment code op 2 (site+16) w =
    let t := put w 12 (op.plus 0 256)
    if w 16 ≥ t 12 then .tail (address (site+22)) t else .tail (address (site+18)) t
  args : ∀ op w, runSegment code op 1 (site+18) w =
    .tail (address (site+19)) (put w 12 (op.plus (w 2) 0))
  target : Replay.callTarget code (site+19) = some (address writer)
  resume : ∀ w, runSegment code rv 1 (site+21) w = .tail (address (site+23)) w
  zero : ∀ op w, runSegment code op 1 (site+22) w =
    .tail (address (site+23)) (put w 10 (op.plus 0 0))
  pop : Link.Epilogue code (site+23) 16 [(1,8)]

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
    (hit : Link.AtPC text domain s fuel (site+23) w m) (status : w 10 = ok.toNat) :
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
    (image : Link.Image text) (call : Write text domain s v u pc writer (site+21) m xs)
    (result : Batch.CallResult text domain back u (site+21) r ok)
    (same : ∀ i, u 2 ≤ i → i < v 2 → r i = m i) :
    PolicyOp.Answer text domain back v pc r ok := by
  obtain ⟨_, t, held, status, hit⟩ := result
  have frame := call.toFrame.keep held (a := r)
    (fun i lo hi => same i (by rw [call.sp]; omega) hi)
  exact frame.finish code image (hit.then_tail image (by decide) (code.resume t)) status

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Uint

import ExecSliceWriteCode
import ExecPolicySizeTail

/-! Both sources enter the same writer with their exact span. A failed
  queue push takes the same epilogue as a successful register write. -/
namespace RegScript.RV64.SailProof.SliceOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {domain : Nat → Prop} {v w t u : Registers} {s back : Cpu} {m r : RAM}
  {text : List Nat} {pc slice writer fuel p pos : Nat} {f : ReleaseSliceFields.Fields}
  {xs program : List UInt8} {ok : Bool}

structure Write (text : List Nat) (domain : Nat → Prop) (s : Cpu) (v u : Registers)
    (pc writer ret : Nat) (m : RAM) (p : Nat) (xs : List UInt8) : Prop
    extends Frame domain v u pc m where
  fits : ∀ i, u i < 2^64
  link : u 1 = address ret
  arg : u 10 = v 10
  dst : u 11 = v 13
  ptr : u 12 = p
  len : u 13 = xs.length
  value : SourceOp.Borrow domain m p xs
  hit : ∃ n, Link.AtPC text domain s n writer u m

theorem WriteCode.prepare (code : WriteCode (loadLinked text 0) slice writer)
    (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (slice+225) w m)
    (frame : Frame domain v w pc m)
    (arg : w 10 = rv.plus (v 10) 0) (index : w 11 = rv.plus (v 13) 0)
    (ptr : w 12 = p) (len : w 13 = rv.plus xs.length 0)
    (value : SourceOp.Borrow domain m p xs) :
    ∃ u, Write text domain s v u pc writer (slice+227) m p xs := by
  have call := hit.then_tail image (by decide) (Replay.direct_call code.call w)
  have held := frame.put 1 (address (slice+227)) (by decide)
  have := value.room
  refine ⟨_, held, PolicyOp.Size.AtWord.fits call frame.stack.fits ?_, rfl,
    arg.trans (Nat.mod_eq_of_lt (frame.stack.fits 10)),
    index.trans (Nat.mod_eq_of_lt (frame.stack.fits 13)), ptr,
    len.trans (Nat.mod_eq_of_lt (by omega)), value, _, call⟩
  intro i other
  exact held.fixed i (by simp [volatile]; omega) (by omega) (by simp [slots]; omega)

theorem WriteCode.fromStack (code : WriteCode (loadLinked text 0) slice writer)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (slice+221) w m)
    (active : Active domain v w pc m) (size : w 19 = xs.length)
    (value : SourceOp.Borrow domain m (base v) xs) :
    ∃ u, Write text domain s v u pc writer (slice+227) m (base v) xs := by
  have args := hit.then_tail image (by decide) (code.scalar rv w)
  have := active.stack.top
  have := active.stack.fits 2
  have clean : rv.plus (w 2) 0 = base v := by
    rw [active.sp]
    exact Nat.mod_eq_of_lt (by omega)
  refine code.prepare image args ?_ (congrArg (rv.plus · 0) active.machine)
    (congrArg (rv.plus · 0) active.dest) clean (congrArg (rv.plus · 0) size) value
  unfold writeArgs
  iterate 4 refine Frame.put ?_ _ _ (by decide)
  exact active.toFrame

theorem WriteCode.finish (code : WriteCode (loadLinked text 0) slice writer)
    (layout : Layout (loadLinked text 0) slice) (image : Link.Image text)
    (write : Write text domain s v u pc writer (slice+227) m p xs)
    (result : Batch.CallResult text domain back u (slice+227) r ok)
    (same : ∀ i, u 2 ≤ i → i < v 2 → r i = m i) :
    PolicyOp.Answer text domain back v pc r ok := by
  obtain ⟨_, t, held, status, hit⟩ := result
  have frame := write.toFrame.keep held (a := r) (fun i lo hi => same i (by rw [write.sp]; omega) hi)
  exact frame.answer layout image (hit.then_tail image (by decide) (code.resume t)) status

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.SliceOp

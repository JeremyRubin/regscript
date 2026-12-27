import ExecSliceRangeCode
import ExecSliceWriteCode

/-! A scalar slice supplies the decoded selector to rs_source and
  places its returned span just below the saved-register area. -/
namespace RegScript.RV64.SailProof.SliceOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseSliceFields

def sourceArgs (op : Alu) (w : Registers) :=
  put (put w 12 (op.plus (w 2) 256)) 10 (op.plus (w 9) 0)

structure SourceCode (code : List Insn) (slice source : Nat) : Prop where
  args : ∀ op w, runSegment code op 4 (slice+153) w =
    runSegment code op 2 (slice+155) (sourceArgs op w)
  call : Replay.callTarget code (slice+155) = some (address source)
  room : address (slice+157) < 2^64

variable {domain : Nat → Prop} {v w : Registers} {s : Cpu} {m : RAM} {text : List Nat}
  {pc slice writer source fuel pos : Nat} {f : Fields}

theorem SourceCode.invoke (code : SourceCode (loadLinked text 0) slice source)
    (write : WriteCode (loadLinked text 0) slice writer) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (slice+122) w m)
    (live : Charged domain v w pc m f pos) (scalar : f.program = false)
    (room : v 10+352 ≤ 2^64) :
    ∃ u n, Charged domain v u pc m f pos ∧ u 10 = v 10 ∧ u 12 = base v+256 ∧
      SourceOp.Args u (slice+157) f.selector ∧ Link.AtPC text domain s n source u m := by
  have mode := write.mode w
  rw [live.program, scalar, if_pos (by decide)] at mode
  have args := code.args rv w
  rw [Replay.direct_call code.call] at args
  let u := put (sourceArgs rv w) 1 (address (slice+157))
  have active : Active domain v u pc m := by
    unfold u sourceArgs
    iterate 3 refine Active.put ?_ _ _ (by decide)
    exact live.toActive
  have machine : u 10 = v 10 := by
    change rv.plus (w 9) 0 = _
    rw [live.machine]
    exact Nat.mod_eq_of_lt (live.stack.fits 10)
  have := live.stack.top
  have := live.stack.fits 2
  have ptr : u 12 = base v+256 := by
    change rv.plus (w 2) 256 = _
    rw [live.sp]
    exact Nat.mod_eq_of_lt (by omega)
  exact ⟨u, _, ⟨active, ⟨live.width, live.length, live.start, live.selector, live.bytes,
    live.program⟩, live.amount⟩, machine, ptr,
    ⟨rfl, code.room, live.selector, by rw [machine]; exact room, by omega⟩,
    (hit.then_tail image (by decide) mode).then_tail image (by decide) args⟩

theorem RangeCode.reject (code : RangeCode (loadLinked text 0) slice)
    (layout : Layout (loadLinked text 0) slice) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (slice+157) w m)
    (active : Active domain v w pc m) (zero : w 10 = 0) :
    PolicyOp.Answer text domain s v pc m false := by
  have test := code.source w
  rw [if_pos zero] at test
  exact active.toFrame.answer layout image (hit.then_tail image (by decide) test) zero

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.SliceOp

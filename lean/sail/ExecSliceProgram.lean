import ExecSliceWrite
import ExecSliceChargeCode

/-! PROGRAM checks against the whole decoded leaf. The borrowed span
  ends at or before the last mapped byte, even for indexed accesses. -/
namespace RegScript.RV64.SailProof.SliceOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {domain : Nat → Prop} {v w t u : Registers} {s back : Cpu} {m r : RAM}
  {text : List Nat} {pc slice writer fuel p pos : Nat} {f : ReleaseSliceFields.Fields}
  {xs program : List UInt8} {ok : Bool}

theorem borrowSpan {n : Nat} (wire : SourceOp.Borrow domain m p program)
    (fits : pos+n ≤ program.length) :
    SourceOp.Borrow domain m (p+pos) ((program.drop pos).take n) := by
  have := wire.room
  have size : ((program.drop pos).take n).length = n := by
    rw [List.length_take, List.length_drop, Nat.min_eq_left (by omega)]
  refine ⟨by omega, fun i lo hi => wire.mapped i (by omega) (by omega), ?_⟩
  intro i b found
  have := (List.getElem?_eq_some_iff.mp found).choose
  rw [List.getElem?_take, if_pos (by omega), List.getElem?_drop] at found
  rw [Nat.add_assoc]
  exact wire.bytes _ b found

theorem WriteCode.fromProgram (code : WriteCode (loadLinked text 0) slice writer)
    (layout : Layout (loadLinked text 0) slice) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (slice+199) w m)
    (live : Charged domain v w pc m f pos)
    (mode : f.program = true) (bound : pos+f.length < 2^23)
    (room : v 10+352 ≤ 2^64) (mapped : Mapped domain 352 (v 10))
    (data : readLE m 8 (v 10+72) = p) (size : readLE m 8 (v 10+80) = program.length)
    (wire : SourceOp.Borrow domain m p program) :
    if pos+f.length ≤ program.length then
      ∃ u, Write text domain s v u pc writer (slice+329) m (p+pos) ((program.drop pos).take f.length)
    else PolicyOp.Answer text domain s v pc m false := by
  have test := code.mode w
  rw [live.program, mode, if_neg (by decide)] at test
  have first := hit.then_tail image (by decide) test
  let t := spanEnd rv w program.length
  have check : Link.AtPC text domain s (fuel+1+5)
      (if pos+f.length ≤ program.length then slice+205 else slice+222) t m := by
    apply first.then_segment image (by decide)
    rw [code.bounds, live.machine,
      show rv.plus (v 10) 80 = v 10+80 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun i lo hi => mapped i (by omega) (by omega)) size ?_
    have endPos : t 11 = pos+f.length := by
      change rv.right (rv.left (rv.plus (w 22) (w 20)) 32) 32 = _
      rw [live.start, live.length,
        show rv.plus pos f.length = pos + f.length from Nat.mod_eq_of_lt (by omega)]
      exact zext (by omega)
    dsimp only
    unfold t at endPos
    rw [endPos]
    split <;> split <;> first | exact Link.Reaches.tail _ _ _ _ | omega
  have active : Active domain v t pc m :=
    (((live.toActive.put 10 _ (by decide)).put 11 _ (by decide)).put 11 _ (by decide)).put 11 _ (by decide)
  split
  · rename_i fits
    rw [if_pos fits] at check
    let z := spanArgs rv t p
    have args : Link.AtPC text domain s (fuel+1+5+9) (slice+327) z m := by
      apply check.then_segment image (by decide)
      rw [code.program, active.machine,
        show rv.plus (v 10) 72 = v 10+72 from Nat.mod_eq_of_lt (by omega)]
      exact Link.Reaches.load (fun i lo hi => mapped i (by omega) (by omega)) data
        (Link.Reaches.tail _ _ _ _)
    have := wire.room
    have ptr : z 12 = p+pos := by
      change rv.plus p (rv.right (rv.left (w 22) 32) 32) = _
      rw [live.start, zext (by omega)]
      exact Nat.mod_eq_of_lt (by omega)
    have len : t 20 = ((program.drop pos).take f.length).length := by
      rw [List.length_take, List.length_drop, Nat.min_eq_left (by omega)]
      exact live.length
    have size : z 13 = rv.plus ((program.drop pos).take f.length).length 0 := by
      change rv.right (rv.left (t 20) 32) 32 = _
      rw [← len, show t 20 = f.length from live.length, zext (by omega)]
      exact (Nat.mod_eq_of_lt (by omega)).symm
    refine code.prepare image args ?_ (congrArg (rv.plus · 0) active.machine)
      (congrArg (rv.plus · 0) active.dest) ptr size (borrowSpan wire fits)
    unfold z spanArgs
    iterate 8 refine Frame.put ?_ _ _ (by decide)
    exact active.toFrame
  rename_i bad
  rw [if_neg bad] at check
  exact active.toFrame.abort layout image check

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.SliceOp

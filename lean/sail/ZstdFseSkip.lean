import VerifierFetch
import ZstdFseSkipBits
import ZstdFseSkipVerifier

/-! Execute one zero-frequency skip. An exhausted reservoir and alphabet
  overflow use different failure PCs. A skip of three strictly increases
  the symbol count before the next iteration. No path writes RAM. -/
namespace RegScript.RV64.SailProof.ZstdOp.Fse

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

variable {text : List Nat} {domain : Nat → Prop} {s : Cpu} {m : RAM}
  {w r : Registers} {fuel start : Nat}

private theorem SkipCode.prepare (code : SkipCode (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+166) w m)
    (h : SkipInput domain w) :
    if w 30 < 2 ∧ (w 9 = 0 ∨ w 21 = 0) then
      Link.AtPC text domain s (fuel+10) (start+21) (put w 11 0) m
    else ∃ r, SkipLoaded w m r ∧ Link.AtPC text domain s (fuel+10) (start+176) r m := by
  have cached := code.cached rv w
  rw [h.one] at cached
  by_cases few : w 30 < 2
  · rw [if_neg (by omega)] at cached
    have first := hit.then_tail image (by decide) cached
    have empty := code.empty rv w
    dsimp only at empty
    by_cases eof : w 9 = 0
    · rw [if_pos eof] at empty
      rw [if_pos ⟨few, Or.inl eof⟩]
      have stop := (first.then_tail image (by decide) empty).weaken 7
      rw [show 7+(fuel+1+2) = fuel+10 by omega] at stop
      exact stop
    rw [if_neg eof] at empty
    have second := first.then_tail image (by decide) empty
    have null := code.null rv (put w 11 0)
    rw [show put w 11 0 21 = w 21 from rfl] at null
    by_cases zero : w 21 = 0
    · rw [if_pos zero] at null
      rw [if_pos ⟨few, Or.inr zero⟩]
      have stop := (second.then_tail image (by decide) null).weaken 6
      rw [show 6+(fuel+1+2+1) = fuel+10 by omega] at stop
      exact stop
    rw [if_neg zero] at null
    rw [if_neg (by omega)]
    obtain ⟨mapped,room⟩ := h.input few eof zero
    refine ⟨_, SkipLoaded.read h few eof room, ?_⟩
    have ready := second.then_tail image (by decide) null
    apply ready.then_segment image (k := 6) (by decide)
    rw [code.load,show put w 11 0 21 = w 21 from rfl,
      show rv.plus (w 21) 0 = w 21 from Nat.mod_eq_of_lt h.ptr]
    exact Link.Reaches.load mapped rfl (Link.Reaches.tail _ _ _ _)
  rw [if_pos (by omega)] at cached
  rw [if_neg (by omega)]
  have ready := (hit.then_tail image (by decide) cached).weaken 9
  rw [show 9+(fuel+1) = fuel+10 by omega] at ready
  exact ⟨w, SkipLoaded.cached h few, ready⟩

private theorem SkipCode.consume (code : SkipCode (loadLinked text 0) start)
    (image : Link.Image text) (h : SkipInput domain w) (loaded : SkipLoaded w m r)
    (hit : Link.AtPC text domain s fuel (start+176) r m)
    (present : ¬(w 30 < 2 ∧ (w 9 = 0 ∨ w 21 = 0))) :
    ∃ t, SkipResult w m t ∧
      Link.AtPC text domain s (fuel+7) (start+skipExit w m) t m := by
  have count := code.count rv r
  dsimp only at count
  obtain ⟨field,sum⟩ := loaded.count h
  have limit := loaded.kept 15 (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [sum,limit] at count
  by_cases full : skipWord w m % 4 + w 22 ≥ w 15
  · have exit : skipExit w m = 20 := by rw [skipExit,if_neg present,if_pos full]
    rw [if_pos full] at count
    have stop := (hit.then_tail image (by decide) count).weaken 4
    rw [show 4+(fuel+3) = fuel+7 by omega] at stop
    refine ⟨_,loaded.overflow exit,?_⟩
    rw [exit]
    exact stop
  rw [if_neg full] at count
  have updated := hit.then_tail image (by decide) count
  have exit : skipExit w m = if skipWord w m % 4 = 3 then 166 else 163 := by
    rw [skipExit,if_neg present,if_neg full]
  have shift := code.shift rv (skipCount rv r)
  dsimp only at shift
  have three := loaded.kept 6 (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [field,show skipCount rv r 6 = r 6 from rfl,three,h.three] at shift
  refine ⟨_,loaded.finish h full exit,?_⟩
  rw [exit]
  split
  · rw [if_pos (by assumption)] at shift
    have again := (updated.then_tail image (by decide) shift).weaken 1
    rw [show 1+(fuel+3+3) = fuel+7 by omega] at again
    exact again
  rw [if_neg (by assumption)] at shift
  exact (updated.then_tail image (by decide) shift).then_tail image (by decide) (code.done rv _)

theorem zstdFseSkip (hit : Link.AtPC Verifier.text domain s fuel (ZstdPC.readFse+166) w m)
    (h : SkipInput domain w) :
    ∃ t, SkipResult w m t ∧
      Link.AtPC Verifier.text domain s (fuel+17) (ZstdPC.readFse+skipExit w m) t m := by
  have step := zstd_fse_skip.prepare verifier_image hit h
  split at step
  · rename_i exhausted
    have exit : skipExit w m = 21 := by rw [skipExit,if_pos exhausted]
    have ready := step.weaken 7
    rw [show 7+(fuel+10) = fuel+17 by omega] at ready
    refine ⟨put w 11 0,⟨?_,fun _ => rfl,by omega,by omega,by omega⟩,?_⟩
    · intro i _ ne _ _ _ _
      rw [put, if_neg ne]
    rw [exit]
    exact ready
  obtain ⟨r,loaded,ready⟩ := step
  exact zstd_fse_skip.consume verifier_image h loaded ready (by assumption)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Fse

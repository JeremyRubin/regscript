import RegScript.ZstdEntropy
import ZstdFseLoopSkip
import ZstdFseWireRead

/-! The zero-frequency loop consumes the same sequence of two-bit
  fields as zeroRun. Repeated threes leave enough fuel for the final
  field because every successful machine step stays below the alphabet. -/
namespace RegScript.RV64.SailProof.ZstdOp.Fse

open Zstd

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

variable {input : ByteArray} {base pos n : Nat} {w t u : Registers} {a : RAM}

/-- Exactly one extra byte is needed when fewer than two bits remain. -/
private theorem readSkip (out : SkipResult w a t) (cursor : BitCursor input base pos w a)
    (ok : skipExit w a = 163 ∨ skipExit w a = 166) :
    forward bitRead input pos 2 = some (skipWord w a % 4) ∧
      BitCursor input base (pos+2) t a := by
  obtain ⟨_,bits,avail,next⟩ := out.values ok
  have ready := out.success ok
  let bytes := if w 30 < 2 then 1 else 0
  have posSize : bytes ≤ w 9 := by
    by_cases few : w 30 < 2
    · have live : w 9 ≠ 0 := by
        intro eof
        have : skipExit w a = 21 := by rw [skipExit,if_pos ⟨few,Or.inl eof⟩]
        omega
      simp only [bytes,if_pos few]
      omega
    simp [bytes,few]
  have advance : t 21 = w 21 + bytes := by rw [next]; unfold bytes; split <;> rfl
  have enough : 2 ≤ w 30 + 8*bytes := by unfold bytes; split <;> omega
  have width : t 30 = w 30 + 8*bytes - 2 := by rw [avail]; unfold bytes; split <;> omega
  have value : readLE a bytes (w 21) * 2^w 30 + w 18 = skipWord w a := by
    unfold bytes skipWord
    split
    · rfl
    simp [readLE]
  have field := cursor.read (n := bytes) (width := 2) posSize enough
  dsimp only at field
  rw [value] at field
  obtain ⟨room,low,high⟩ := field
  constructor
  · rw [forward, show input.size * 8 = 8 * input.size by omega, guard, if_pos room]
    exact congrArg some low.symm
  apply cursor.advance (n := bytes) (width := 2) posSize advance _ _ ready.cached
  · rw [bits,width]; exact high
  · have := ready.endPtr
    omega
  omega

private theorem stopCursor (cursor : BitCursor input base pos t a) :
    BitCursor input base pos (put t 13 (t 22)) a :=
  ⟨cursor.fits,cursor.left,cursor.next,cursor.position,cursor.cached,cursor.bits,cursor.bytes⟩

private theorem SkipRun.withFuel (run : SkipRun w a u)
    (cursor : BitCursor input base pos w a) (alphabet : w 15 = n)
    (fuel : Nat) (enough : n ≤ w 22 + fuel) :
    ∃ stop, zeroRun bitRead input pos fuel = some (u 13 - w 22,stop) ∧
      BitCursor input base stop u a ∧ u 13 < n ∧ w 22 ≤ u 13 := by
  induction run generalizing pos fuel with
  | @done w a t out last =>
    have ok := Or.inl (b := skipExit w a = 166) last
    have bound := (out.success ok).bound
    have limit := out.kept 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have count := (out.values ok).1
    have short : skipWord w a % 4 < 3 := by
      unfold skipExit at last
      repeat' split at last
      all_goals omega
    obtain ⟨read,after⟩ := readSkip out cursor ok
    refine ⟨pos+2,?_,stopCursor after,show t 22 < n by omega,show w 22 ≤ t 22 by omega⟩
    cases fuel with
    | zero => omega
    | succ k =>
      change zeroRun _ _ _ _ = some (t 22 - w 22,_)
      rw [zeroRun,read,count,Nat.add_sub_cancel]
      simp only [bind,Option.bind_some,if_pos short]
      rfl
  | @more w a t u out next _ ih =>
    have ok := Or.inr (a := skipExit w a = 163) next
    have bound := (out.success ok).bound
    have limit := out.kept 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have count := (out.values ok).1
    have three : skipWord w a % 4 = 3 := by
      unfold skipExit at next
      repeat' split at next
      all_goals omega
    obtain ⟨read,after⟩ := readSkip out cursor ok
    cases fuel with
    | zero => omega
    | succ k =>
      obtain ⟨stop,tail,cursor',small,mono⟩ := ih after (limit.trans alphabet) k (by omega)
      refine ⟨stop,?_,cursor',small,by omega⟩
      rw [zeroRun,read,three]
      simp only [bind,Option.bind_some,show ¬(3:Nat)<3 by decide,if_false,tail]
      rw [show 3 + (u 13 - t 22) = u 13 - w 22 by omega]
      rfl

theorem SkipRun.wire (run : SkipRun w a u)
    (cursor : BitCursor input base pos w a) (alphabet : w 15 = n) :
    ∃ stop, zeroRun bitRead input pos n = some (u 13 - w 22, stop) ∧
      BitCursor input base stop u a ∧ u 13 < n ∧ w 22 ≤ u 13 :=
  run.withFuel cursor alphabet n (by omega)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Fse

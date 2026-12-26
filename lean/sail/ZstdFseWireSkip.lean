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

private def skipBytes (w : Registers) := if w 30 < 2 then 1 else 0

/-- Exactly one extra byte is needed when fewer than two bits remain.
    This read also happens when the field exceeds the alphabet bound. -/
private theorem skipField (cursor : BitCursor input base pos w a)
    (live : w 30 < 2 → w 9 ≠ 0) :
    skipBytes w ≤ w 9 ∧ 2 ≤ w 30 + 8 * skipBytes w ∧
      forward bitRead input pos 2 = some (skipWord w a % 4) ∧
      skipWord w a / 4 = bitRead input (pos+2) (w 30 + 8 * skipBytes w - 2) := by
  have posSize : skipBytes w ≤ w 9 := by
    unfold skipBytes
    split <;> omega
  have enough : 2 ≤ w 30 + 8 * skipBytes w := by unfold skipBytes; split <;> omega
  have value : readLE a (skipBytes w) (w 21) * 2^w 30 + w 18 = skipWord w a := by
    unfold skipBytes skipWord
    split
    · rfl
    simp [readLE]
  have field := cursor.read (n := skipBytes w) (width := 2) posSize enough
  dsimp only at field
  rw [value] at field
  obtain ⟨room,low,high⟩ := field
  refine ⟨posSize,enough,?_,high⟩
  rw [forward, show input.size * 8 = 8 * input.size by omega, guard, if_pos room]
  exact congrArg some low.symm

private theorem readSkip (out : SkipResult w a t) (cursor : BitCursor input base pos w a)
    (ok : skipExit w a = 163 ∨ skipExit w a = 166) :
    forward bitRead input pos 2 = some (skipWord w a % 4) ∧
      BitCursor input base (pos+2) t a := by
  obtain ⟨_,bits,avail,next⟩ := out.values ok
  have ready := out.success ok
  have live : w 30 < 2 → w 9 ≠ 0 := by
    intro few eof
    have : skipExit w a = 21 := by rw [skipExit,if_pos ⟨few,Or.inl eof⟩]
    omega
  obtain ⟨posSize,enough,read,high⟩ := skipField cursor live
  have advance : t 21 = w 21 + skipBytes w := by rw [next]; unfold skipBytes; split <;> rfl
  have width : t 30 = w 30 + 8 * skipBytes w - 2 := by rw [avail]; unfold skipBytes; split <;> omega
  refine ⟨read,?_⟩
  apply cursor.advance (n := skipBytes w) (width := 2) posSize advance _ _ ready.cached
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

private theorem firstSkip {fuel k last skip : Nat}
    (read : forward bitRead input pos 2 = some skip)
    (ok : zeroRun bitRead input pos (fuel+1) = some (k,last)) :
    skip ≤ k ∧ (skip = 3 → zeroRun bitRead input (pos+2) fuel = some (k-3,last)) := by
  rw [zeroRun,read] at ok
  simp only [bind,Option.bind_some] at ok
  split at ok
  · change some (skip,pos+2) = some (k,last) at ok
    have := (Prod.mk.inj (Option.some.inj ok)).1
    exact ⟨by omega, fun eq => by omega⟩
  cases next : zeroRun bitRead input (pos+2) fuel with
  | none => rw [next] at ok; contradiction
  | some pair =>
    obtain ⟨rest,stop⟩ := pair
    rw [next] at ok
    change some (skip+rest,stop) = some (k,last) at ok
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ok)
    refine ⟨by omega,?_⟩
    intro three
    rw [show skip+rest-3 = rest by omega]

/-- A short read has no wire parse. If a skip fills or exceeds the
    alphabet, any completed wire run also fails the distribution guard. -/
theorem SkipFault.wire (bad : SkipFault w a) (cursor : BitCursor input base pos w a)
    (alphabet : w 15 = n) (posPtr : 0 < w 21) (fuel : Nat) :
    ∀ k last, zeroRun bitRead input pos fuel = some (k,last) → n ≤ w 22 + k := by
  induction bad generalizing pos fuel with
  | @bounds w a last =>
    have invalid : skipWord w a % 4 + w 22 ≥ w 15 := by
      unfold skipExit at last
      repeat' split at last
      all_goals omega
    have live : w 30 < 2 → w 9 ≠ 0 := by
      intro few eof
      rw [skipExit,if_pos ⟨few,Or.inl eof⟩] at last
      contradiction
    have read := (skipField cursor live).2.2.1
    intro k stop ok
    cases fuel with
    | zero => contradiction
    | succ fuel =>
      have := (firstSkip read ok).1
      omega
  | @short w a last =>
    have missing : w 30 < 2 ∧ w 9 = 0 := by
      unfold skipExit at last
      repeat' split at last
      all_goals omega
    have := cursor.position
    have read : forward bitRead input pos 2 = none := by
      rw [forward,guard,if_neg (by omega)]
      rfl
    intro k stop ok
    cases fuel with
    | zero => contradiction
    | succ fuel => rw [zeroRun,read] at ok; contradiction
  | @more w a t out next _ ih =>
    have ok := Or.inr (a := skipExit w a = 163) next
    have count := (out.values ok).1
    have ptr := (out.success ok).ptr
    have limit := out.kept 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have three : skipWord w a % 4 = 3 := by
      unfold skipExit at next
      repeat' split at next
      all_goals omega
    obtain ⟨read,after⟩ := readSkip out cursor ok
    intro k stop parsed
    cases fuel with
    | zero => contradiction
    | succ fuel =>
      obtain ⟨lo,tail⟩ := firstSkip read parsed
      have := ih after (limit.trans alphabet) (by omega) fuel (k-3) stop (tail three)
      omega

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Fse

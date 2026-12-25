import ExecPolicyUnpackUnsigned
import ExecPolicyUnpackCompare
import ExecPolicyUnpackFinish

/-! All three valid UNPACK formats end at the same word writer.
  A malformed representation fails before charging, even if a
  provisional signed value has already been decoded into scratch. -/
namespace RegScript.RV64.SailProof.PolicyOp.Unpack

noncomputable section

set_option maxRecDepth 1024
set_option maxHeartbeats 120000

open Verifier WalkBatch WalkBatch.Preflight.Replay CSource.Charge

variable {text : List Nat} {domain : Nat → Prop} {s : Cpu} {v w : Registers} {m a : RAM}
  {pc policy word decode encode fuel p : Nat} {format : UInt8} {xs : Bytes} {work : Work}

private theorem signedModel :
    ReleaseWords.unpack 0 xs =
      match VM.CPolicyWord.decodeBits xs with
      | none => none
      | some x => if xs = VM.CPolicyEncode.encodeBits x then some x else none := by
  cases step : VM.CPolicyWord.decodeBits xs with
  | none => simp [ReleaseWords.unpack, step]
  | some x =>
    simp [ReleaseWords.unpack, step, guard]
    split <;> rfl

private theorem Signed.run (code : Signed (loadLinked text 0) policy decode encode)
    (layout : Layout (loadLinked text 0) policy) (image : Link.Image text)
    (decoder : Decode text decode) (encoder : Encode text encode)
    (hit : Link.AtPC text domain s fuel (policy+1076) w m)
    (live : Live domain v w pc m) (span : Pair.Span domain v m 16 p xs)
    (retained : Pair.Retained v p xs) :
    Link.ThroughMemory text domain (fun back => ∃ z, Scratch v z m ∧
      Converted text domain back v pc policy z (packFee xs.length) (ReleaseWords.unpack 0 xs)) s := by
  obtain ⟨z, changes, run⟩ := code.number layout image decoder encoder hit live span
  rw [signedModel]
  cases decoded : VM.CPolicyWord.decodeBits xs with
  | none =>
    rw [decoded] at run
    exact .done ⟨z, changes, run⟩
  | some x =>
    rw [decoded] at run
    obtain ⟨_, t, saved, next, value, count, encoded⟩ := run
    have size : readLE z 8 (base v+24) = xs.length :=
      (read_same _ _ fun i lo hi => changes i (by omega)).trans span.size
    have original : SourceOp.Borrow domain z p xs := by
      apply span.value.keep
      intro i lo hi
      have := (retained (by omega)).1
      have := live.stack.top
      exact changes i (by omega)
    apply Link.ThroughMemory.map (code.canonical layout image next saved value size original encoded count)
    exact fun _ after => ⟨z, changes, after⟩

private theorem Scratch.meter (same : Scratch v a m) (stack : Stack domain v pc)
    (data : VerifyMachine domain v m work) : VerifyMachine domain v a work := by
  have := data.above
  have := stack.top
  exact data.keep fun i lo _ => same i (by omega)

theorem Code.run (code : Code (loadLinked text 0) policy decode encode word)
    (layout : Layout (loadLinked text 0) policy) (image : Link.Image text)
    (decoder : Decode text decode) (encoder : Encode text encode)
    (hit : Link.AtPC text domain s fuel (policy+611) w m)
    (active : Active domain v w pc m) (data : VerifyMachine domain v m work)
    (span : Pair.Span domain v m 16 p xs) (retained : Pair.Retained v p xs)
    (tag : w 12 = format.toNat) (valid : format.toNat ≤ 2) :
    Link.ThroughMemory text domain (fun back => ∃ a, Scratch v a m ∧
      match ReleaseWords.unpack format xs with
      | none => Answer text domain back v pc a false
      | some x =>
        if work.remaining.toNat < packFee xs.length then Answer text domain back v pc a false
        else Size.AtWord text domain back v pc word (receipt v a (bodyCost work (packFee xs.length)))
          x.toNat) s := by
  have step := code.select w
  rw [tag] at step
  have converted : Link.ThroughMemory text domain (fun back => ∃ a, Scratch v a m ∧
      Converted text domain back v pc policy a (packFee xs.length) (ReleaseWords.unpack format xs)) s := by
    by_cases signed : format = 0
    · subst format
      rw [if_pos (show (0:UInt8).toNat = 0 from rfl)] at step
      exact code.signed.run layout image decoder encoder (hit.then_tail image (by decide) step)
        (.active active) span retained
    have nz : format.toNat ≠ 0 := fun eq => signed (UInt8.toNat_inj.mp eq)
    rw [if_neg nz] at step
    have formats : format = 1 ∨ format = 2 := by
      have c : format.toNat = 1 ∨ format.toNat = 2 := by omega
      exact c.imp UInt8.toNat_inj.mp UInt8.toNat_inj.mp
    exact .done ⟨m, fun _ _ => rfl, code.unsigned.run layout image
      (hit.then_tail image (by decide) step) (.active active) span tag formats⟩
  apply Link.ThroughMemory.map converted
  rintro back ⟨a, same, run⟩
  refine ⟨a, same, ?_⟩
  cases out : ReleaseWords.unpack format xs with
  | none => rw [out] at run; exact run
  | some x =>
    rw [out] at run
    exact code.finish.run layout image (same.meter active.stack data) run

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.Unpack

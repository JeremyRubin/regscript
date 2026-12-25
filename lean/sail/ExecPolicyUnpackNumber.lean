import ExecPolicyUnpackState

/-! The signed arm first decodes the input, then re-encodes its
  value into disjoint scratch. It saves the original pointer and
  length in s3 and s4 across both calls. -/
namespace RegScript.RV64.SailProof.PolicyOp.Unpack

noncomputable section

set_option maxRecDepth 1024
set_option maxHeartbeats 120000

open Verifier

structure Saved (domain : Nat → Prop) (v w : Registers) (pc : Nat) (m : RAM)
    (p len : Nat) : Prop extends Live domain v w pc m where
  pointer : w 19 = p
  size : w 20 = len

variable {text : List Nat} {domain : Nat → Prop} {s : Cpu} {v w : Registers} {m : RAM}
  {pc policy fuel p decode encode : Nat} {xs : Bytes} {x : UInt64}

private theorem Signed.readNumber (code : Signed (loadLinked text 0) policy decode encode)
    (image : Link.Image text) (number : Decode text decode)
    (hit : Link.AtPC text domain s fuel (policy+1076) w m)
    (live : Live domain v w pc m) (span : Pair.Span domain v m 16 p xs) :
    ∃ n t a, Scratch v a m ∧ Saved domain v t pc a p xs.length ∧
      Link.AtPC text domain s n (policy+1083) t a ∧
      match VM.CPolicyWord.decodeBits xs with
      | none => t 10 = 0
      | some x => t 10 = 1 ∧ readLE a 8 (base v+544) = x.toNat := by
  have := live.stack.top
  have := live.stack.fits 2
  have := span.value.room
  let r := decodeArgs rv w p xs.length
  have setup : Link.AtPC text domain s (fuel+5) (policy+1081) r m := by
    apply hit.then_segment image (by decide)
    rw [code.read, live.offset 16 (by decide), live.offset 24 (by decide)]
    exact Link.Reaches.load (fun i lo hi => live.stack.mapped i (by omega) (by omega)) span.pointer
      (.load (fun i lo hi => live.stack.mapped i (by omega) (by omega)) span.size (.tail _ _ _ _))
  let u := put r 1 (address (policy+1083))
  have call : Link.AtPC text domain s (fuel+5+2) decode u m :=
    setup.then_tail image (by decide) (Replay.direct_call code.first _)
  have held : Live domain v u pc m := by
    unfold u r decodeArgs
    iterate 6 refine Live.put ?_ _ _ (by decide)
    exact live
  have ptr : u 10 = p := Nat.mod_eq_of_lt (by omega : p < 2^64)
  have len : u 11 = xs.length := Nat.mod_eq_of_lt (by omega : xs.length < 2^64)
  have dst : u 12 = base v+544 := live.offset 544 (by decide)
  obtain ⟨_, t, a, regs, same, done, result⟩ := number (pc := policy+1083) call rfl
    ptr len dst span.value (by omega) (fun i lo hi => live.stack.mapped i (by omega) (by omega))
  have changed : Scratch v a m := fun i away => same i (by omega)
  exact ⟨_, _, _, changed, ⟨held.keep regs changed, regs 19 rfl, regs 20 rfl⟩, done, result⟩

private theorem Signed.writeNumber (code : Signed (loadLinked text 0) policy decode encode)
    (image : Link.Image text) (encodeNumber : Encode text encode)
    (hit : Link.AtPC text domain s fuel (policy+1084) w m)
    (live : Saved domain v w pc m p xs.length) (value : readLE m 8 (base v+544) = x.toNat) :
    ∃ n t a, Scratch v a m ∧ Saved domain v t pc a p xs.length ∧
      Link.AtPC text domain s n (policy+1089) t a ∧ t 18 = x.toNat ∧
      t 10 = (VM.CPolicyEncode.encodeBits x).length ∧
      SourceOp.Borrow domain a (base v+560) (VM.CPolicyEncode.encodeBits x) := by
  have := live.stack.top
  have := live.stack.fits 2
  let r := encodeArgs rv w x.toNat
  have setup : Link.AtPC text domain s (fuel+3) (policy+1087) r m := by
    apply hit.then_segment image (by decide)
    rw [code.word, live.offset 544 (by decide)]
    exact Link.Reaches.load (fun i lo hi => live.stack.mapped i (by omega) (by omega))
      value (.tail _ _ _ _)
  let u := put r 1 (address (policy+1089))
  have call : Link.AtPC text domain s (fuel+3+2) encode u m :=
    setup.then_tail image (by decide) (Replay.direct_call code.second _)
  have held : Live domain v u pc m := by
    unfold u r encodeArgs
    iterate 4 refine Live.put ?_ _ _ (by decide)
    exact live.toLive
  have dst : u 10 = base v+560 := live.offset 560 (by decide)
  have bits : u 11 = x.toNat := Nat.mod_eq_of_lt x.toNat_lt
  obtain ⟨_, t, a, regs, same, done, result⟩ := encodeNumber (pc := policy+1089) call rfl
    dst bits (by omega) (fun i lo hi => live.stack.mapped i (by omega) (by omega))
  have changed : Scratch v a m := fun i away => same i (by omega)
  exact ⟨_, _, _, changed, ⟨held.keep regs changed, (regs 19 rfl).trans live.pointer,
    (regs 20 rfl).trans live.size⟩, done, regs 18 rfl, result⟩

theorem Signed.number (code : Signed (loadLinked text 0) policy decode encode)
    (layout : Layout (loadLinked text 0) policy) (image : Link.Image text)
    (decoder : Decode text decode) (encoder : Encode text encode)
    (hit : Link.AtPC text domain s fuel (policy+1076) w m)
    (live : Live domain v w pc m) (span : Pair.Span domain v m 16 p xs) :
    ∃ a, Scratch v a m ∧
      match VM.CPolicyWord.decodeBits xs with
      | none => Answer text domain s v pc a false
      | some x => ∃ n t, Saved domain v t pc a p xs.length ∧
        Link.AtPC text domain s n (policy+1089) t a ∧ t 18 = x.toNat ∧
        t 10 = (VM.CPolicyEncode.encodeBits x).length ∧
        SourceOp.Borrow domain a (base v+560) (VM.CPolicyEncode.encodeBits x) := by
  obtain ⟨_, t, a, same, held, next, result⟩ := code.readNumber image decoder hit live span
  have test := code.valid t
  cases decoded : VM.CPolicyWord.decodeBits xs with
  | none =>
    rw [decoded] at result
    have zero : t 10 = 0 := result
    rw [if_pos zero] at test
    exact ⟨a, same, held.toFrame.answer layout image (next.then_tail image (by decide) test) zero⟩
  | some y =>
    rw [decoded] at result
    obtain ⟨ok, value⟩ := result
    rw [if_neg (by omega)] at test
    obtain ⟨n, u, z, changed, after⟩ := code.writeNumber image encoder
      (next.then_tail image (by decide) test) held value
    exact ⟨z, changed.trans same, n, u, after⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.Unpack

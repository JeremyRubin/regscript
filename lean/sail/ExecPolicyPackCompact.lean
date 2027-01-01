import ExecPolicyPackCompactEncode
import ExecPolicyPackCompactCharge

/-! Compact encoding requires one full word. Failure to fund the final
  write leaves the scratch bytes intact without touching the receipt. -/
namespace RegScript.RV64.SailProof.PolicyOp.Pack

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier WalkBatch CSource.Charge

variable {domain : Nat → Prop} {s : Cpu} {v w : Registers} {m : RAM}
  {text : List Nat} {pc policy fuel p n k : Nat} {work : Work} {xs : Bytes}

theorem Code.run (code : Code (loadLinked text 0) policy)
    (layout : Layout (loadLinked text 0) policy) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (policy+227) w m) (active : Active domain v w pc m)
    (state : VerifyMachine domain v m work) (span : Pair.Span domain v m 16 p xs) :
    let out := ReleaseWords.compact (VM.unsigned xs.reverse).toUInt64
    ∃ z, (∀ i, i < base v+576 ∨ base v+585 ≤ i → z i = m i) ∧
      if xs.length ≠ 8 ∨ work.remaining.toNat < VM.units out.length then
        Answer text domain s v pc z false
      else
        let a := receipt v z (bodyCost work (VM.units out.length))
        ∃ k u, Active domain v u pc a ∧ u 12 = base v+576 ∧ u 13 = out.length ∧
          SourceOp.Borrow domain a (base v+576) out ∧ Link.AtPC text domain s k (policy+756) u a := by
  have := active.stack.top
  have := active.stack.fits 2
  have := state.above
  let t := put (put w 10 xs.length) 11 8
  have live : Active domain v t pc m :=
    active.keep (Preserved.trans (.put_reg _ _ _ rfl) (.put_reg _ _ _ rfl)) (fun _ _ _ => rfl)
  have next : Link.AtPC text domain s (fuel+3)
      (if xs.length ≠ 8 then policy+885 else policy+230) t m := by
    apply hit.then_segment image (by decide)
    rw [code.size, active.sp, show rv.plus (base v) 24 = base v+24 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun i lo hi => active.stack.mapped i (by omega) (by omega)) span.size ?_
    dsimp only
    split <;> exact Link.Reaches.tail _ _ _ _
  by_cases len : xs.length = 8
  · rw [if_neg (fun ne => ne len)] at next
    obtain ⟨u, held, word, ready⟩ := code.assemble image next live span len
    have valid : VM.unsigned xs.reverse < 2^64 := by
      have bound := VM.unsigned_lt xs.reverse
      rw [List.length_reverse, len] at bound
      exact bound
    obtain ⟨_, _, z, caller, size, same, value, back⟩ := code.encode image ready held word valid
    have bound (x : UInt64) : (ReleaseWords.compact x).length ≤ 9 := by
      simp only [ReleaseWords.compact, apply_ite List.length, List.length_cons,
        List.length_nil, List.length_reverse, ReleaseWords.word, VM.bigEndian_length]
      split
      · decide
      split
      · decide
      split <;> decide
    refine ⟨z,same,?_⟩
    simp only [show xs.length ≠ 8 ↔ False by simp [len], false_or]
    exact code.charge layout image back caller (state.keep (fun i lo hi => same i (by omega)))
      size value (bound _)
  rw [if_pos len] at next
  refine ⟨m, fun _ _ => rfl, ?_⟩
  rw [if_pos (Or.inl len)]
  exact live.toFrame.abort layout image next

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.Pack

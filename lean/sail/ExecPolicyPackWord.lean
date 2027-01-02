import ExecPolicyPackWordGather
import ExecPolicyPackWordOrder
import ExecPolicyPackWordPrice
import ExecPolicyPackWordCharge

/-! PACK consumes a full little-endian word. The format selects a
  signed script number or a minimal unsigned representation, and
  the encoded length determines the debit before writing. -/
namespace RegScript.RV64.SailProof.PolicyOp.Pack

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier WalkBatch CSource.Charge

variable {domain : Nat → Prop} {s : Cpu} {v w : Registers} {m : RAM}
  {text : List Nat} {pc policy helper fuel p n j k : Nat} {work : Work} {xs out : Bytes}
  {x : UInt64} {format : UInt8}

theorem packExists (valid : format.toNat ≤ 2) (x : UInt64) :
    ∃ out, ReleaseWords.pack format x = some out := by
  have tag : format = 0 ∨ format = 1 ∨ format = 2 := by
    simp only [← UInt8.toNat_inj]
    change format.toNat = 0 ∨ format.toNat = 1 ∨ format.toNat = 2
    omega
  rcases tag with rfl | rfl | rfl <;> exact ⟨_, rfl⟩

private theorem WordCode.convert (code : WordCode (loadLinked text 0) policy helper)
    (encode : Unpack.Encode text helper) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (policy+810) w m) (active : Active domain v w pc m)
    (word : w 11 = x.toNat) (choice : w 12 = format.toNat)
    (packed : ReleaseWords.pack format x = some out) (small : out.length ≤ 9) :
    WordReady text domain s v pc policy m out := by
  have route := code.select w
  rw [choice] at route
  by_cases signed : format = 0
  · subst format
    have eq : VM.CPolicyEncode.encodeBits x = out := Option.some.inj packed
    subst out
    rw [if_pos (by decide)] at route
    exact code.script encode image (hit.then_tail image (by decide) route) active word small
  have eq : ordered (w 12) (ReleaseWords.magnitudeLE x.toNat) = out := by
    rw [choice]
    unfold ReleaseWords.pack at packed
    split at packed
    · contradiction
    · exact Option.some.inj packed
    · exact Option.some.inj packed
    contradiction
  rw [if_neg (show format.toNat ≠ 0 from fun h => signed (UInt8.toNat.inj h))] at route
  have unsigned := hit.then_tail image (by decide) route
  have check := code.empty w
  rw [word] at check
  by_cases zero : x.toNat = 0
  · rw [if_pos zero] at check
    rw [magnitude.empty.mpr zero] at eq
    have no : out = [] := eq.symm.trans (by simp [ordered])
    rw [no]
    exact code.noBytes image (unsigned.then_tail image (by decide) check) active
  rw [if_neg zero] at check
  have result := code.unsigned image (unsigned.then_tail image (by decide) check) active word zero
  dsimp only at result
  rw [eq] at result
  obtain ⟨_, _, _, live, len, same, data, next⟩ := result
  exact code.weigh image next live len same data small

theorem WordCode.run (code : WordCode (loadLinked text 0) policy helper)
    (encode : Unpack.Encode text helper)
    (layout : Layout (loadLinked text 0) policy) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (policy+784) w m) (active : Active domain v w pc m)
    (state : VerifyMachine domain v m work) (span : Pair.Span domain v m 16 p xs)
    (choice : w 12 = format.toNat)
    (packed : ReleaseWords.pack format (VM.unsigned xs.reverse).toUInt64 = some out)
    (small : out.length ≤ 9) :
    ∃ z, (∀ i, i < base v+576 ∨ base v+585 ≤ i → z i = m i) ∧
      if xs.length ≠ 8 ∨ work.remaining.toNat < VM.units (max 8 out.length) then
        Answer text domain s v pc z false
      else
        let a := receipt v z (bodyCost work (VM.units (max 8 out.length)))
        ∃ k u, Active domain v u pc a ∧ u 12 = base v+576 ∧ u 13 = out.length ∧
          SourceOp.Borrow domain a (base v+576) out ∧ Link.AtPC text domain s k (policy+756) u a := by
  have read := code.read layout image hit active span
  by_cases len : xs.length = 8
  · rw [if_neg (fun ne => ne len)] at read
    obtain ⟨_, frame, word, fmt, branch⟩ := read
    obtain ⟨_, _, z, live, fee, size, same, value, next⟩ :=
      code.convert encode image branch frame word (fmt.trans choice) packed small
    refine ⟨z, same, ?_⟩
    simp only [show xs.length ≠ 8 ↔ False by simp [len], false_or]
    have := state.above
    have := live.stack.top
    exact code.charge layout image next live (state.keep (fun i lo _ => same i (by omega)))
      fee size value small
  rw [if_pos len] at read
  refine ⟨m, fun _ _ => rfl, ?_⟩
  rw [if_pos (Or.inl len)]
  exact read

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.Pack

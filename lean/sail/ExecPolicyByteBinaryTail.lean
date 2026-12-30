import ExecPolicyByteBinaryStep

/-! Past the common prefix an AND result is zero. XOR and OR retain
  every remaining byte of the longer operand. -/
namespace RegScript.RV64.SailProof.PolicyOp.ByteOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier VM.CPolicyBytes

variable {domain : Nat → Prop} {v w : Registers} {s : Cpu} {m a z : RAM}
  {text : List Nat} {pc policy fuel i j k p : Nat} {xs ys out data : Bytes} {kind : Kind}

private theorem Prefix.extend (pre : Prefix v m a out k)
    (bound : out.length ≤ 520)
    (same : ∀ q, q < base v+16+k ∨ base v+16+out.length ≤ q → z q = a q)
    (tail : ∀ l b, k ≤ l → out[l]? = some b → readLE z 1 (base v+16+l) = b.toNat) :
    Prefix v m z out out.length := by
  refine ⟨bound, fun q away => (same q (by omega)).trans (pre.same q away), ?_⟩
  intro l b _ value
  by_cases first : l < k
  · exact (read_same _ _ (fun q lo hi => same q (by omega))).trans (pre.bytes l b first value)
  exact tail l b (by omega) value

theorem Prefix.fill (pre : Prefix v m a (Kind.and.output xs ys) (min xs.length ys.length))
    (bound : max xs.length ys.length ≤ 520) :
    Prefix v m (Link.fillBytes a (base v+16+min xs.length ys.length) 0
      (max xs.length ys.length - min xs.length ys.length))
      (Kind.and.output xs ys) (Kind.and.output xs ys).length := by
  have size : (Kind.and.output xs ys).length = max xs.length ys.length := by
    rw [output_length, if_pos (show Kind.and.binary = true from rfl)]
  refine pre.extend (by omega) (fun _ _ => if_neg (by omega)) ?_
  intro l b lo value
  have hi := (List.getElem?_eq_some_iff.mp value).choose
  rw [output_byte _ _ _ _ hi, if_neg (by decide)] at value
  have zero : b = 0 := by
    rcases Nat.le_total xs.length ys.length with h | h
    · rw [List.getElem?_eq_none (show xs.length ≤ l by omega)] at value
      simpa [byteAt, Kind.code] using (Option.some.inj value).symm
    rw [List.getElem?_eq_none (show ys.length ≤ l by omega)] at value
    simpa [byteAt, Kind.code] using (Option.some.inj value).symm
  rw [zero, readLE, Link.fillBytes, if_pos (by omega)]
  rfl

theorem Prefix.copy (pre : Prefix v m a out k)
    (bound : out.length ≤ 520)
    (span : SourceOp.Borrow domain a p data)
    (same : ∀ l, k ≤ l → l < out.length → out[l]? = data[l]?) :
    Prefix v m (Link.moveBytes a (base v+16+k) (p+k) (out.length-k)) out out.length := by
  refine pre.extend bound (fun _ _ => if_neg (by omega)) ?_
  intro l b lo value
  have hi := (List.getElem?_eq_some_iff.mp value).choose
  rw [same l lo hi] at value
  have byte := span.bytes l b value
  rw [readLE, Link.moveBytes, if_pos (by omega),
    show p+k+(base v+16+l-(base v+16+k)) = p+l by omega]
  exact byte

private theorem suffix (binary : kind.binary = true) (copy : kind ≠ .and)
    (lo : min xs.length ys.length ≤ k) (hi : k < (kind.output xs ys).length) :
    (kind.output xs ys)[k]? = (if ys.length < xs.length then xs else ys)[k]? := by
  have direct : kind ≠ .reverse := by rintro rfl; contradiction
  rw [output_byte _ _ _ _ hi, if_neg direct]
  rw [output_length, if_pos binary] at hi
  split
  · rw [List.getElem?_eq_none (show ys.length ≤ k by omega),
      List.getElem?_eq_getElem (show k < xs.length by omega)]
    cases kind <;> first | contradiction | simp [Kind.code, byteAt]
  rw [List.getElem?_eq_none (show xs.length ≤ k by omega),
    List.getElem?_eq_getElem (show k < ys.length by omega)]
  cases kind <;> first | contradiction | simp [Kind.code, byteAt]

theorem BinaryCode.select (code : BinaryCode (loadLinked text 0) policy)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (policy+734) w a)
    (ready : Ready domain v w pc m i j xs ys) (common : w 12 = min xs.length ys.length)
    (pre : Prefix v m a (kind.output xs ys) (min xs.length ys.length))
    (binary : kind.binary = true) (copy : kind ≠ .and) :
    ∃ n t p data, Ready domain v t pc m i j xs ys ∧ t 12 = min xs.length ys.length ∧
      t 14+8 ≤ v 2 ∧ base v ≤ t 14 ∧ readLE a 8 (t 14) = p ∧
      SourceOp.Borrow domain a p data ∧ Safe v p data ∧
      (kind.output xs ys).length = data.length ∧
      (∀ l, min xs.length ys.length ≤ l → l < (kind.output xs ys).length →
        (kind.output xs ys)[l]? = data[l]?) ∧ Link.AtPC text domain s n (policy+737) t a := by
  have := ready.stack.top
  have := ready.stack.fits 2
  have test := code.longer rv w
  dsimp only at test
  rw [ready.sp, ready.rightSize, ready.leftSize,
    show rv.plus (base v) 576 = base v+576 from Nat.mod_eq_of_lt (by omega)] at test
  have keep := ready.put14 (base v+576)
  by_cases left : ys.length < xs.length
  · rw [if_pos left] at test
    refine ⟨_, _, i, xs, keep, common, ?_, ?_, ?_, pre.keep ready.first.value ready.leftSafe,
      ready.leftSafe, ?_, ?_, hit.then_tail image (k := 2) (by decide) test⟩
    · change base v+576+8 ≤ v 2; omega
    · change base v ≤ base v+576; omega
    · change readLE a 8 (base v+576) = i
      exact (read_same _ _ (fun q lo hi => pre.same q (by omega))).trans ready.first.pointer
    · rw [output_length, if_pos binary]; omega
    intro l lo hi
    rw [suffix binary copy lo hi, if_pos left]
  rw [if_neg left] at test
  have other := code.other rv (put w 14 (base v+576))
  rw [keep.sp, show rv.plus (base v) 560 = base v+560 from Nat.mod_eq_of_lt (by omega)] at other
  have step := hit.then_tail image (k := 2) (by decide) test
  refine ⟨_, _, j, ys, keep.put14 (base v+560), common, ?_, ?_, ?_,
    pre.keep ready.second.value ready.rightSafe, ready.rightSafe, ?_, ?_,
    step.then_tail image (k := 1) (by decide) other⟩
  · change base v+560+8 ≤ v 2; omega
  · change base v ≤ base v+560; omega
  · change readLE a 8 (base v+560) = j
    exact (read_same _ _ (fun q lo hi => pre.same q (by omega))).trans ready.second.pointer
  · rw [output_length, if_pos binary]; omega
  intro l lo hi
  rw [suffix binary copy lo hi, if_neg left]

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.ByteOp

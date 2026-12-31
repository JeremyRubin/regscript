import ExecShaABI

/-! The helper rejects malformed saved states and a byte count that
  would overflow the SHA length field. Its successful return cannot
  be confused with a failure length of zero. -/
namespace RegScript.RV64.SailProof.ExtensionOp.Sha

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Extensions.StreamingSha

variable {raw out : Bytes} {parts : List Bytes} {finish framed : Bool} {s : State}

theorem decoded (ok : Extensions.StreamingSha.decode raw = some s) :
    valid s ∧ s.pending.length = raw.length-40 := by
  by_cases size : 40 ≤ raw.length ∧ raw.length ≤ 103
  · by_cases live : valid (unpack raw)
    · simp only [Extensions.StreamingSha.decode, guard, size, live, ↓reduceIte, bind, pure, Option.bind_some] at ok
      cases ok
      exact ⟨live, List.length_drop⟩
    simp [Extensions.StreamingSha.decode, guard, size, live, failure] at ok
  simp [Extensions.StreamingSha.decode, guard, size, failure] at ok

theorem result_size (ok : result raw parts finish framed = some out) :
    if finish then out.length = 32 else 40 ≤ out.length ∧ out.length ≤ 103 := by
  unfold result at ok
  obtain ⟨s, state, ok⟩ := Option.bind_eq_some_iff.mp ok
  let input := if framed then frameParts parts else parts
  change (do
    guard (s.count + input.flatten.length < 2^61)
    pure (Extensions.StreamingSha.result (if finish then .finalize else .update) s input)) = some out at ok
  simp only [guard, bind, pure] at ok
  split at ok
  · rename_i size
    have next := update_valid s input.flatten (decoded state).1 size
    cases ok
    cases finish with
    | false =>
      obtain ⟨width, bound⟩ := encoded_size _ next
      change 40 ≤ (encode (Extensions.StreamingSha.extend s input.flatten)).length ∧ _
      exact ⟨by rw [width]; omega, bound⟩
    | true => simp [Extensions.StreamingSha.result, digest, Sha256Frame.digestBytes]
  contradiction

theorem result_empty :
    (result raw parts finish framed).getD [] = [] ↔ result raw parts finish framed = none := by
  cases ok : result raw parts finish framed with
  | none => simp
  | some xs =>
    have width := result_size ok
    have nonempty : xs ≠ [] := by
      intro empty
      rw [empty, List.length_nil] at width
      split at width <;> omega
    simp [nonempty]

theorem result_initial (parts : List Bytes) (framed : Bool)
    (count : parts.length ≤ 64) (bound : parts.all (fun x => x.length ≤ 520) = true) :
    result (encode initial) parts true framed =
      some (Hash.sha256 (if framed then frameParts parts else parts).flatten) := by
  have sum (xs : List Bytes) (small : xs.all (fun x => x.length ≤ 520) = true) :
      xs.flatten.length ≤ 520*xs.length := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at small
      have := ih small.2
      simp only [List.flatten_cons, List.length_append, List.length_cons]
      omega
  have ok : valid initial := by decide
  have size : initial.count+(if framed then frameParts parts else parts).flatten.length < 2^61 := by
    have := sum parts bound
    change 0 + _ < _
    split
    · rw [frameParts_length]; omega
    omega
  simp only [result, decode_encode initial ok, bind, Option.bind_some, guard, size,
    ↓reduceIte, pure]
  exact congrArg some (finish_encoded [] (if framed then frameParts parts else parts))

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ExtensionOp.Sha

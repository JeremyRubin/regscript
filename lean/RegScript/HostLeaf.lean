import RegScript.Concrete

namespace RegScript.Host

/-- The annex argument contains the bytes after the annex tag. -/
def leafWitness (program stream siblings : Bytes) (payload : Option Bytes) : List Bytes :=
  [stream, program, 0xe9 :: siblings] ++
    (payload.map (fun data => 0x50 :: data)).toList

theorem merkleRoot_leaf_length (siblings program : Bytes) :
    (merkleRoot Hash.sha256 siblings (leafHash Hash.sha256 program)).length = 32 := by
  unfold merkleRoot
  generalize List.range (siblings.length / 32) = indices
  suffices ∀ (root suffix : Bytes), root.length = 32 →
      ((indices.foldl (fun (rs : Bytes × Bytes) _ =>
        let x := rs.2.take 32
        (tagged Hash.sha256 "TapBranch" (if rs.1 < x then rs.1 ++ x else x ++ rs.1),
          rs.2.drop 32)) (root, suffix)).1).length = 32 by
    exact this _ _ (by simp [leafHash, tagged])
  induction indices with
  | nil => simp
  | cons _ rest ih =>
    intro root suffix _
    apply ih
    simp [tagged]

/-- The concrete leaf environment binds SIGHASH to this transaction, leaf and annex. -/
def leafContext (tx : Tx) (input : Input) (idx : UInt32) (program : Bytes)
    (payload : Option Bytes) : VM.Context := {
  sha256 := Hash.sha256, sha1 := Hash.sha1, ripemd160 := Hash.ripemd160
  schnorr := VM.Schnorr.verify Hash.sha256
  sighash := sighash Hash.sha256 tx idx (leafHash Hash.sha256 program)
    (payload.map (fun data => 0x50 :: data))
  lockTime := tx.lockTime, sequence := input.sequence, version := tx.version.toNat }

private theorem prepareLeaf (tx : Tx) (idx : UInt32) (input : Input)
    (program stream siblings : Bytes) (payload : Option Bytes)
    (hi : tx.inputs[idx.toNat]? = some input)
    (hd : siblings.length % 32 = 0 ∧ siblings.length ≤ 4096)
    (hc : input.spent.script = [0x52,0x20] ++
      merkleRoot Hash.sha256 siblings (leafHash Hash.sha256 program))
    (hw : witnessSize (leafWitness program stream siblings payload) ≤ 4000000) :
    prepare crypto tx idx (leafWitness program stream siblings payload) =
      some ⟨leafContext tx input idx program payload, program, stream,
        workBudget (witnessSize (leafWitness program stream siblings payload))⟩ := by
  obtain ⟨hmultiple, hdepth⟩ := hd
  cases payload <;> simp [leafWitness] at hw <;>
    simp [leafWitness, prepare, hi, crypto, leafContext, hc, hmultiple, hdepth,
      merkleRoot_leaf_length, guard, hw]

/-- Fix an authenticated path. The host runs the selected leaf
with its witness-funded budget and rejects oversized envelopes before execution. -/
theorem checkInput_eq_leaf (tx : Tx) (idx : UInt32) (input : Input)
    (program stream siblings : Bytes) (payload : Option Bytes)
    (hi : tx.inputs[idx.toNat]? = some input)
    (hd : siblings.length % 32 = 0 ∧ siblings.length ≤ 4096)
    (hc : input.spent.script = [0x52,0x20] ++
      merkleRoot Hash.sha256 siblings (leafHash Hash.sha256 program)) :
    let witness := leafWitness program stream siblings payload
    checkInput tx idx witness =
      if witnessSize witness ≤ 4000000 then
        (VM.evalLeaf (leafContext tx input idx program payload) program stream
          (workBudget (witnessSize witness)))
      else none := by
  dsimp only
  by_cases hw : witnessSize (leafWitness program stream siblings payload) ≤ 4000000
  · rw [if_pos hw, checkInput, validate,
      prepareLeaf tx idx input program stream siblings payload hi hd hc hw]
    rfl
  · simp [checkInput, validate, prepare, hi, hw, guard, failure, Alternative.failure]

/-- With a one-byte control block the empty program executes and checks
that its stream was consumed. The matching empty witness starts with 676 work. -/
theorem checkInput_depthZero_empty (tx : Tx) (idx : UInt32) (input : Input)
    (hi : tx.inputs[idx.toNat]? = some input)
    (hc : input.spent.script = [0x52, 0x20] ++ leafHash Hash.sha256 []) :
    checkInput tx idx [[], [], [0xe9]] = some (.normal 676) ∧
    ∀ b : UInt8, checkInput tx idx [[b], [], [0xe9]] = none := by
  constructor
  · change checkInput tx idx (leafWitness [] [] [] none) = _
    rw [checkInput_eq_leaf tx idx input [] [] [] none hi (by decide) hc]
    rfl
  · intro b
    change checkInput tx idx (leafWitness [] [b] [] none) = _
    rw [checkInput_eq_leaf tx idx input [] [b] [] none hi (by decide) hc]
    rfl

/-- A successful register spend actually ran the submitted program,
with the concrete leaf, annex and transaction data installed by the host. -/
theorem eval_of_checkInput {tx : Tx} {idx : UInt32} {program stream siblings : Bytes}
    {payload : Option Bytes}
    (accepted : (checkInput tx idx (leafWitness program stream siblings payload)).isSome) :
    ∃ input, tx.inputs[idx.toNat]? = some input ∧
      (VM.evalLeaf (leafContext tx input idx program payload) program stream
        (workBudget (witnessSize (leafWitness program stream siblings payload)))).isSome := by
  cases hi : tx.inputs[idx.toNat]? with
  | none => simp [checkInput, validate, prepare, hi] at accepted
  | some input =>
    refine ⟨input, rfl, ?_⟩
    by_cases hw : witnessSize (leafWitness program stream siblings payload) ≤ 4000000
    · by_cases hd : siblings.length % 32 = 0 ∧ siblings.length ≤ 4096
      · by_cases hc : input.spent.script = [0x52,0x20] ++
          merkleRoot Hash.sha256 siblings (leafHash Hash.sha256 program)
        · rw [checkInput_eq_leaf tx idx input program stream siblings payload hi
            hd hc, if_pos hw] at accepted
          simpa using accepted
        · change input.spent.script ≠ 0x52 :: 0x20 ::
            merkleRoot Hash.sha256 siblings (leafHash Hash.sha256 program) at hc
          cases payload <;> simp [leafWitness] at hw <;>
            simp [checkInput, validate, prepare, leafWitness, crypto, hi, hc, hd.1, hd.2,
              guard, failure, Alternative.failure, hw] at accepted
      · cases payload <;> simp [leafWitness] at hw <;>
          simp [checkInput, validate, prepare, leafWitness, hi, hd, guard, failure,
            Alternative.failure, hw] at accepted
    · simp [checkInput, validate, prepare, hi, hw, guard, failure, Alternative.failure] at accepted

end RegScript.Host

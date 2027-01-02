import RegScript.RV.Verifier.Indexed
import RegScript.RV.Verifier.Markers

/-! Both extension dispatch sites in the linked walk step. The first
uses the header. The second has already read the policy selector. -/
namespace RegScript.RV64.Verifier

set_option maxRecDepth 65536
set_option maxHeartbeats 6000000

def extensionPC := 7409

def directExtension (h : Nat) : Prop :=
  h / 16 = 6 ∨ h = 0x5f ∨ h = 0xcf ∨ h / 16 = 1

def ExtensionArgs (t : Registers) (machine reader op dst scan : Nat) : Prop :=
  t 1 = address (walkStep+144) ∧ t 10 = machine ∧ t 11 = reader ∧
  t 12 = op ∧ t 13 = dst ∧ t 14 = scan

private theorem sharedCall (w : Registers) :
    runSegment code rv 3 (walkStep+141) w =
      .tail (address extensionPC) (put (put w 14 (add (w 8) 0)) 1 (address (walkStep+144))) := by
  have call : Replay.callTarget code (walkStep+142) = some (address extensionPC) := by
    rw [Indexed.direct_eq]; rfl
  have hit := Replay.direct_call call (put w 14 (add (w 8) 0))
  rw [Indexed.replay_eq] at hit ⊢
  exact hit

private theorem directCall (w : Registers) :
    runSegment code rv 5 (walkStep+139) w =
      .tail (address extensionPC) (put (put (put (put w 11 (add (w 12) 0))
        12 (add (w 14) 0)) 14 (add (w 8) 0)) 1 (address (walkStep+144))) := by
  have hit := sharedCall (put (put w 11 (add (w 12) 0)) 12 (add (w 14) 0))
  rw [Indexed.replay_eq] at hit ⊢
  exact hit

private def splitHeader (w : Registers) :=
  put (put (put (put w 8 (add (w 11) 0)) 15 (w 14 / 16)) 11 6) 13 (w 14 % 16)

private theorem headerTest (w : Registers) (k : Nat) :
    runSegment code rv (k+5) (walkStep+65) w =
      if w 14 / 16 = 6 then runSegment code rv k (walkStep+139) (splitHeader w)
      else runSegment code rv k (walkStep+70) (splitHeader w) := by
  rw [Indexed.replay_eq]
  unfold splitHeader
  rw [show w 14 % 16 = w 14 &&& 15 from (Nat.and_two_pow_sub_one_eq_mod _ 4).symm,
    show w 14 / 16 = w 14 >>> 4 from (Nat.shiftRight_eq_div_pow (w 14) 4).symm]
  rfl

private theorem trimTest (w : Registers) (k : Nat) :
    runSegment code rv (k+2) (walkStep+70) w =
      if w 14 = 0x5f then runSegment code rv k (walkStep+139) (put w 11 0x5f)
      else runSegment code rv k (walkStep+72) (put w 11 0x5f) := by
  rw [Indexed.replay_eq]; rfl

private theorem pathTest (w : Registers) (k : Nat) :
    runSegment code rv (k+2) (walkStep+72) w =
      if w 14 = 0xcf then runSegment code rv k (walkStep+139) (put w 11 0xcf)
      else runSegment code rv k (walkStep+74) (put w 11 0xcf) := by
  rw [Indexed.replay_eq]; rfl

private theorem streamTest (w : Registers) (k : Nat) :
    runSegment code rv (k+2) (walkStep+74) w =
      if w 15 = 1 then runSegment code rv k (walkStep+139) (put w 11 1)
      else runSegment code rv k (walkStep+76) (put w 11 1) := by
  rw [Indexed.replay_eq]; rfl

private theorem move {x : Nat} (small : x < 2^64) : add x 0 = x :=
  Nat.mod_eq_of_lt small

theorem extension_header (w : Registers) (header : w 14 < 256)
    (scan : w 11 < 2^64) (reader : w 12 < 2^64) (op : directExtension (w 14)) :
    ∃ n t, runSegment code rv n (walkStep+65) w = .tail (address extensionPC) t ∧
      ExtensionArgs t (w 10) (w 12) (w 14) (w 14 % 16) (w 11) := by
  have reach : ∃ n u, runSegment code rv n (walkStep+65) w =
      runSegment code rv 5 (walkStep+139) u ∧ u 10 = w 10 ∧ u 12 = w 12 ∧
      u 14 = w 14 ∧ u 13 = w 14 % 16 ∧ u 8 = add (w 11) 0 := by
    by_cases join : w 14 / 16 = 6
    · refine ⟨10, splitHeader w, ?_, rfl, rfl, rfl, rfl, rfl⟩
      rw [headerTest w 5, if_pos join]
    let v := splitHeader w
    by_cases trim : w 14 = 0x5f
    · refine ⟨12, put v 11 0x5f, ?_, rfl, rfl, rfl, rfl, rfl⟩
      rw [headerTest w 7, if_neg join, trimTest v 5, if_pos (show v 14 = 0x5f from trim)]
    let x := put v 11 0x5f
    by_cases path : w 14 = 0xcf
    · refine ⟨14, put x 11 0xcf, ?_, rfl, rfl, rfl, rfl, rfl⟩
      rw [headerTest w 9, if_neg join, trimTest v 7, if_neg (show v 14 ≠ 0x5f from trim),
        pathTest x 5, if_pos (show x 14 = 0xcf from path)]
    let y := put x 11 0xcf
    have stream : y 15 = 1 := ((op.resolve_left join).resolve_left trim).resolve_left path
    refine ⟨16, put y 11 1, ?_, rfl, rfl, rfl, rfl, rfl⟩
    rw [headerTest w 11, if_neg join, trimTest v 9, if_neg (show v 14 ≠ 0x5f from trim),
      pathTest x 7, if_neg (show x 14 ≠ 0xcf from path), streamTest y 5, if_pos stream]
  obtain ⟨n, u, path, machine, bytes, codeAt, dst, mode⟩ := reach
  refine ⟨n, _, path.trans (directCall u), rfl, machine, ?_, ?_, dst, ?_⟩
  · exact (congrArg (add · 0) bytes).trans (move reader)
  · exact (congrArg (add · 0) codeAt).trans (move (by omega))
  · exact (congrArg (add · 0) (mode.trans (move scan))).trans (move scan)

theorem extension_policy_mask : ∀ h : Fin 256,
    h.val &&& 253 = 48 ↔ h.val = 0x30 ∨ h.val = 0x32 := by decide +kernel

private theorem policyTest (w : Registers) (k : Nat) :
    runSegment code rv (k+3) (walkStep+253) w =
      let t := put (put w 10 (w 12 &&& 253)) 11 48
      if w 12 &&& 253 ≠ 48 then runSegment code rv k (walkStep+311) t
      else runSegment code rv k (walkStep+256) t := by
  rw [Indexed.replay_eq]; rfl

theorem extension_policy (w : Registers) (op : w 12 = 0x30 ∨ w 12 = 0x32)
    (machine : w 19 < 2^64) (reader : w 18 < 2^64)
    (dst : w 9 < 2^64) (scan : w 8 < 2^64) :
    ∃ t, runSegment code rv 10 (walkStep+253) w = .tail (address extensionPC) t ∧
      ExtensionArgs t (w 19) (w 18) (w 12) (w 9) (w 8) := by
  have mask : w 12 &&& 253 = 48 := (extension_policy_mask ⟨w 12, by omega⟩).mpr op
  rw [policyTest w 7]
  dsimp only
  rw [if_neg (show ¬ (w 12 &&& 253 ≠ 48) from fun h => h mask)]
  let t := put (put w 10 (w 12 &&& 253)) 11 48
  let u := put (put (put t 10 (add (w 19) 0)) 11 (add (w 18) 0)) 13 (add (w 9) 0)
  have hit := sharedCall u
  rw [Indexed.replay_eq] at hit ⊢
  exact ⟨_, hit, rfl, move machine, move reader, rfl, move dst, move scan⟩

theorem extension_result (w : Registers) :
    ∃ t, runSegment code rv 3 (walkStep+144) w = .tail (address (walkStep+160)) t ∧
      t 10 = if w 10 = 1 then 3 else w 10 := by
  have branch : runSegment code rv 3 (walkStep+144) w =
      if w 10 = 1 then .tail (address (walkStep+160)) (put (put w 11 1) 10 3)
      else .tail (address (walkStep+160)) (put w 11 1) := by
    rw [Indexed.replay_eq]; rfl
  rw [branch]
  split <;> exact ⟨_, rfl, rfl⟩

end RegScript.RV64.Verifier

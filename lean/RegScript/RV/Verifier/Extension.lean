import RegScript.RV.Verifier.Indexed
import RegScript.RV.Verifier.Markers

/-! Extension dispatch from a direct header, a policy selector or the
transaction field in the unary family. -/
namespace RegScript.RV64.Verifier

set_option maxRecDepth 65536
set_option maxHeartbeats 6000000

def extensionPC := 7844

def directExtension (h : Nat) : Prop :=
  h / 16 = 6 ∨ h = 0x5f ∨ h = 0xcf ∨ h / 16 = 1

def ExtensionArgs (t : Registers) (machine reader op dst scan : Nat) : Prop :=
  t 1 = address (walkStep+154) ∧ t 10 = machine ∧ t 11 = reader ∧
  t 12 = op ∧ t 13 = dst ∧ t 14 = scan

private theorem sharedCall (w : Registers) :
    runSegment code rv 3 (walkStep+151) w =
      .tail (address extensionPC) (put (put w 14 (add (w 8) 0)) 1 (address (walkStep+154))) := by
  have call : Replay.callTarget code (walkStep+152) = some (address extensionPC) := by
    rw [Indexed.direct_eq]; rfl
  have hit := Replay.direct_call call (put w 14 (add (w 8) 0))
  rw [Indexed.replay_eq] at hit ⊢
  exact hit

private theorem directCall (w : Registers) :
    runSegment code rv 5 (walkStep+149) w =
      .tail (address extensionPC) (put (put (put (put w 11 (add (w 12) 0))
        12 (add (w 15) 0)) 14 (add (w 8) 0)) 1 (address (walkStep+154))) := by
  have hit := sharedCall (put (put w 11 (add (w 12) 0)) 12 (add (w 15) 0))
  rw [Indexed.replay_eq] at hit ⊢
  exact hit

private def splitHeader (w : Registers) :=
  put (put (put (put w 8 (add (w 11) 0)) 16 (w 15 / 16)) 11 6) 13 (w 15 % 16)

private theorem headerTest (w : Registers) (k : Nat) :
    runSegment code rv (k+5) (walkStep+67) w =
      if w 15 / 16 = 6 then runSegment code rv k (walkStep+149) (splitHeader w)
      else runSegment code rv k (walkStep+72) (splitHeader w) := by
  rw [Indexed.replay_eq]
  unfold splitHeader
  rw [show w 15 % 16 = w 15 &&& 15 from (Nat.and_two_pow_sub_one_eq_mod _ 4).symm,
    show w 15 / 16 = w 15 >>> 4 from (Nat.shiftRight_eq_div_pow (w 15) 4).symm]
  rfl

private theorem trimTest (w : Registers) (k : Nat) :
    runSegment code rv (k+2) (walkStep+72) w =
      if w 15 = 0x5f then runSegment code rv k (walkStep+149) (put w 11 0x5f)
      else runSegment code rv k (walkStep+74) (put w 11 0x5f) := by
  rw [Indexed.replay_eq]; rfl

private theorem pathTest (w : Registers) (k : Nat) :
    runSegment code rv (k+2) (walkStep+74) w =
      if w 15 = 0xcf then runSegment code rv k (walkStep+149) (put w 11 0xcf)
      else runSegment code rv k (walkStep+76) (put w 11 0xcf) := by
  rw [Indexed.replay_eq]; rfl

private theorem streamTest (w : Registers) (k : Nat) :
    runSegment code rv (k+2) (walkStep+76) w =
      if w 16 = 1 then runSegment code rv k (walkStep+149) (put w 11 1)
      else runSegment code rv k (walkStep+78) (put w 11 1) := by
  rw [Indexed.replay_eq]; rfl

private theorem move {x : Nat} (small : x < 2^64) : add x 0 = x :=
  Nat.mod_eq_of_lt small

theorem extension_header (w : Registers) (header : w 15 < 256)
    (scan : w 11 < 2^64) (reader : w 12 < 2^64) (op : directExtension (w 15)) :
    ∃ n t, runSegment code rv n (walkStep+67) w = .tail (address extensionPC) t ∧
      ExtensionArgs t (w 10) (w 12) (w 15) (w 15 % 16) (w 11) := by
  have reach : ∃ n u, runSegment code rv n (walkStep+67) w =
      runSegment code rv 5 (walkStep+149) u ∧ u 10 = w 10 ∧ u 12 = w 12 ∧
      u 15 = w 15 ∧ u 13 = w 15 % 16 ∧ u 8 = add (w 11) 0 := by
    by_cases join : w 15 / 16 = 6
    · refine ⟨10, splitHeader w, ?_, rfl, rfl, rfl, rfl, rfl⟩
      rw [headerTest w 5, if_pos join]
    let v := splitHeader w
    by_cases trim : w 15 = 0x5f
    · refine ⟨12, put v 11 0x5f, ?_, rfl, rfl, rfl, rfl, rfl⟩
      rw [headerTest w 7, if_neg join, trimTest v 5, if_pos (show v 15 = 0x5f from trim)]
    let x := put v 11 0x5f
    by_cases path : w 15 = 0xcf
    · refine ⟨14, put x 11 0xcf, ?_, rfl, rfl, rfl, rfl, rfl⟩
      rw [headerTest w 9, if_neg join, trimTest v 7, if_neg (show v 15 ≠ 0x5f from trim),
        pathTest x 5, if_pos (show x 15 = 0xcf from path)]
    let y := put x 11 0xcf
    have stream : y 16 = 1 := ((op.resolve_left join).resolve_left trim).resolve_left path
    refine ⟨16, put y 11 1, ?_, rfl, rfl, rfl, rfl, rfl⟩
    rw [headerTest w 11, if_neg join, trimTest v 9, if_neg (show v 15 ≠ 0x5f from trim),
      pathTest x 7, if_neg (show x 15 ≠ 0xcf from path), streamTest y 5, if_pos stream]
  obtain ⟨n, u, path, machine, bytes, codeAt, dst, mode⟩ := reach
  refine ⟨n, _, path.trans (directCall u), rfl, machine, ?_, ?_, dst, ?_⟩
  · exact (congrArg (add · 0) bytes).trans (move reader)
  · exact (congrArg (add · 0) codeAt).trans (move (by omega))
  · exact (congrArg (add · 0) (mode.trans (move scan))).trans (move scan)

theorem extension_policy (w : Registers) (op : w 14 = 0x32)
    (reader : w 9 < 2^64) (scan : w 8 < 2^64) :
    ∃ t, runSegment code rv 8 (walkStep+256) w = .tail (address extensionPC) t ∧
      ExtensionArgs t (w 10) (w 9) (w 14) (w 13) (w 8) := by
  let u := put (put (put w 11 50) 12 50) 11 (add (w 9) 0)
  have setup : runSegment code rv 8 (walkStep+256) w = runSegment code rv 3 (walkStep+151) u := by
    have test : runSegment code rv 8 (walkStep+256) w =
        if w 14 ≠ 50 then runSegment code rv 6 (walkStep+381) (put w 11 50)
        else runSegment code rv 3 (walkStep+151) u := by
      rw [Indexed.replay_eq]; rfl
    rw [test, if_neg (not_not_intro op)]
  rw [setup, sharedCall]
  exact ⟨_, rfl, rfl, rfl, move reader, op.symm, rfl, move scan⟩

theorem extension_txget (w : Registers) (op : w 9 ≤ 79)
    (reader : w 12 < 2^64) (scan : w 8 < 2^64) :
    ∃ t, runSegment code rv 8 (walkStep+424) w = .tail (address extensionPC) t ∧
      ExtensionArgs t (w 10) (w 12) (w 9) (w 13) (w 8) := by
  let u := put (put (put w 15 79) 11 (add (w 12) 0)) 12 (add (w 9) 0)
  have test : runSegment code rv 8 (walkStep+424) w =
      if 79 < w 9 then runSegment code rv 6 (walkStep+458) (put w 15 79)
      else runSegment code rv 3 (walkStep+151) u := by
    rw [Indexed.replay_eq]; rfl
  rw [test, if_neg (by omega), sharedCall]
  exact ⟨_, rfl, rfl, rfl, move reader, move (by omega), rfl, move scan⟩

theorem extension_result (w : Registers) :
    ∃ t, runSegment code rv 3 (walkStep+154) w = .tail (address (walkStep+170)) t ∧
      t 10 = if w 10 = 1 then 3 else w 10 := by
  have branch : runSegment code rv 3 (walkStep+154) w =
      if w 10 = 1 then .tail (address (walkStep+170)) (put (put w 11 1) 10 3)
      else .tail (address (walkStep+170)) (put w 11 1) := by
    rw [Indexed.replay_eq]; rfl
  rw [branch]
  split <;> exact ⟨_, rfl, rfl⟩

end RegScript.RV64.Verifier

import WalkExecControlBytes
import WalkExecMainRange

/-! Decide a sufficient condition for the public proof from the whole
  decoded program. A directory parse failure, invalid scan or SUCCESS
  cannot reach a main. A short budget can only remove a main path. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch

/-- Strip only the contiguous prefix of resident MOVEs. The classifier
    does not need to construct or evaluate the register file. -/
def afterMoves (width : Nat) (main : List UInt8) : List UInt8 :=
  match main with
  | b::0x15::sel::bs =>
    if b.toNat / 16 = 11 ∧ b.toNat % 16 < 15 ∧
        (sel.toNat < 15 ∨ 16 ≤ sel.toNat ∧ sel.toNat < 32 ∨
          32 ≤ sel.toNat ∧ sel.toNat < 48 ∧ RestrictedC.zeroLength sel.toNat ≤ width) then
      afterMoves width bs
    else main
  | _ => main

theorem afterMoves.assigns (width : Nat) (main : List UInt8) (file : Register → Bytes)
    (bounded : ∀ r, (file r).length ≤ 520) :
    ∃ final price n, Assigns width main (afterMoves width main) file final price n := by
  unfold afterMoves
  split
  · rename_i b sel bs
    split
    · rename_i ok
      obtain ⟨family, dst, src⟩ := ok
      have known : ∃ xs, AssignValue width file sel xs := by
        rcases src with reg | ⟨lo, hi⟩ | ⟨lo, hi, fits⟩
        · exact ⟨_, .register reg rfl (bounded _)⟩
        · exact ⟨_, .literal lo hi⟩
        exact ⟨_, .zero lo hi fits⟩
      obtain ⟨xs, value⟩ := known
      have next : ∀ r, (copyFile file b xs r).length ≤ 520 := by
        intro r
        unfold copyFile
        split
        · exact (value.release [] none).2
        exact bounded r
      obtain ⟨_, _, _, rest⟩ := afterMoves.assigns width bs (copyFile file b xs) next
      exact ⟨_, _, _, .step family dst value rest⟩
    exact ⟨_, _, _, .done⟩
  exact ⟨_, _, _, .done⟩

def programBytes (width : Nat) (program : List UInt8) : Bool :=
  match programDecision program with
  | .inl _ => true
  | .inr dir =>
    let bs := afterMoves width dir.main
    controlBytes bs.length 0 0 bs

theorem programBytes.sound {width : Nat} {program : List UInt8} {work : CSource.Charge.Work}
    (checked : programBytes width program = true) (dir : ReleaseControl.Directory)
    (live : preflightDecision program work = .inr dir) :
    MainRange width dir := by
  unfold preflightDecision at live
  split at live
  · unfold programBytes at checked
    rw [live] at checked
    obtain ⟨_, _, _, writes⟩ := afterMoves.assigns width dir.main (fun _ => []) (fun _ => Nat.zero_le _)
    exact ⟨_, _, _, _, writes, .ofBytes checked⟩
  contradiction

-- The bytes after an early SUCCESS need no main proof.
example : programDecision [0,0x80,0xb0] = .inl true ∧
    programBytes 1 [0,0x80,0xb0] = true := by decide +kernel

-- A malformed directory is handled by preflight.
example : programDecision [1] = .inl false ∧ programBytes 1 [1] = true := by decide +kernel

-- Verify each ordinal, using literal one on the first visit.
example : programBytes 1 [0,0x50,255,8,0x53,0x30,2,2,0x52,0x30,0x52,0x11] = true := by
  decide +kernel

-- A literal MOVE can be the whole main.
example : programBytes 1 [0,0xb0,0x15,0x11] = true := by decide +kernel

-- Overwrite register 14, retaining the intervening assignment to 0.
-- Check both registers in the tail of a main that passes preflight.
example :
    let p : List UInt8 := [0,0xbe,0x15,0x10,0xb0,0x15,0x13,0xbe,0x15,0x11,0x52,14,0x52,0]
    (programDecision p).isRight = true ∧ programBytes 1 p = true := by decide +kernel

example (dir : ReleaseControl.Directory) :
    let verify := fun file => (Tests.sources file (ReleaseInterpreter.initialBanks dir.banks)).verify
    let first := copyFile (fun _ => []) 0xbe [0]
    let last := copyFile (copyFile first 0xb0 [3]) 0xbe [1]
    verify first 14 none = none ∧ verify last 14 none = some 1 ∧ verify last 0 none = some 1 :=
  ⟨rfl, rfl, rfl⟩

-- A VERIFY selector may itself equal the MOVE kind byte.
example : programBytes 1 [0,0x52,0x15,0x52,0x11] = true := by decide +kernel

-- Copy a literal from register 14 to 0, copy register 0 to itself,
-- then clear 14 from the still empty register 1. VERIFY reads 0.
example :
    let p : List UInt8 := [0,0xbe,0x15,0x11,0xb0,0x15,14,0xb0,0x15,0,0xbe,0x15,1,0x52,0]
    (programDecision p).isRight = true ∧ programBytes 1 p = true := by decide +kernel

-- Four dispatches and three nonempty spans cost seven units in total.
example (dir : ReleaseControl.Directory) :
    let first := copyFile (fun _ => []) 0xbe [1]
    let copied := copyFile (copyFile first 0xb0 [1]) 0xb0 [1]
    let last := copyFile copied 0xbe []
    let test := Tests.sources last (ReleaseInterpreter.initialBanks dir.banks)
    Assigns 1 [0xbe,0x15,0x11,0xb0,0x15,14,0xb0,0x15,0,0xbe,0x15,1,0x52,0]
      [0x52,0] (fun _ => []) last 7 4 ∧
      test.verify 0 none = some 1 ∧ test.verify 14 none = none := by
  refine ⟨?_, rfl, rfl⟩
  refine .step (price := 5) rfl (by decide) (.literal (by decide) (by decide)) ?_
  refine .step (xs := [1]) (price := 3) rfl (by decide) (.register (by decide) rfl (by decide)) ?_
  refine .step (xs := [1]) (price := 1) rfl (by decide) (.register (by decide) rfl (by decide)) ?_
  refine .step (xs := []) (price := 0) rfl (by decide) (.register (by decide) rfl (by decide)) ?_
  exact .done

-- A 256-byte zero source fits exactly at width 256. The following copy
-- reads that entire register before VERIFY rejects its all-zero contents.
example :
    let p : List UInt8 := [0,0xb0,0x15,0x21,0xb1,0x15,0,0x52,1]
    (programDecision p).isRight = true ∧ programBytes 256 p = true ∧
      programBytes 255 p = false := by decide +kernel

-- A MOVE after VERIFY falls outside this proof.
example : programBytes 1 [0,0xb0,0x15,0x11,0x52,0,0xbe,0x15,0x1f] = false := by decide +kernel

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight

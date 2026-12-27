import WalkArenaWorkspace

/-! Account for the first call after scanning. The memset destination
  and byte count come from the linked instructions. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Preflight

open Native.Scan CSource.ReleaseScan

open CSource.Charge

variable {domain : Nat → Prop} {v w t r u caller : Registers} {s : Cpu} {m a z : RAM}
  {text bytes : List Nat} {site fuel pc addr workspace origin slots width size count : Nat}
  {program : List UInt8} {work : Work} {dir : ReleaseControl.Directory}

private theorem lengthValues (op : Alu) (w : Registers) (workspace pc : Nat) :
    let t := put (lengthArgs op w workspace) 1 (address pc)
    Restores w t ∧ t 1 = address pc ∧ t 10 = op.plus workspace 1036 ∧
      t 11 = op.plus 0 0 ∧ t 12 = op.plus 0 30 := by
  refine ⟨?_, rfl, rfl, rfl, rfl⟩
  intro k ne quiet
  have free : k ≠ 10 ∧ k ≠ 11 ∧ k ≠ 12 := by simp [volatile] at quiet; omega
  simp only [lengthArgs, put, free, ne, ↓reduceIte]

theorem ArenaStart.reset (code : ArenaStart (loadLinked text 0) site) (image : Link.Image text)
    (args : TableArgs domain v w) (entry : DequeCaller domain v caller pc)
    (space : ArenaSpace domain v workspace slots width)
    (hit : Link.AtPC text domain s fuel (site+43) w m)
    (pointer : readLE m 8 (v 10) = workspace) {post : Cpu → Prop}
    (resume : ∀ back t, Ready back t (ptr (site+49)) →
      Covers back (clearLengths m workspace) domain → Restores w t →
      Link.ThroughFills text domain post back) :
    Link.ThroughFills text domain post s := by
  let target := put (lengthArgs rv w workspace) 1 (address (site+49))
  have := entry.machine
  have := entry.room
  have := space.fits
  have := space.headerSize
  have jump : Link.AtPC text domain s (fuel+6) 49153 target m := by
    apply hit.then_segment image (by decide)
    rw [code.lengths, args.machine,
      show rv.plus (v 10) 0 = v 10 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun k lo hi => entry.mapped k (by omega) (by omega)) pointer ?_
    rw [Replay.direct_call code.clear]
    exact Link.Reaches.tail _ _ _ _
  obtain ⟨saved, link, dest, byte, len⟩ := lengthValues rv w workspace (site+49)
  rw [show rv.plus workspace 1036 = workspace+1036 from Nat.mod_eq_of_lt (by omega)] at dest
  change target 11 = 0 at byte
  change target 12 = 30 at len
  change target 10 = workspace+1036 at dest
  have valid : Link.FillCall domain target (site+49) := by
    refine ⟨link, ?_, ?_⟩
    · rw [dest, len]; omega
    rw [dest, len]
    exact fun k lo hi => space.mapped k (by omega) (by omega)
  apply Link.ThroughFills.call jump valid
  intro back t ready ram same
  rw [dest, byte, len] at ram
  exact resume _ _ ready ram (composeSaved saved same)

theorem clearLengths.stack (space : ArenaSpace domain v workspace slots width)
    (k : Nat) (lo : v 2 ≤ k) (hi : k < v 2+22576) :
    clearLengths m workspace k = m k := by
  have := space.safe.1
  have := space.headerSize
  exact if_neg (by omega)

theorem clearLengths.machine (space : ArenaSpace domain v workspace slots width)
    (k : Nat) (lo : v 10 ≤ k) (hi : k < v 10+352) :
    clearLengths m workspace k = m k := by
  have := space.safe.2
  have := space.headerSize
  exact if_neg (by omega)

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch

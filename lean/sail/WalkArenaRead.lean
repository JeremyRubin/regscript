import WalkArenaClear

/-! The complete bank scan determines all three fields loaded here,
  including the synthesized default queue when the wire table is empty. -/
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

structure ArenaRegs (w : Registers) (workspace count : Nat) : Prop where
  base : w 19 = workspace
  offset : w 21 = workspace+2047
  cursors : w 18 = count

theorem ArenaRegs.after (regs : ArenaRegs w workspace count) (saved : Restores w t) :
    ArenaRegs t workspace count :=
  ⟨(saved 19 (by decide) rfl).trans regs.base, (saved 21 (by decide) rfl).trans regs.offset,
    (saved 18 (by decide) rfl).trans regs.cursors⟩

private theorem arenaValues (op : Alu) (w r : Registers) (workspace flag size count : Nat)
    (saved : Restores w r) :
    let t := arenaArgs op r workspace flag size count
    Steady w t ∧ t 19 = workspace ∧ t 21 = op.plus workspace 2047 ∧ t 18 = count ∧
      t 11 = size := by
  refine ⟨?_, rfl, rfl, rfl, rfl⟩
  intro k ne quiet _ a b c _
  have free : k ≠ 10 ∧ k ≠ 11 := by simp [volatile] at quiet; omega
  simp only [arenaArgs, put, free, a, b, c, ↓reduceIte, saved k ne quiet]

def arenaBranch (site : Nat) (dir : ReleaseControl.Directory) :=
  if arrayFlag dir then site+55 else site+154

theorem ArenaStart.read (code : ArenaStart (loadLinked text 0) site) (image : Link.Image text)
    (args : TableArgs domain v w) (entry : DequeCaller domain v caller pc)
    (space : ArenaSpace domain v workspace slots width)
    (data : RuntimeDirectory domain v m program origin addr bytes dir)
    (pointer : readLE m 8 (v 10) = workspace)
    (ready : Ready s r (ptr (site+49))) (ram : Covers s (clearLengths m workspace) domain)
    (saved : Restores w r) :
    ∃ t, Link.AtPC text domain s 6 (arenaBranch site dir) t (clearLengths m workspace) ∧
      Steady w t ∧ ArenaRegs t workspace dir.cursorBanks.length ∧ t 11 = storageBytes dir := by
  obtain ⟨same, base, offset, cursors, size⟩ :=
    arenaValues rv w r workspace (arrayFlag dir).toNat (storageBytes dir) dir.cursorBanks.length saved
  have := space.fits
  have := entry.top
  have := entry.fits 2
  have := entry.machine
  have := entry.room
  rw [show rv.plus workspace 2047 = workspace+2047 from Nat.mod_eq_of_lt (by omega)] at offset
  refine ⟨_, ?_, same, ⟨base, offset, cursors⟩, size⟩
  apply image.segment (by decide) ready ram
  rw [code.fields, saved 8 (by decide) rfl, args.machine, saved 20 (by decide) rfl, args.baseAddress,
    show rv.plus (v 10) 0 = v 10 from Nat.mod_eq_of_lt (by omega),
    show rv.plus (v 2+9728) (2^64-8) = v 2+9720 by simp only [rv, add]; omega,
    show rv.plus (v 2+9728) 4 = v 2+9732 from Nat.mod_eq_of_lt (by omega),
    show rv.plus (v 2+9728) 8 = v 2+9736 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load (fun k lo hi => entry.mapped k (by omega) (by omega))
    ((read_same _ _ (fun k lo hi => clearLengths.machine space k lo (by omega))).trans pointer) ?_
  have keep (p n : Nat) (lo : v 2 ≤ p) (hi : p+n ≤ v 2+22576) :
      readLE (clearLengths m workspace) n p = readLE m n p :=
    read_same _ _ (fun k low high => clearLengths.stack space k (by omega) (by omega))
  refine Link.Reaches.load (fun k lo hi => data.stack k (by omega) (by omega))
    ((keep _ _ (by omega) (by omega)).trans data.storage.rows.arrays) ?_
  refine Link.Reaches.load (fun k lo hi => data.stack k (by omega) (by omega))
    ((keep _ _ (by omega) (by omega)).trans data.storage.size) ?_
  refine Link.Reaches.load (fun k lo hi => data.stack k (by omega) (by omega))
    ((keep _ _ (by omega) (by omega)).trans data.cursors) ?_
  unfold arenaBranch arrayFlag
  cases (residentBanks dir.banks).any ReleaseDirectory.Bank.array <;> exact Link.Reaches.tail _ _ _ _

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch

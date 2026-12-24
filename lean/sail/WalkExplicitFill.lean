import WalkExplicitTest
import Link.Fill

/-! The cursor range may be empty, including at cursor 255. Even a
  zero-length range goes through the imported memset in this binary. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Preflight

open Native.Scan CSource.ReleaseScan

variable {domain : Nat → Prop} {v r w t u caller : Registers} {s : Cpu} {m a z : RAM}
  {text bytes : List Nat} {origin len site fuel pc addr workspace n i j used left : Nat}
  {hdr : Compute.Header} {xs ys tail : ReleaseDirectory.Wire} {program : List UInt8}
  {ids : List UInt8} {banks : List ReleaseDirectory.Bank} {bank : ReleaseDirectory.Bank}
  {raw cap cursors width stride count : Nat}

def cursorFill (v : Registers) (m : RAM) (i count cursors : Nat) :=
  Link.fillBytes m (v 2+9776+count) i cursors

private theorem fillValues (op : Alu) (w : Registers) (pc : Nat) :
    let t := put (fillRegs op w) 1 (address pc)
    Restores w t ∧ t 1 = address pc ∧ t 10 = op.plus (w 22) (w 10) ∧
      t 11 = op.plus (w 18) 0 ∧ t 12 = op.plus (w 19) 0 := by
  refine ⟨?_, rfl, rfl, rfl, rfl⟩
  intro k ne quiet
  have free : k ≠ 10 ∧ k ≠ 11 ∧ k ≠ 12 := by simp [volatile] at quiet; omega
  simp only [fillRegs, put, free, ne, ↓reduceIte]

theorem BankTest.transfer (code : BankTest (loadLinked text 0) site) (image : Link.Image text)
    (bounds : FieldBounds domain v origin len) (hit : Link.AtPC text domain s fuel (site-230) w m)
    (regs : BankRegs v w i left) (small : i < 64) (size : w 10 = count) (request : w 19 = cursors)
    (fits : count+cursors ≤ 255) :
    ∃ t, Link.AtPC text domain s (fuel+5) 49153 t m ∧ Link.FillCall domain t (site-225) ∧
      Restores w t ∧ t 10 = v 2+9776+count ∧ t 11 = i ∧ t 12 = cursors := by
  obtain ⟨saved, link, dest, byte, length⟩ := fillValues rv w (site-225)
  have room := bounds.room
  rw [regs.cursorBase, size,
    show rv.plus (v 2+9776) count = v 2+9776+count from Nat.mod_eq_of_lt (by omega)] at dest
  rw [regs.index, show rv.plus i 0 = i from Nat.mod_eq_of_lt (by omega)] at byte
  rw [request, show rv.plus cursors 0 = cursors from Nat.mod_eq_of_lt (by omega)] at length
  refine ⟨_, ?_, ⟨link, ?_, ?_⟩, saved, dest, byte, length⟩
  · apply hit.then_tail image (by decide)
    rw [code.args, Replay.direct_call code.call, code.link]
  · rw [dest, length]; omega
  rw [dest, length]
  exact fun p lo hi => bounds.stack p (by omega) (by omega)

theorem BankTest.fill (code : BankTest (loadLinked text 0) site) (image : Link.Image text)
    (bounds : FieldBounds domain v origin len) (hit : Link.AtPC text domain s fuel (site-230) w m)
    (regs : BankRegs v w i left) (small : i < 64) (size : w 10 = count) (request : w 19 = cursors)
    (fits : count+cursors ≤ 255) {post : Cpu → Prop}
    (resume : ∀ back t, Ready back t (ptr (site-225)) →
      Covers back (cursorFill v m i count cursors) domain →
      Restores w t → t 19 = cursors → Link.ThroughFills text domain post back) :
    Link.ThroughFills text domain post s := by
  obtain ⟨_, step, call, kept, dest, byte, length⟩ :=
    code.transfer image bounds hit regs small size request fits
  apply Link.ThroughFills.call step call
  intro back t ready covered same
  rw [dest, byte, length] at covered
  have saved := composeSaved kept same
  exact resume back t ready covered saved ((saved 19 (by decide) rfl).trans request)

theorem cursorFill.writes (fits : count+cursors ≤ 255) :
    BankWrites v (cursorFill v m i count cursors) m := by
  intro k _ fields _ _ _
  exact if_neg (by omega)

theorem cursorFill.keep (k : Nat) (out : k < v 2+9776+count ∨ v 2+9776+count+cursors ≤ k) :
    cursorFill v m i count cursors k = m k := if_neg (by omega)

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch

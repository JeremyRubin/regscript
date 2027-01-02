import WalkAluRead
import WalkExtendedScan

/-! Connect the grouped ALU handler to the active physical grammar. -/
namespace RegScript.RV64.SailProof.WalkBatch.Grouped

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {domain : Nat → Prop} {v u w : Registers} {pc p len start site byte fuel : Nat}
  {m a : RAM} {s : Cpu} {text : List Nat} {bs : List UInt8} {b x y : UInt8}

theorem physical (dir : ReleaseControl.Directory) (current : Option Nat) (depth : Nat)
    (family : b.toNat / 16 = 8) :
    ReleaseRange.physical Extensions.reader dir current depth b bs = scanned bs := by
  have op : Extensions.opcode b [] = none :=
    (show ∀ i : Fin 256, let h := UInt8.ofFin i
      h.toNat / 16 = 8 → Extensions.opcode h [] = none by decide +kernel) b.toFin family
  have fixed : Extensions.opcode b bs = Extensions.opcode b [] := by
    unfold Extensions.opcode
    simp only [family, show (8 : Nat) ≠ 11 by decide, show (8 : Nat) ≠ 13 by decide, ↓reduceIte]
  rw [ReleaseRange.physical, Extensions.reader, fixed, op]
  simp only [Extensions.Packing.scan_alu family, Extensions.Alu.scan, family, ↓reduceIte]
  match bs with
  | [] | [_] => rfl
  | x::y::tail => by_cases reserved : Extensions.Alu.slot x y ≥ 996 <;>
    simp only [reserved, scanned, ↓reduceIte] <;> rfl

theorem Reader.scan {bytes : List Nat} {addr : Nat} (r : Reader text start site byte)
    (dir : ReleaseControl.Directory) (current : Option Nat) (depth : Nat)
    (headers : Headers text bytes addr start)
    (entry : Ready s v (ptr start)) (ram : Covers s m domain) (h : Caller domain v pc p len)
    (input : OperandReader (v 12) p len m (b::bs)) (scan : v 11 ≠ 0)
    (rom : Constants domain v addr bytes m) (family : b.toNat / 16 = 8) :
    OperandStep text domain s v pc p len m
      (ReleaseRange.physical Extensions.reader dir current depth b bs) := by
  obtain ⟨loop, ordinary, route⟩ : b ≠ 0x50 ∧ ¬ extended b ∧ handler b = 234 :=
    (show ∀ i : Fin 256, let a := UInt8.ofFin i
      a.toNat / 16 = 8 → a ≠ 0x50 ∧ ¬ extended a ∧ handler a = 234 by decide +kernel)
      b.toFin family
  have normal : Pending b := by unfold Pending; rw [route]; decide
  obtain ⟨_, w, keep, frame, hit⟩ := headers.scan entry ram h input scan normal
    ⟨rom.toRodata, rom.protectedTable⟩
  rw [route] at hit
  obtain ⟨mode, rd, _, _, _, _⟩ := keep.fields h loop ordinary
  have setup := r.code.args rv w
  rw [Replay.direct_call r.code.call] at setup
  have call := hit.then_tail r.leaf.toImage (by decide) setup
  have live : Frame domain v pc (put (args rv w) 1 (address (start+240)))
      (consumed v len b bs m) := by
    unfold args
    iterate 5 refine Frame.write ?_ _ _ (by decide)
    exact frame
  rw [physical dir current depth family]
  refine r.read h call live rfl (h.afterHeader input) h.consumedOutside ?_ ?_ scan
  · change rv.plus (w 12) 0 = _
    rw [rd]; exact Nat.mod_eq_of_lt (h.fits 12)
  · change rv.plus (w 8) 0 = _
    rw [mode]; exact Nat.mod_eq_of_lt (h.fits 11)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Grouped

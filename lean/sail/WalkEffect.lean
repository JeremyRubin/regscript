import WalkPolicyCall
import RegScript.CSource.Header.EffectFrame

/-! Packed effect headers select a policy kind from a linked byte table.
  Unassigned slots return a marker without reading the table. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Effect

def blocked (op : Alu) (dst : Nat) :=
  op.mask (op.right (op.plus 0x10000 (2^64-997)) (dst % 64)) 1

def tested (op : Alu) (w : Registers) :=
  let t := put (put w 11 0x10000) 11 (op.plus 0x10000 (2^64-997))
  let t := put t 11 (op.right (op.plus 0x10000 (2^64-997)) (w 13 % 64))
  put t 11 (blocked op (w 13))

def selected (op : Alu) (w : Registers) (kind : Nat) :=
  let t := put (put w 10 0x1c000) 10 (op.plus 0x1c000 (2^64-1956))
  put (put t 10 (op.plus (op.plus 0x1c000 (2^64-1956)) (w 13))) 13 kind

structure Code (code : List Insn) (start : Nat) : Prop where
  test : ∀ op w, runSegment code op 5 (start+296) w =
    let t := tested op w
    if blocked op (w 13) ≠ 0 then .tail (address (start+160)) t
    else .tail (address (start+301)) t
  select : ∀ op w, runSegment code op 5 (start+301) w =
    .read 1 (op.plus (op.plus (op.plus 0x1c000 (2^64-1956)) (w 13)) 0) fun kind =>
      let t := selected op w kind
      if w 8 = 0 then .tail (address (start+420)) t else .tail (address (start+306)) t

structure Table (domain : Nat → Prop) (m : RAM) : Prop where
  mapped : Mapped domain 16 0x1b85c
  values : ∀ i : Fin 16, readLE m 1 (0x1b85c + i.val) =
    ((ReleaseEffectFields.kind (80 + i.val).toUInt8).getD 0).toNat

variable {domain : Nat → Prop} {v w u : Registers}
  {pc p len start policy byte compact take site addr fuel : Nat}
  {m a : RAM} {s : Cpu} {text bytes : List Nat} {bs : List UInt8} {kind : UInt8}
variable {b : UInt8} {d pos : Nat} {wire : List UInt8}

theorem Table.of_rodata (rom : Link.Rodata domain 0x1b658 bytes m)
    (within : 532 ≤ bytes.length)
    (eq : ∀ i : Fin 16, readLE (Link.dataBytes bytes) 1 (516 + i.val) =
      ((ReleaseEffectFields.kind (80 + i.val).toUInt8).getD 0).toNat) :
    Table domain m := by
  refine ⟨fun i lo hi => rom.mapped i (by omega) (by omega), ?_⟩
  intro i
  have load := rom.load (offset := 516 + i.val) (n := 1) (by omega)
  rw [← Nat.add_assoc] at load
  exact load.2.trans (eq i)

theorem fields (family : b.toNat / 16 = 5) :
    lo b < 16 ∧ (80 + lo b).toUInt8 = b ∧
      (blocked rv (lo b) ≠ 0 ↔ ReleaseEffectFields.kind b = none) :=
  (show ∀ i : Fin 256, let h := UInt8.ofFin i
    i.val / 16 = 5 → lo h < 16 ∧ (80 + lo h).toUInt8 = h ∧
      (blocked rv (lo h) ≠ 0 ↔ ReleaseEffectFields.kind h = none)
    by decide +kernel) b.toFin family

theorem operands (assigned : ReleaseEffectFields.kind b = some kind)
    (out : OperandStep text domain s v pc p len m
      (Wire.CPolicyFrame.framed (CSource.ReleaseFrame.scanPolicyFormat kind).toNat kind bs)) :
    OperandStep text domain s v pc p len m (ReleaseEffectFields.control b bs) := by
  simp only [ReleaseEffectFields.control, assigned, ← CSource.HeaderEffects.of_kind assigned]
  obtain ⟨a, away, result⟩ := out
  refine ⟨a, away, ?_⟩
  cases eq : Wire.CPolicyFrame.framed (CSource.ReleaseFrame.scanPolicyFormat kind).toNat kind bs with
  | none => rw [eq] at result; exact result
  | some f => rw [eq] at result; cases f <;> exact result

theorem Code.load (code : Code (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+301) w a) (rom : Table domain a)
    (family : b.toNat / 16 = 5) (assigned : ReleaseEffectFields.kind b = some kind)
    (dst : w 13 = lo b) (scan : w 8 ≠ 0) :
    Link.AtPC text domain s (fuel+5) (start+306) (selected rv w kind.toNat) a := by
  obtain ⟨small, header, _⟩ := fields family
  have data : readLE a 1 (0x1b85c + lo b) = kind.toNat := by
    have word := rom.values ⟨lo b, small⟩
    dsimp only at word
    rw [header, assigned] at word
    exact word
  have address : rv.plus (rv.plus (rv.plus 0x1c000 (2^64-1956)) (w 13)) 0 = 0x1b85c + lo b := by
    rw [dst]
    exact (show ∀ i : Fin 16, rv.plus (rv.plus (rv.plus 0x1c000 (2^64-1956)) i.val) 0 =
      0x1b85c + i.val by decide +kernel) ⟨lo b, small⟩
  apply hit.then_segment image (by decide)
  rw [code.select, address]
  refine Link.Reaches.load (fun i l h => rom.mapped i (by omega) (by omega)) data ?_
  dsimp only
  rw [if_neg scan]
  exact Link.Reaches.tail _ _ _ _

end Effect

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch

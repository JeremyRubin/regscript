import WalkDebit
import RegScript.CHeader

/-! The null-deque path tests for early success before dispatch
or debit. Later policy markers may require reading operands. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def mask (op : Alu) (hi : Nat) :=
  op.mask (op.right (op.plus 0x8000 0x104) (hi % 64)) 1

def special (op : Alu) (hi lo : Nat) :=
  op.mask (op.ltU (op.plus hi (2^64-5)) 1) (op.ltU 0 lo)

def setup (op : Alu) (w : Registers) :=
  put (put w 28 (op.plus 0 15)) 10 (op.plus 0 2)

def masked (op : Alu) (w : Registers) :=
  let t := put (put w 28 0x8000) 28 (op.plus 0x8000 0x104)
  let t := put t 28 (op.right (op.plus 0x8000 0x104) (w 14 % 64))
  put t 28 (mask op (w 14))

def control (op : Alu) (w : Registers) :=
  let delta := op.plus (w 14) (2^64-5)
  let t := put (put w 28 delta) 28 (op.ltU delta 1)
  let t := put t 29 (op.ltU 0 (w 8))
  put t 28 (special op (w 14) (w 8))

structure Marker (code : List Insn) (start : Nat) : Prop where
  high : ∀ op w, runSegment code op 3 (start+99) w =
    let t := setup op w
    if t 28 < w 14 then .tail (address (start+107)) t else .tail (address (start+102)) t
  bits : ∀ op w, runSegment code op 5 (start+102) w =
    let t := masked op w
    if mask op (w 14) ≠ 0 then .tail (address (start+161)) t else .tail (address (start+107)) t
  repeatOp : ∀ op w, runSegment code op 5 (start+107) w =
    let t := control op w
    if special op (w 14) (w 8) ≠ 0 then .tail (address (start+161)) t
    else .tail (address (start+112)) t
  last : ∀ op w, runSegment code op 2 (start+112) w =
    let t := put w 28 (op.plus 0 207)
    if w 15 ≠ t 28 then .tail (address (start+52)) t else .tail (address (start+114)) t
  jump : ∀ w, runSegment code rv 1 (start+114) w = .tail (address (start+161)) w

abbrev early (b : UInt8) := Wire.CHeader.action b 0 false = 1

def hi (b : UInt8) := rv.right b.toNat 4
def lo (b : UInt8) := rv.mask b.toNat 15

theorem classify (b : UInt8) :
    (mask rv (hi b) ≠ 0 ∨ special rv (hi b) (lo b) ≠ 0 ∨ b.toNat = 207) ↔ early b := by
  unfold early
  exact (show ∀ i : Fin 256,
    (mask rv (hi (UInt8.ofFin i)) ≠ 0 ∨ special rv (hi (UInt8.ofFin i)) (lo (UInt8.ofFin i)) ≠ 0 ∨
      (UInt8.ofFin i).toNat = 207) ↔ Wire.CHeader.action (UInt8.ofFin i) 0 false = 1 by
    decide +kernel) b.toFin

theorem early_frame (b : UInt8) (tail : List UInt8) (marked : early b) :
    Wire.frame b tail = some .success := by
  have eq : ∀ i : Fin 256, Wire.CHeader.action (UInt8.ofFin i) 0 false = 1 →
      i.val / 16 = 2 ∨ i.val / 16 = 8 ∨ i.val / 16 = 15 ∨
      (i.val / 16 = 5 ∧ UInt8.ofFin i ≠ 0x50) ∨ UInt8.ofFin i = 0xcf := by decide +kernel
  have cases : b.toNat / 16 = 2 ∨ b.toNat / 16 = 8 ∨ b.toNat / 16 = 15 ∨
      (b.toNat / 16 = 5 ∧ b ≠ 0x50) ∨ b = 0xcf := eq b.toFin marked
  rcases cases with h | h | h | ⟨h,ne⟩ | rfl
  · simp [Wire.frame, h]
  · simp [Wire.frame, h]
  · simp [Wire.frame, h]
  · simp [Wire.frame, h, ne]
  rfl

variable {domain : Nat → Prop} {v w : Registers} {pc p len start fuel : Nat}
  {m : RAM} {s : Cpu} {text : List Nat} {b : UInt8} {bs : List UInt8}

def Scratch (w t : Registers) :=
  ∀ i, i ≠ 10 → i ≠ 28 → i ≠ 29 → t i = w i

theorem Scratch.restores {t : Registers} (keep : Scratch w t) : Restores w t := by
  intro i _ q
  simp [volatile] at q
  exact keep i (by omega) (by omega) (by omega)

private def Choice (text : List Nat) (domain : Nat → Prop) (s : Cpu)
    (w : Registers) (dest : Nat) (m : RAM) :=
  ∃ cost t, Scratch w t ∧ t 10 = 2 ∧ Link.AtPC text domain s cost dest t m

private theorem Marker.cf (code : Marker (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+112) w m)
    (keep : Scratch v w) (status : w 10 = 2) (hdr : w 15 = b.toNat) :
    Choice text domain s v (if b.toNat = 207 then start+161 else start+52) m := by
  have last := code.last rv w
  dsimp only at last
  rw [hdr, show put w 28 (rv.plus 0 207) 28 = 207 by rfl] at last
  have stable : Scratch v (put w 28 (rv.plus 0 207)) := by
    intro i a x c
    rw [put, if_neg x, keep i a x c]
  by_cases cf : b.toNat = 207
  · rw [if_neg (fun ne => ne cf)] at last
    rw [if_pos cf]
    have next := hit.then_tail image (by decide) last
    exact ⟨_, _, stable, status, next.then_tail image (by decide) (code.jump _)⟩
  rw [if_pos cf] at last
  rw [if_neg cf]
  exact ⟨_, _, stable, status, hit.then_tail image (by decide) last⟩

private theorem Marker.repeated (code : Marker (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+107) w m)
    (keep : Scratch v w) (status : w 10 = 2)
    (hdr : w 15 = b.toNat) (upper : w 14 = hi b) (lower : w 8 = lo b) :
    Choice text domain s v (if special rv (hi b) (lo b) ≠ 0 ∨ b.toNat = 207 then start+161
      else start+52) m := by
  have test := code.repeatOp rv w
  dsimp only at test
  rw [upper, lower] at test
  have stable (op : Alu) : Scratch v (control op w) := by
    intro i a x c
    simp only [control, put, x, c, ↓reduceIte, keep i a x c]
  by_cases marked : special rv (hi b) (lo b) ≠ 0
  · rw [if_pos marked] at test
    rw [if_pos (Or.inl marked)]
    exact ⟨_, _, stable rv, status, hit.then_tail image (by decide) test⟩
  rw [if_neg marked] at test
  simp only [show ¬ (special rv (hi b) (lo b) ≠ 0) from marked, false_or]
  exact code.cf image (hit.then_tail image (by decide) test) (stable rv) status hdr

theorem Marker.path (code : Marker (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+99) w m)
    (hdr : w 15 = b.toNat) (upper : w 14 = hi b) (lower : w 8 = lo b) :
    ∃ cost t, Scratch w t ∧ t 10 = 2 ∧
      Link.AtPC text domain s cost (if early b then start+161 else start+52) t m := by
  have high := code.high rv w
  dsimp only at high
  have bound : hi b < 16 := by
    change b.toNat >>> 4 < 16
    rw [Nat.shiftRight_eq_div_pow]
    have := b.toNat_lt
    omega
  rw [upper, if_neg (show ¬ setup rv w 28 < hi b from
    Nat.not_lt_of_ge (show hi b ≤ 15 by omega))] at high
  have enter := hit.then_tail image (by decide) high
  have test := code.bits rv (setup rv w)
  dsimp only at test
  rw [show setup rv w 14 = hi b from upper] at test
  have stable (op : Alu) : Scratch w (masked op (setup op w)) := by
    intro i a x _
    simp only [masked, setup, put, x, a, ↓reduceIte]
  by_cases first : mask rv (hi b) ≠ 0
  · rw [if_pos first] at test
    rw [if_pos ((classify b).mp (.inl first))]
    exact ⟨_, _, stable rv, rfl, enter.then_tail image (by decide) test⟩
  rw [if_neg first] at test
  have rest : early b ↔ special rv (hi b) (lo b) ≠ 0 ∨ b.toNat = 207 :=
    (classify b).symm.trans (or_iff_right first)
  simp only [rest]
  exact code.repeated image (enter.then_tail image (by decide) test) (stable rv)
    rfl hdr upper lower

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch

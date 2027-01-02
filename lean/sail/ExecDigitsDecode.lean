import ExecDigitsRead
import ExecDigitsChargeCheck

/-! Decode DIGITS after its high and low bytes. The short encoding
  normalizes the selector in place. Only long forms read an offset. -/
namespace RegScript.RV64.SailProof.BaseOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier

inductive DigitEncoding (x : UInt8) : List UInt8 → UInt8 → UInt8 → Bool → Prop where
  | short (tag : 98 ≤ x ∧ x < 128) : DigitEncoding x [] (x-98) 0 true
  | long (off : UInt8) (tag : ¬ (98 ≤ x ∧ x < 128)) :
      DigitEncoding x [off] x off (decide (x ≥ 30 ∨ off ≠ 0))

namespace DigitsRead

variable {text : List Nat} {domain : Nat → Prop} {s : Cpu} {v w : Registers} {m : RAM}
  {start pc fuel byte source p total : Nat} {x hi lo off : UInt8} {rest extra : List UInt8}
  {ok : Bool}

private theorem tagCheck (x : UInt8) :
    (rv.signedKey (rv.signed 8 x.toNat) < rv.signedKey (rv.plus 0 98) ↔
      ¬(98 ≤ x ∧ x < 128)) ∧
    (98 ≤ x ∧ x < 128 → rv.plus (rv.signed 8 x.toNat) (2^64-98) = (x-98).toNat) :=
  (show ∀ i : Fin 256, let b := UInt8.ofFin i
    (rv.signedKey (rv.signed 8 b.toNat) < rv.signedKey (rv.plus 0 98) ↔
      ¬(98 ≤ b ∧ b < 128)) ∧
    (98 ≤ b ∧ b < 128 → rv.plus (rv.signed 8 b.toNat) (2^64-98) = (b-98).toNat)
    by decide +kernel) x.toFin

theorem decode (code : DigitsRead (loadLinked text 0) start byte source)
    (byteCode : ByteCode (loadLinked text 0) start byte) (layout : Layout (loadLinked text 0) start)
    (leaf : Link.Leaf text byte rsByteBytes) (hit : Link.AtPC text domain s fuel (start+207) w m)
    (active : ByteCaller domain v w pc m) (mapped : Mapped domain 1648 (base v))
    (above : v 2 ≤ v 11) (header : Mapped domain 24 (v 11)) (wire : Mapped domain total p)
    (apart : p+total ≤ base v ∨ v 2 ≤ p)
    (input : OperandReader (v 11) p total m (extra++rest))
    (high : readLE m 1 (base v+1583) = x.toNat)
    (form : DigitEncoding x extra hi off ok) :
    ∃ a, (∀ i, i ≠ base v+1583 → i ≠ base v+1560 → (i < v 11+16 ∨ v 11+24 ≤ i) → a i = m i) ∧
      OperandReader (v 11) p total a rest ∧ readLE a 1 (base v+1583) = hi.toNat ∧
      readLE a 1 (base v+1560) = off.toNat ∧
      if ok then ∃ u n, ByteCaller domain v u pc a ∧ u 10 = hi.toNat ∧
        Link.AtPC text domain s n (start+213) u a
      else PolicyOp.Answer text domain s v pc a false := by
  have := active.stack.top
  have := active.stack.fits 2
  let r := put (put w 10 (rv.signed 8 x.toNat)) 11 (rv.plus 0 98)
  have frame : ByteCaller domain v r pc m :=
    ⟨(active.put 10 _ (by decide)).put 11 _ (by decide), active.machine, active.dest, active.reader⟩
  have next : Link.AtPC text domain s (fuel+3)
      (if 98 ≤ x ∧ x < 128 then start+210 else start+382) r m := by
    apply hit.then_segment leaf.toImage (by decide)
    rw [code.format, active.sp, show rv.plus (base v) 1583 = base v+1583 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun i lo hi => mapped i (by omega) (by omega)) high ?_
    simp only [(tagCheck x).1, ite_not]
    split <;> exact Link.Reaches.tail _ _ _ _
  cases form with
  | short tag =>
    rw [if_pos tag] at next
    let a := storeLE (storeLE m 1 (base v+1583) (x-98).toNat) 1 (base v+1560) 0
    have kept (i : Nat) (hi : i ≠ base v+1583) (off : i ≠ base v+1560) : a i = m i :=
      (store_outside _ _ _ _ _ (by omega)).trans (store_outside _ _ _ _ _ (by omega))
    refine ⟨a, fun i h o _ => kept i h o, input.keep (fun i _ => kept i (by omega) (by omega)),
      (read_disjoint _ _ _ _ _ _ (by omega)).trans (read_store _ _ _ _ (x-98).toNat_lt),
      read_store _ _ _ _ (by decide), ?_⟩
    let t := put r 10 (x-98).toNat
    have ready : ByteCaller domain v t pc a := ⟨(frame.put 10 _ (by decide)).keep
      (fun _ _ => rfl) (fun i lo _ => kept i (by omega) (by omega)),
      frame.machine, frame.dest, frame.reader⟩
    refine ⟨t, fuel+3+3, ready, rfl, ?_⟩
    apply next.then_segment leaf.toImage (by decide)
    rw [code.short, frame.sp, show r 10 = rv.signed 8 x.toNat by rfl, (tagCheck x).2 tag,
      show rv.plus (base v) 1583 = base v+1583 from Nat.mod_eq_of_lt (by omega),
      show rv.plus (base v) 1560 = base v+1560 from Nat.mod_eq_of_lt (by omega)]
    exact Link.Reaches.store (show rv.byte (x-98).toNat = (x-98).toNat from Nat.mod_eq_of_lt (x-98).toNat_lt)
      (Link.Reaches.store (show rv.byte 0 = 0 from rfl) (Link.Reaches.tail _ _ _ _))
  | long off tag =>
    rw [if_neg tag] at next
    let a := readRAM v 1560 total (off::rest) m
    obtain ⟨t, held, loaded⟩ := code.offset.run leaf next frame (by decide) above header (fun _ => wire) input
    have after := code.offsetCheck t
    rw [show t 10 = 1 from held.result, if_neg (by decide)] at after
    have startLong := loaded.then_tail leaf.toImage (by decide) after
    have kept : readLE a 1 (base v+1583) = x.toNat :=
      (read_same _ _ (fun i lo hi => readRAM.keep _ (by omega) (by omega))).trans high
    refine ⟨a, fun i _ o c => readRAM.keep i o c, readRAM.tail input (by omega) (by omega),
      kept, readRAM.value, ?_⟩
    let u := put (put t 10 x.toNat) 11 (rv.plus 0 29)
    have ready : ByteCaller domain v u pc a :=
      ⟨(held.put 10 _ (by decide)).put 11 _ (by decide), held.machine, held.dest, held.reader⟩
    have resume : Link.AtPC text domain s (fuel+3+16+1+3)
        (if x ≥ 30 then start+213 else start+390) u a := by
      apply startLong.then_segment leaf.toImage (by decide)
      rw [code.long, held.sp, show rv.plus (base v) 1583 = base v+1583 from Nat.mod_eq_of_lt (by omega)]
      refine Link.Reaches.load (fun i lo hi => mapped i (by omega) (by omega)) kept ?_
      simp only [show (rv.plus 0 29 < x.toNat) = (x ≥ 30) by
        change (29 < x.toNat) = (30 ≤ x.toNat); rfl]
      split <;> exact Link.Reaches.tail _ _ _ _
    by_cases large : x ≥ 30
    · rw [if_pos large] at resume
      simp only [large, true_or, decide_true, ↓reduceIte]
      exact ⟨u, _, ready, rfl, resume⟩
    rw [if_neg large] at resume
    let q := put u 11 off.toNat
    have caller : ByteCaller domain v q pc a :=
      ⟨ready.put 11 _ (by decide), ready.machine, ready.dest, ready.reader⟩
    have tail : Link.AtPC text domain s (fuel+3+16+1+3+2)
        (if off = 0 then start+738 else start+392) q a := by
      apply resume.then_segment leaf.toImage (by decide)
      rw [code.canonical, ready.sp, show rv.plus (base v) 1560 = base v+1560 from Nat.mod_eq_of_lt (by omega)]
      refine Link.Reaches.load (fun i lo hi => mapped i (by omega) (by omega))
        (show readLE a 1 (base v+1560) = off.toNat from readRAM.value) ?_
      simp only [show (off.toNat = 0) = (off = 0) by exact propext (UInt8.toNat_inj (a := off) (b := 0))]
      split <;> exact Link.Reaches.tail _ _ _ _
    by_cases zero : off = 0
    · rw [if_pos zero] at tail
      simp only [large, zero, ne_eq, not_true_eq_false, or_self, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact DigitsCharge.reject byteCode layout leaf.toImage tail caller.toFrame
    rw [if_neg zero] at tail
    simp only [large, ne_eq, zero, not_false_eq_true, or_true, decide_true, ↓reduceIte]
    exact ⟨q, _, caller, rfl, tail.then_tail leaf.toImage (by decide) (code.jump rv q)⟩

end DigitsRead

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.BaseOp

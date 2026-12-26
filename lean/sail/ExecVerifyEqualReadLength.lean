import ExecVerifyEqualReadByte

/-! The signed tag is compared to -1 after saving its low seven
  bits as the length. In the escape case a second read replaces
  the provisional length and the 127-byte minimum is rechecked. -/
namespace RegScript.RV64.SailProof.BaseOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier ReleaseEqualFields

variable {domain : Nat → Prop} {s : Cpu} {v w u : Registers} {m a z : RAM}
  {text : List Nat} {pc start fuel byte take source p len : Nat} {bs xs rest : List UInt8}
  {tag n : UInt8}

namespace EqualRead

def literalTag (n : UInt8) : UInt8 := if n.toNat < 127 then (128+n.toNat).toUInt8 else 255

theorem literalWire (width : xs.length = n.toNat) :
    (Right.literal n xs width).wire ++ rest =
      literalTag n :: (if n.toNat < 127 then xs++rest else n::(xs++rest)) := by
  by_cases short : n.toNat < 127 <;> simp [Right.wire, literalTag, short]

theorem high (n : UInt8) : ¬ (literalTag n).toNat < 128 := by
  unfold literalTag
  split
  · rw [UInt8.toNat_ofNat_of_lt' (by change _ < 256; omega)]
    omega
  decide

private theorem lengthBits (n : UInt8) :
    let val := rv.signed 8 (literalTag n).toNat
    (val ≠ 2^64-1 ↔ n.toNat < 127) ∧
      (n.toNat < 127 → rv.mask val 127 = n.toNat) := by
  unfold literalTag
  split
  · rw [UInt8.toNat_ofNat_of_lt' (by change _ < 256; omega)]
    dsimp only
    rw [show ∀ x, rv.mask x 127 = x%128 from fun x => Nat.and_two_pow_sub_one_eq_mod x 7]
    simp only [rv, sx]
    split <;> omega
  rename_i large
  exact ⟨iff_of_false (by decide) large, fun h => (large h).elim⟩

private theorem extended (code : EqualRead (loadLinked text 0) start byte take source)
    (leaf : Link.Leaf text byte rsByteBytes)
    (hit : Link.AtPC text domain s fuel (start+370) w m)
    (active : EqualActive domain v w pc m) (mapped : Mapped domain 1648 (base v))
    (header : Mapped domain 24 (v 11)) (above : v 2 ≤ v 11) (wire : Mapped domain len p)
    (apart : p+len ≤ base v ∨ v 2 ≤ p)
    (input : OperandReader (v 11) p len m (n::bs)) (large : ¬ n.toNat < 127) :
    let z := readRAM v 1568 len (n::bs) m
    ∃ k t, EqualScratch v z m ∧ OperandReader (v 11) p len z bs ∧ EqualActive domain v t pc z ∧
      t 11 = n.toNat ∧ Link.AtPC text domain s k (start+378) t z := by
  obtain ⟨u, live, _, ok, same, tail, back⟩ :=
    code.length.equal leaf hit active (by decide) header above wire apart input
  have jump := code.long u
  rw [ok, if_neg (by decide)] at jump
  have next := back.then_tail leaf.toImage (by decide) jump
  have := live.stack.top
  have := live.stack.fits 2
  refine ⟨fuel+16+1+3, _, same, tail,
    (live.put 11 n.toNat (by decide)).put 10 (rv.plus 0 126) (by decide), rfl, ?_⟩
  apply next.then_segment leaf.toImage (by decide)
  rw [code.minimum, live.sp,
    show rv.plus (base v) 1568 = base v+1568 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load (fun i lo hi => mapped i (by omega) (by omega)) readRAM.value ?_
  dsimp only
  rw [if_neg (show ¬ put (put u 11 n.toNat) 10 (rv.plus 0 126) 10 ≥ n.toNat from
    show ¬ 126 ≥ n.toNat by omega)]
  exact Link.Reaches.tail _ _ _ _

theorem literalWidth (code : EqualRead (loadLinked text 0) start byte take source)
    (leaf : Link.Leaf text byte rsByteBytes)
    (hit : Link.AtPC text domain s fuel (start+366) w m)
    (active : EqualActive domain v w pc m)
    (tagSlot : readLE m 1 (base v+1583) = (literalTag n).toNat)
    (field : w 10 = rv.signed 8 (literalTag n).toNat)
    (mapped : Mapped domain 1648 (base v))
    (header : Mapped domain 24 (v 11)) (above : v 2 ≤ v 11) (wire : Mapped domain len p)
    (apart : p+len ≤ base v ∨ v 2 ≤ p)
    (input : OperandReader (v 11) p len m (if n.toNat < 127 then bs else n::bs)) :
    ∃ a k t, EqualScratch v a m ∧ OperandReader (v 11) p len a bs ∧ EqualActive domain v t pc a ∧
      readLE a 1 (base v+1583) = (literalTag n).toNat ∧ t 11 = n.toNat ∧
      Link.AtPC text domain s k (start+378) t a := by
  have := active.stack.top
  have := active.stack.fits 2
  let t := counted rv w
  let a := storeLE m 1 (base v+1568) (rv.byte (t 11))
  have same : EqualScratch v a m := fun i _ tmp _ => store_outside _ _ _ _ _ (by omega)
  have live : EqualActive domain v t pc a :=
    ((active.put 11 _ (by decide)).put 12 _ (by decide)).retain (.refl _) above same
  have tag : readLE a 1 (base v+1583) = (literalTag n).toNat :=
    (read_disjoint _ _ _ _ _ _ (by omega)).trans tagSlot
  have tail : OperandReader (v 11) p len a (if n.toNat < 127 then bs else n::bs) :=
    input.keep fun i scope => store_outside _ _ _ _ _ (by omega)
  obtain ⟨short, width⟩ := lengthBits n
  have branch : Link.AtPC text domain s (fuel+4)
      (if n.toNat < 127 then start+378 else start+370) t a := by
    apply hit.then_segment leaf.toImage (by decide)
    rw [code.width, active.sp,
      show rv.plus (base v) 1568 = base v+1568 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.store rfl ?_
    rw [field, show counted rv w 12 = 2^64-1 from rfl]
    simp only [short]
    split <;> exact Link.Reaches.tail _ _ _ _
  by_cases small : n.toNat < 127
  · rw [if_pos small] at branch tail
    have eq : t 11 = rv.mask (w 10) 127 := rfl
    rw [field, width small] at eq
    exact ⟨a, _, t, same, tail, live, tag, eq, branch⟩
  rw [if_neg small] at branch tail
  obtain ⟨_, u, more, rest, held, amount, next⟩ :=
    code.extended leaf branch live mapped header above wire apart tail small
  exact ⟨_, _, u, more.trans same, rest, held,
    (read_same _ _ (fun i lo hi => readRAM.keep i (by omega) (by omega))).trans tag, amount, next⟩

end EqualRead

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.BaseOp

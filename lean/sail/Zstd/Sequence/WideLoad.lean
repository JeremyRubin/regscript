import Zstd.Sequence.WideCode
import Link.Effects

/-! The eight loads address precisely the occupied bytes at the end
    of the input. Before the alignment shift, their packed value is
    the little-endian word in RAM, even at an unaligned address. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

private def loadedWide (op : Alu) (u : Registers) (m : RAM) (base p : Nat) :=
  wideBytes op u base (readLE m 1 p) (readLE m 1 (p+1)) (readLE m 1 (p+2)) (readLE m 1 (p+3))
    (readLE m 1 (p+4)) (readLE m 1 (p+5)) (readLE m 1 (p+6)) (readLE m 1 (p+7))

private theorem wideValue (op : Alu) (u : Registers) (m : RAM) (base p : Nat) :
    widePack op (loadedWide op u m base p) 16 =
      let ab := op.join (op.left (readLE m 1 (p+1)) 8) (readLE m 1 p)
      let cd := op.join (op.left (readLE m 1 (p+2)) 16) (op.left (readLE m 1 (p+3)) 24)
      let ef := op.join (op.left (readLE m 1 (p+4)) 32) (op.left (readLE m 1 (p+5)) 40)
      let efg := op.join ef (op.left (readLE m 1 (p+6)) 48)
      op.join (op.join (op.join ab cd) efg) (op.left (readLE m 1 (p+7)) 56) := by rfl

private theorem shiftByte (m : RAM) (p : Nat) {n : Nat} (bound : n ≤ 56) :
    slli (readLE m 1 p) n = readLE m 1 p <<< n := by
  apply Nat.mod_eq_of_lt
  rw [Nat.shiftLeft_eq]
  have byte : readLE m 1 p < 2^8 := read_fits m 1 p
  have hi := Nat.mul_lt_mul_of_pos_right byte (Nat.two_pow_pos n)
  rw [← Nat.pow_add] at hi
  exact Nat.lt_of_lt_of_le hi (Nat.pow_le_pow_right (by decide) (by omega))

private theorem readMore (m : RAM) (p n : Nat) :
    readLE m (n+2) p = readLE m 1 p ||| (readLE m (n+1) (p+1) <<< 8) := by
  have byte : readLE m 1 p < 2^8 := read_fits m 1 p
  rw [Nat.or_comm,← Nat.shiftLeft_add_eq_or_of_lt byte,Nat.shiftLeft_eq,readLE,
    show readLE m 1 p = (m p).toNat by simp [readLE]]
  omega

private theorem wideWord (u : Registers) (m : RAM) (base p : Nat) :
    widePack rv (loadedWide rv u m base p) 16 = readLE m 8 p := by
  rw [wideValue,readMore m p 6,readMore m (p+1) 5,readMore m (p+2) 4,readMore m (p+3) 3,
    readMore m (p+4) 2,readMore m (p+5) 1,readMore m (p+6) 0]
  simp (disch := decide) only [rv,shiftByte]
  rw [Nat.or_comm (readLE m 1 (p+1) <<< 8)]
  simp only [Nat.shiftLeft_or_distrib,← Nat.shiftLeft_add,Nat.or_assoc]

private theorem wideKept (op : Alu) (u : Registers) (m : RAM) (base p i : Nat)
    (free : i ∉ [5,6,7,16,17,28,29,30]) :
    widePack op (loadedWide op u m base p) i = u i := by
  simp at free
  simp only [widePack,loadedWide,wideBytes,put,free,↓reduceIte]

variable {text : List Nat} {domain : Nat → Prop} {s : Cpu} {u : Registers} {m : RAM}
  {start fuel n base : Nat}

private theorem WideCode.bytes (code : WideCode (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+829) u m)
    (count : u 17 = n) (wide : 8 ≤ n) (fits : base+n < 2^64) (stack : u 2+88 < 2^64)
    (slot : Mapped domain 8 (u 2+88)) (ptr : readLE m 8 (u 2+88) = base)
    (bytes : Mapped domain n base) :
    Link.AtPC text domain s (fuel+10) (start+839) (loadedWide rv u m base (base+n-8)) m := by
  have fetch (i : Nat) (inside : i < 8) :
      Mapped domain 1 (rv.plus (rv.plus base n) (2^64-(8 - i))) ∧
      readLE m 1 (rv.plus (rv.plus base n) (2^64-(8 - i))) = readLE m 1 (base+n-8 + i) := by
    have addr : rv.plus (rv.plus base n) (2^64-(8 - i)) = base+n-8 + i := by
      change add (add base n) _ = _
      unfold add
      omega
    rw [addr]
    exact ⟨fun k lo hi => bytes k (by omega) (by omega),rfl⟩
  apply hit.then_segment image (by decide)
  rw [code.load,show rv.plus (u 2) 88 = u 2+88 from Nat.mod_eq_of_lt stack]
  refine Link.Reaches.load slot ptr ?_
  dsimp only
  rw [count]
  refine Link.Reaches.load (fetch 0 (by decide)).1 (fetch 0 (by decide)).2 ?_
  refine Link.Reaches.load (fetch 1 (by decide)).1 (fetch 1 (by decide)).2 ?_
  refine Link.Reaches.load (fetch 2 (by decide)).1 (fetch 2 (by decide)).2 ?_
  refine Link.Reaches.load (fetch 3 (by decide)).1 (fetch 3 (by decide)).2 ?_
  refine Link.Reaches.load (fetch 4 (by decide)).1 (fetch 4 (by decide)).2 ?_
  refine Link.Reaches.load (fetch 5 (by decide)).1 (fetch 5 (by decide)).2 ?_
  refine Link.Reaches.load (fetch 6 (by decide)).1 (fetch 6 (by decide)).2 ?_
  refine Link.Reaches.load (fetch 7 (by decide)).1 (fetch 7 (by decide)).2 ?_
  exact Link.Reaches.tail _ _ _ _

theorem WideCode.run (code : WideCode (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+829) u m)
    (count : u 17 = n) (wide : 8 ≤ n) (fits : base+n < 2^64) (stack : u 2+88 < 2^64)
    (slot : Mapped domain 8 (u 2+88)) (ptr : readLE m 8 (u 2+88) = base)
    (bytes : Mapped domain n base) :
    ∃ v, v 16 = readLE m 8 (base+n-8) ∧
      (∀ i, i ∉ [5,6,7,16,17,28,29,30] → v i = u i) ∧
      Link.AtPC text domain s (fuel+25) (start+913) v m := by
  have ready := code.bytes image hit count wide fits stack slot ptr bytes
  exact ⟨_,wideWord u m base _,wideKept rv u m base _,
    ready.then_tail image (by decide) (code.pack rv _)⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block

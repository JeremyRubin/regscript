import Zstd.Paged.LiteralRefillCode
import Zstd.Sequence.WideLoad

/-! Eight-byte refills use the same sequence of shifts and unions as
    the sequence reader, with a different register allocation. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged.Literal

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 300000

def RefillKept (u v : Registers) :=
  ∀ i, i ∉ [5,6,7,16,17,28,29,30] → v i = u i

private def loadedRefill (op : Alu) (u : Registers) (m : RAM) (base p : Nat) :=
  refillBytes op u base (readLE m 1 p) (readLE m 1 (p+1)) (readLE m 1 (p+2)) (readLE m 1 (p+3))
    (readLE m 1 (p+4)) (readLE m 1 (p+5)) (readLE m 1 (p+6)) (readLE m 1 (p+7))

private theorem packValue (op : Alu) (u : Registers) (m : RAM) (base p : Nat) :
    refillPack op (loadedRefill op u m base p) 5 =
      Block.widePack op (Block.wideBytes op u base
        (readLE m 1 p) (readLE m 1 (p+1)) (readLE m 1 (p+2)) (readLE m 1 (p+3))
        (readLE m 1 (p+4)) (readLE m 1 (p+5)) (readLE m 1 (p+6)) (readLE m 1 (p+7))) 16 := rfl

private theorem preserved (op : Alu) (u : Registers) (m : RAM) (base p : Nat) :
    RefillKept u (refillPack op (loadedRefill op u m base p)) := by
  intro i free
  simp at free
  simp only [refillPack,loadedRefill,refillBytes,put,free,↓reduceIte]

variable {text : List Nat} {domain : Nat → Prop} {s : Cpu} {u : Registers} {m : RAM}
  {start fuel n base : Nat}

private theorem RefillCode.bytes (code : RefillCode (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+115) u m)
    (count : u 17 = n) (wide : 8 ≤ n) (fits : base+n < 2^64) (stack : u 13+16 < 2^64)
    (slot : Mapped domain 8 (u 13+16)) (ptr : readLE m 8 (u 13+16) = base)
    (bytes : Mapped domain n base) :
    Link.AtPC text domain s (fuel+10) (start+125) (loadedRefill rv u m base (base+n-8)) m := by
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
  rw [code.load,show rv.plus (u 13) 16 = u 13+16 from Nat.mod_eq_of_lt stack]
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

theorem RefillCode.wideRun (code : RefillCode (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+115) u m)
    (count : u 17 = n) (wide : 8 ≤ n) (fits : base+n < 2^64) (stack : u 13+16 < 2^64)
    (slot : Mapped domain 8 (u 13+16)) (ptr : readLE m 8 (u 13+16) = base)
    (bytes : Mapped domain n base) :
    ∃ v, v 5 = readLE m 8 (base+n-8) ∧ RefillKept u v ∧
      Link.AtPC text domain s (fuel+25) (start+150) v m := by
  have ready := code.bytes image hit count wide fits stack slot ptr bytes
  let w := loadedRefill rv u m base (base+n-8)
  refine ⟨refillPack rv w,?_,?_,ready.then_tail image (by decide) (code.pack rv _)⟩
  · exact (packValue rv u m base (base+n-8)).trans (Block.wideWord u m base (base+n-8))
  exact preserved rv u m base (base+n-8)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged.Literal

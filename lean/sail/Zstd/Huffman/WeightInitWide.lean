import Zstd.Huffman.WeightInitCode
import Zstd.Sequence.WideLoad

/-! Eight-byte refills use the same sequence of shifts and unions as
    the initial look, with a different register allocation. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def WeightLookKept (u v : Registers) :=
  ∀ i, i ∉ [5,6,7,11,15,17,28,29] → v i = u i

private def loadedWeight (op : Alu) (u : Registers) (m : RAM) (p : Nat) :=
  weightWide op u (readLE m 1 p) (readLE m 1 (p+1)) (readLE m 1 (p+2)) (readLE m 1 (p+3))
    (readLE m 1 (p+4)) (readLE m 1 (p+5)) (readLE m 1 (p+6)) (readLE m 1 (p+7))

variable {text : List Nat} {domain : Nat → Prop} {s : Cpu} {u : Registers} {m : RAM}
  {start fuel n base : Nat}

private theorem WeightInitCode.bytes (code : WeightInitCode (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+523) u m)
    (data : u 10 = base) (count : u 11 = n) (wide : 8 ≤ n) (fits : base+n < 2^64)
    (bytes : Mapped domain n base) :
    Link.AtPC text domain s (fuel+9) (start+532) (loadedWeight rv u m (base+n-8)) m := by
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
  rw [code.load,data,count]
  dsimp only
  refine Link.Reaches.load (fetch 0 (by decide)).1 (fetch 0 (by decide)).2 ?_
  refine Link.Reaches.load (fetch 1 (by decide)).1 (fetch 1 (by decide)).2 ?_
  refine Link.Reaches.load (fetch 2 (by decide)).1 (fetch 2 (by decide)).2 ?_
  refine Link.Reaches.load (fetch 3 (by decide)).1 (fetch 3 (by decide)).2 ?_
  refine Link.Reaches.load (fetch 4 (by decide)).1 (fetch 4 (by decide)).2 ?_
  refine Link.Reaches.load (fetch 5 (by decide)).1 (fetch 5 (by decide)).2 ?_
  refine Link.Reaches.load (fetch 6 (by decide)).1 (fetch 6 (by decide)).2 ?_
  refine Link.Reaches.load (fetch 7 (by decide)).1 (fetch 7 (by decide)).2 ?_
  exact Link.Reaches.tail _ _ _ _

theorem WeightInitCode.wideRun (code : WeightInitCode (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+523) u m)
    (data : u 10 = base) (count : u 11 = n) (wide : 8 ≤ n) (fits : base+n < 2^64)
    (bytes : Mapped domain n base) :
    ∃ v, v 17 = readLE m 8 (base+n-8) ∧ WeightLookKept u v ∧
      Link.AtPC text domain s (fuel+24) (start+652) v m := by
  have ready := code.bytes image hit data count wide fits bytes
  let w := loadedWeight rv u m (base+n-8)
  refine ⟨weightPack rv w,?_,?_,ready.then_tail image (by decide) (code.pack rv _)⟩
  · exact wideWord u m base (base+n-8)
  intro i free
  simp at free
  simp only [weightPack,w,loadedWeight,weightWide,put,free,↓reduceIte]


end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block

import Zstd.Sequence.RefillCode
import Zstd.Sequence.WideLoad

/-! Eight-byte refills use the same sequence of shifts and unions as
    the initial look, with a different register allocation. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def RefillKept (u v : Registers) :=
  ∀ i, i ∉ [5,6,11,13,14,15,16,17] → v i = u i

private def loadedRefill (op : Alu) (u : Registers) (m : RAM) (base p : Nat) :=
  refillBytes op u base (readLE m 1 p) (readLE m 1 (p+1)) (readLE m 1 (p+2)) (readLE m 1 (p+3))
    (readLE m 1 (p+4)) (readLE m 1 (p+5)) (readLE m 1 (p+6)) (readLE m 1 (p+7))

variable {text : List Nat} {domain : Nat → Prop} {s : Cpu} {u : Registers} {m : RAM}
  {start fuel n base : Nat}

private theorem RefillCode.bytes (code : RefillCode (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+970) u m)
    (count : u 13 = n) (wide : 8 ≤ n) (fits : base+n < 2^64) (stack : u 2+88 < 2^64)
    (slot : Mapped domain 8 (u 2+88)) (ptr : readLE m 8 (u 2+88) = base)
    (bytes : Mapped domain n base) :
    Link.AtPC text domain s (fuel+10) (start+980) (loadedRefill rv u m base (base+n-8)) m := by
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

theorem RefillCode.wideRun (code : RefillCode (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+970) u m)
    (count : u 13 = n) (wide : 8 ≤ n) (fits : base+n < 2^64) (stack : u 2+88 < 2^64)
    (slot : Mapped domain 8 (u 2+88)) (ptr : readLE m 8 (u 2+88) = base)
    (bytes : Mapped domain n base) (ml : Mapped domain 8 (u 2+48)) :
    ∃ v, v 11 = readLE m 8 (base+n-8) ∧ v 16 = readLE m 8 (u 2+48) ∧
      RefillKept u v ∧ Link.AtPC text domain s (fuel+26) (start+1011) v m := by
  have ready := code.bytes image hit count wide fits stack slot ptr bytes
  let w := loadedRefill rv u m base (base+n-8)
  refine ⟨put (refillPack rv w) 16 (readLE m 8 (u 2+48)),?_,rfl,?_,?_⟩
  · exact wideWord u m base (base+n-8)
  · intro i free
    simp at free
    simp only [refillPack,w,loadedRefill,refillBytes,put,free,↓reduceIte]
  have addr : rv.plus (w 2) 48 = u 2+48 := Nat.mod_eq_of_lt (by omega : u 2+48 < 2^64)
  change Link.AtPC _ _ _ (fuel+10+16) _ _ _
  apply ready.then_segment image (by decide)
  rw [code.pack,addr]
  exact Link.Reaches.load ml rfl (Link.Reaches.tail _ _ _ _)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block

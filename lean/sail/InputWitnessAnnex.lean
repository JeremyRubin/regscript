import InputWitnessSpans
import InputControl

/-! When there is a fourth item the verifier requires a nonempty span
  starting with 0x50. It skips both reads of the payload on the empty path. -/
namespace RegScript.RV64.SailProof.Input

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {text : List Nat} {domain : Nat → Prop} {s : Cpu} {m a : RAM}
  {w t caller : Registers} {base start pc fuel wire bytes len ptr n : Nat}

theorem SelectCode.checkLength (code : SelectCode (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+101) w m)
    (item : WitnessItem domain m (w 12+48) ptr len) :
    Link.AtPC text domain s (fuel+2) (if len = 0 then start+261 else start+103) (put w 5 len) m := by
  have := item.room
  apply hit.then_segment image (k := 2) (by decide)
  rw [code.length, show rv.plus (w 12) 56 = w 12+56 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load (fun k lo hi => item.mapped k (by omega) hi) item.length ?_
  dsimp only
  split <;> exact Link.Reaches.tail _ _ _ _

def tagged (w : Registers) (ptr b : Nat) :=
  put (put (put w 7 ptr) 13 b) 17 80

theorem Fixed.tagged (fixed : Fixed base caller w) (ptr b : Nat) :
    Fixed base caller (tagged w ptr b) := by
  unfold Input.tagged
  iterate 3 refine Fixed.write ?_ _ _ (by decide)
  exact fixed

theorem SelectCode.readTag (code : SelectCode (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+103) w m)
    (item : WitnessItem domain m (w 12+48) ptr len)
    (access : Mapped domain 1 ptr) {b : Nat} (byte : readLE m 1 ptr = b) :
    Link.AtPC text domain s (fuel+4) (if b = 0x50 then start+110 else start+107)
      (tagged w ptr b) m := by
  have := item.room
  have addr : ptr < 2^64 := item.data ▸ read_fits m 8 _
  apply hit.then_segment image (k := 4) (by decide)
  rw [code.tag, show rv.plus (w 12) 48 = w 12+48 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load (fun k lo hi => item.mapped k lo (by omega)) item.data ?_
  rw [show rv.plus ptr 0 = ptr from Nat.mod_eq_of_lt addr]
  refine Link.Reaches.load access byte ?_
  dsimp only
  change Link.Reaches domain
    (if b = 0x50 then .tail (address (start+110)) (tagged w ptr b)
      else .tail (address (start+107)) (tagged w ptr b)) _ _
  split <;> exact Link.Reaches.tail _ _ _ _

theorem SelectCode.annex (code : SelectCode (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+101) w m)
    (fixed : Fixed base caller w) {data : List UInt8}
    (item : WitnessItem domain m (w 12+48) ptr data.length)
    (span : AuthSpan domain base ptr data.length data m) :
    if data.head? = some 0x50 then
      Link.AtPC text domain s (fuel+6) (start+110) (tagged (put w 5 data.length) ptr 0x50) m
    else ∃ k t, Link.AtPC text domain s k (start+261) t m ∧ Fixed base caller t := by
  have size := code.checkLength image hit item
  have held := fixed.write 5 data.length (by decide)
  cases data with
  | nil =>
    simp only [List.length_nil, ↓reduceIte] at size
    simp only [List.head?_nil, reduceCtorEq, ↓reduceIte]
    exact ⟨_, _, size, held⟩
  | cons b bs =>
    rw [if_neg (by simp)] at size
    have mapped : Mapped domain 1 ptr := fun k lo hi => span.mapped k lo (by simp; omega)
    have tag := code.readTag image size (ptr := ptr) (len := (b::bs).length)
      item mapped (b := b.toNat) (span.bytes 0 b rfl)
    by_cases good : b = 0x50
    · subst b
      rw [if_pos (by decide : (0x50 : UInt8).toNat = 0x50)] at tag
      simp only [List.head?_cons, ↓reduceIte]
      exact tag
    rw [if_neg (show b.toNat ≠ 0x50 from fun eq => good (UInt8.toNat_inj.mp eq))] at tag
    simp only [List.head?_cons, Option.some.injEq, good, ↓reduceIte]
    exact ⟨_, _, tag.then_tail image (by decide) (code.reject rv _), held.tagged _ _⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Input

import Zstd.Sequence.ExtraRegs
import Link.Effects

/-! The two length checks occur on opposite sides of an instruction
    that clears a1, so their failure branches have different targets. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {domain : Nat → Prop} {s : Cpu} {text : List Nat} {w : Registers} {a : RAM}
  {start fuel base n : Nat}

private theorem scaleSymbol {p i : Nat} (ptr : p ≤ 0x1c65c) (sym : i < 53) :
    rv.plus (rv.plus p (rv.left i 2)) 0 = p+4 * i := by
  change (((p + slli i 2) % 2^64) + 0) % 2^64 = _
  rw [slli,Nat.shiftLeft_eq]
  omega

private theorem literalTest (code : ExtraCode (loadLinked text 0) start)
    (op : Alu) (w : Registers) (n base : Nat) :
    let t := literalRegs op w n base
    runSegment (loadLinked text 0) op 7 (start+1041) (extraAlign op w n base) =
      if t 24 < t 22 then .tail (address (start+502)) t else .tail (address (start+1048)) t :=
  code.literal op (extraAlign op w n base)

private theorem matchTest (code : ExtraCode (loadLinked text 0) start)
    (op : Alu) (w : Registers) (base : Nat) :
    let t := matchRegs op w base
    runSegment (loadLinked text 0) op 6 (start+1053) (extraLoadML op w base) =
      if t 27 < t 21 then .tail (address (start+503)) t else .tail (address (start+1059)) t :=
  code.matchLength op (extraLoadML op w base)

theorem ExtraCode.length (code : ExtraCode (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+1032) w a)
    (stack : w 2+108 < 2^64) (slot : Mapped domain 4 (w 2+108))
    (count : readLE a 4 (w 2+108) = n) (lit : w 13 < 36)
    (mapped : Mapped domain 4 (0x1c65c+4*w 13))
    (entry : readLE a 4 (0x1c65c+4*w 13) = base) :
    let t := literalRegs rv w n base
    Link.AtPC text domain s (fuel+16) (if t 24 < t 22 then start+502 else start+1048) t a := by
  have load : Link.AtPC text domain s (fuel+9) (start+1041) (extraAlign rv w n base) a := by
    have addr : rv.plus (extraLLAddress rv w) 0 = 0x1c65c + 4*w 13 :=
      scaleSymbol (p := 0x1c65c) (i := w 13) (by decide) (by omega)
    apply hit.then_segment image (by decide)
    rw [code.align,show rv.plus (w 2) 108 = w 2+108 from Nat.mod_eq_of_lt stack]
    refine Link.Reaches.load slot count ?_
    rw [addr]
    exact Link.Reaches.load mapped entry (Link.Reaches.tail _ _ _ _)
  intro t
  have test := literalTest code rv w n base
  change runSegment _ _ _ _ _ = if t 24 < t 22 then .tail (address (start+502)) t
    else .tail (address (start+1048)) t at test
  split <;> split at test <;> first | contradiction | exact load.then_tail image (by decide) test

theorem ExtraCode.matchSize (code : ExtraCode (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+1048) w a) (mat : w 16 < 53)
    (mapped : Mapped domain 4 (0x1c550+4*w 16))
    (entry : readLE a 4 (0x1c550+4*w 16) = base) :
    let t := matchRegs rv w base
    Link.AtPC text domain s (fuel+11) (if t 27 < t 21 then start+503 else start+1059) t a := by
  have load : Link.AtPC text domain s (fuel+5) (start+1053) (extraLoadML rv w base) a := by
    have addr : rv.plus (extraMLAddress rv w) 0 = 0x1c550 + 4*w 16 :=
      scaleSymbol (p := 0x1c550) (by decide) mat
    apply hit.then_segment image (by decide)
    rw [code.loadML,addr]
    exact Link.Reaches.load mapped entry (Link.Reaches.tail _ _ _ _)
  intro t
  have test := matchTest code rv w base
  change runSegment _ _ _ _ _ = if t 27 < t 21 then .tail (address (start+503)) t
    else .tail (address (start+1059)) t at test
  split <;> split at test <;> first | contradiction | exact load.then_tail image (by decide) test

private theorem decrementWord {k : Nat} (count : 0 < k) (fits : k < 2^31) :
    rv.addWord k (2^64-1) = k-1 := by
  have rem : (k+(2^64-1)) % 2^32 = k-1 := by omega
  simp only [rv,addw,rem]
  rw [sx,if_pos (by omega)]

theorem ExtraCode.next (code : ExtraCode (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+1059) w a)
    (count : 0 < w 26) (fits : w 26 < 2^31) (left : w 31 < 2^31) (used : w 7 ≤ w 31) :
    let t := extraUpdate rv w
    t 26 = w 26-1 ∧ t 31 = w 31-w 7 ∧
      Link.AtPC text domain s (fuel+3) (if w 26 = 1 then start+1144 else start+1062) t a := by
  intro t
  obtain ⟨num,bits,_⟩ := extraUpdate.values rv w
  have less := num.trans (decrementWord count fits)
  have remain : t 31 = w 31-w 7 := by
    rw [show t 31 = subw (w 31) (w 7) from bits,subw,sx]
    split <;> omega
  have test := code.update rv w
  dsimp only at test
  rw [less] at test
  refine ⟨less,remain,?_⟩
  split
  · rw [if_pos (by omega)] at test
    exact hit.then_tail image (by decide) test
  rw [if_neg (by omega)] at test
  exact hit.then_tail image (by decide) test

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block

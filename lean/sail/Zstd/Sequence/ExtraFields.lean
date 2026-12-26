import Zstd.Sequence.ExtraBits
import Zstd.Sequence.ExtraRegs

/-! The literal and match fields begin after the offset field and
    have separate guards. The word after both shifts is retained
    for a possible state transition. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {q : SequenceStart} {w : Registers} {n a b c base : Nat}

def literalSize (q : SequenceStart) (a b c base : Nat) :=
  base + Zstd.bitRead q.input (q.left-(a+b+c)) c

def matchSize (q : SequenceStart) (a b base : Nat) :=
  base + Zstd.bitRead q.input (q.left-(a+b)) b

theorem literalRegs.fields (aligned : extraStart rv w = window q.input q.left 0)
    (off : w 10 = a) (ml : w 17 = b) (ll : w 6 = c)
    (small : c ≤ 16) (maxWidth : a+b+c ≤ 49) (enough : a+b+c ≤ q.left)
    (low : base < 2^17) (fits : n < 2^31) :
    let t := literalRegs rv w n base
    t 13 = window q.input q.left 0 ∧ t 11 = window q.input q.left a ∧
      t 28 = window q.input q.left (a+b) ∧ t 24 = n ∧ t 22 = literalSize q a b c base := by
  obtain ⟨start,afterOff,afterMl,count,length,_⟩ := literalRegs.values rv w n base
  have shift : rv.left (extraStart rv w) (w 10 % 64) = window q.input q.left a := by
    rw [aligned,off,window.advance q.input q.left 0 (by omega),Nat.zero_add]
  have again : rv.left (window q.input q.left a) (w 17 % 64) = window q.input q.left (a+b) := by
    rw [ml,window.advance q.input q.left a (by omega)]
  rw [shift,again] at afterMl
  rw [shift,again,ll] at length
  exact ⟨start.trans aligned,afterOff.trans shift,afterMl,count.trans (signedSmall fits),
    length.trans (window.extra q.input low (by omega) (by omega) enough)⟩

theorem matchRegs.fields (word : w 11 = window q.input q.left a) (ml : w 17 = b)
    (small : b ≤ 16) (maxWidth : a+b ≤ 49) (enough : a+b ≤ q.left) (low : base < 2^17) :
    let t := matchRegs rv w base
    t 21 = matchSize q a b base ∧ t 11 = 0 := by
  obtain ⟨length,zero,_⟩ := matchRegs.values rv w base
  rw [word,ml] at length
  exact ⟨length.trans (window.extra q.input low (by omega) (by omega) enough),zero⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block

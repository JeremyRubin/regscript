import VerifierFetch
import Zstd.Huffman.NibblesInit
import Zstd.Huffman.NibblesLoop
import Zstd.Huffman.NibblesVerifier

/-! Linked direct Huffman weights. Insufficient pair bytes reject
    before any stores. The success path consumes exactly the pairs
    selected by the header and writes one weight per symbol. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block

open Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 500000

namespace Nibbles

variable {text : List Nat} {domain : Nat → Prop} {s : Cpu} {t : Registers} {m : RAM}
  {start fuel header : Nat}

def Result (text : List Nat) (domain : Nat → Prop) (s : Cpu) (fuel start : Nat)
    (t : Registers) (m : RAM) (header : Nat) : Prop :=
  let n := header-127
  if t 23 < (n+1)/2 then
    ∃ r, r 11 = header ∧ r 12 = n+1 ∧ r 21 = (n+1)/2 ∧
      (∀ j, j ∉ [11,12,21] → r j = t j) ∧ Link.AtPC text domain s (fuel+4) (start+502) r m
  else
    ∃ r, State t r n n ∧ r 5 = (n-1)%2 ∧ r 17 = weight m (t 22) (n-1) ∧
      Link.AtPC text domain s (fuel+10+steps n) (start+303) r (unpack t m n)

theorem Code.run (code : Code (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+281) t m)
    (signed : t 21 = rv.signed 8 header) (high : 128 ≤ header) (small : header < 256)
    (layout : Layout domain t (header-127)) :
    Result text domain s fuel start t m header := by
  obtain ⟨head,val,bytes,keep⟩ := measured signed high small
  have check := code.check rv t
  dsimp only at check
  rw [bytes] at check
  unfold Result
  dsimp only
  split
  · next short =>
    rw [if_pos short] at check
    exact ⟨_,head,val.trans (by omega),bytes,keep,hit.then_tail image (by decide) check⟩
  next enough =>
    rw [if_neg enough] at check
    have ready := (hit.then_tail image (by decide) check).then_tail image (by decide)
      (code.setup rv _)
    have fixed := initial signed high small layout.top
    obtain ⟨r,state,odd,last,done⟩ := code.loop image ready layout fixed
      (by omega) (by omega : header-127-1 < header-127) (by omega)
    rw [show header-127-1+1 = header-127 by omega] at state done
    rw [if_pos rfl] at done
    exact ⟨r,state,odd,last,done⟩

end Nibbles

theorem zstdNibbles {domain : Nat → Prop} {s : Cpu} {t : Registers} {m : RAM}
    {fuel header : Nat} (hit : Link.AtPC text domain s fuel (ZstdPC.block+281) t m)
    (signed : t 21 = rv.signed 8 header) (high : 128 ≤ header) (small : header < 256)
    (layout : Nibbles.Layout domain t (header-127)) :
    Nibbles.Result text domain s fuel ZstdPC.block t m header :=
  zstd_huffman_nibbles.run verifier_image hit signed high small layout

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block

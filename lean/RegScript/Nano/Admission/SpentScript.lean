import RegScript.Nano.Transaction.Select
import RegScript.Nano.Presented.Header

namespace RegScript.NanoBase.TransactionFields
open CandidateProbe

/-- Link a witness authenticator's spent-script inputs to the actual
selected transaction input. The output is the raw script wire region
read by both the uncompressed and 4HALF commitment checks. -/
def spent (s : PresentedFrame.Shape) : Layout (8*s.candidate.script) (PresentedFrame.size s) :=
  (((Product.left (CandidateHeader.size s.candidate) (PresentedFrame.rows s*8)).inside
    (CandidateHeader.src s.candidate)).inside (CandidateFrame.src s.candidate)).inside (CandidatePorts.scriptRegion s.candidate)

private def sourceBit (s : Shape) (i : Fin s.inputs.length) (length : Nat) (fits : width s (.spentScript i)=length)
    (q : Fin (8*length)) : Source (total s*8) :=
  .pin (pin s (.spentScript i) ⟨q.val/8,by rw [fits]; have := q.isLt; omega⟩ ⟨q.val%8,Nat.mod_lt _ (by decide)⟩)

def copySpent (s : Shape) (raw : Layout (total s*8) n) (dst : Layout (8*length) n) (i : Fin s.inputs.length) : Body n :=
  if eq : width s (.spentScript i)=length then raw.load dst (sourceBit s i length eq) (List.finRange _) else .reject

def loadSpent (s : Shape) (raw : Layout (total s*8) n) (dst : Layout (8*length) n) :=
  withInput s raw (copySpent s raw dst)

def scriptBits (xs : List UInt8) (n : Nat) : Frame (8*n) := fun q =>
  (xs[q.val/8]?.getD 0).toBitVec.getLsbD (q.val%8)

/-- On success only the spent-script region changes. The caller can
initialize that region arbitrarily; the script bytes come from tx. -/
theorem loadSpent_eq (tx : Host.Tx) (idx : UInt32) (raw : Layout (total (shape tx)*8) n)
    (dst : Layout (8*length) n) (f : Frame n) (actual : raw.get f=encode tx idx)
    (sep : ∀ j, dst.localPin (raw.pin j)=none) :
    run (loadSpent (shape tx) raw dst) f = do
      let input ← tx.inputs[idx.toNat]?
      guard (input.spent.script.length=length)
      return dst.put f (scriptBits input.spent.script length) := by
  rw [loadSpent,withInput_eq _ _ _ _ _ actual]
  by_cases yes : idx.toNat<(shape tx).inputs.length
  · let i : Fin (shape tx).inputs.length := ⟨idx.toNat,yes⟩
    have fit : idx.toNat<tx.inputs.length := by simpa [shape] using yes
    rw [dif_pos yes,List.getElem?_eq_getElem fit]
    let selected := tx.inputs[idx.toNat]
    have field : data tx idx (.spentScript i)=selected.spent.script := rfl
    have size : width (shape tx) (.spentScript i)=selected.spent.script.length :=
      (field_width tx idx _).symm.trans (congrArg List.length field)
    change run (copySpent _ raw dst i) f = (guard (selected.spent.script.length=length) : Option Unit).bind _
    by_cases good : selected.spent.script.length=length
    · rw [copySpent,dif_pos (size.trans good),Layout.load_all _ _ sep]
      simp only [good,guard,if_true]
      apply congrArg some
      apply congrArg (dst.put f)
      funext q
      have at_ : q.val/8<width (shape tx) (.spentScript i) := by rw [size,good]; have := q.isLt; omega
      have read := pin_eq tx idx (.spentScript i) ⟨q.val/8,at_⟩ ⟨q.val%8,Nat.mod_lt _ (by decide)⟩
      change raw.get f (pin _ _ _ _)=_
      rw [actual,read]
      have bound : q.val/8<selected.spent.script.length := size ▸ at_
      change selected.spent.script[q.val/8].toBitVec.getLsbD (q.val%8) =
        (selected.spent.script[q.val/8]?.getD 0).toBitVec.getLsbD (q.val%8)
      rw [List.getElem?_eq_getElem bound]; rfl
    · have wrong : width (shape tx) (.spentScript i)≠length := fun e => good (size.symm.trans e)
      simp [copySpent,wrong,guard,good,failure,run]
  · have past : tx.inputs.length≤idx.toNat := by simp [shape] at yes; omega
    rw [dif_neg yes,List.getElem?_eq_none past]; rfl

end RegScript.NanoBase.TransactionFields

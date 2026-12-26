import SourceSelect

/-! Classify all 256 source selectors. The linked signed-byte
  comparison admits only 0x40 through 0x7f to the bank lookup. -/
namespace RegScript.RV64.SailProof.SourceOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {domain : Nat → Prop} {v w t u : Registers} {s : Cpu} {m a : RAM}
  {text bytes : List Nat} {pc source fuel addr p len pool : Nat}
  {sel : UInt8} {bs : List UInt8}
variable {dest : Nat}

def block (sel : UInt8) : Nat :=
  if sel.toNat < 15 then 3
  else if 16 ≤ sel.toNat ∧ sel.toNat < 32 then 25
  else if 32 ≤ sel.toNat ∧ sel.toNat < 48 then 36
  else if sel.toNat = 48 then 66
  else if 64 ≤ sel.toNat ∧ sel.toNat < 128 then 79 else 158

private theorem mask (sel : UInt8) :
    rv.mask sel.toNat 240 = 32 ↔ 32 ≤ sel.toNat ∧ sel.toNat < 48 :=
  (show ∀ i : Fin 256, rv.mask i.val 240 = 32 ↔ 32 ≤ i.val ∧ i.val < 48
    by decide +kernel) sel.toFin

private theorem signed (sel : UInt8) :
    rv.signedKey (srai (rv.left sel.toNat 56) 56) < rv.signedKey 64 ↔
      ¬ (64 ≤ sel.toNat ∧ sel.toNat < 128) :=
  (show ∀ i : Fin 256, rv.signedKey (srai (rv.left i.val 56) 56) < rv.signedKey 64 ↔
    ¬ (64 ≤ i.val ∧ i.val < 128) by decide +kernel) sel.toFin

theorem Code.select (code : Code (loadLinked text 0) source) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel source v m) (abi : Args v pc sel) :
    Selected text domain s v m sel (source+block sel) := by
  have first := code.first image hit abi
  unfold block
  by_cases reg : sel.toNat < 15
  · simpa [firstBlock, reg] using first
  by_cases small : 16 ≤ sel.toNat ∧ sel.toNat < 32
  · rw [if_neg reg, if_pos small]
    rwa [firstBlock, if_neg reg, if_pos small] at first
  rw [if_neg reg, if_neg small]
  rw [firstBlock, if_neg reg, if_neg small] at first
  obtain ⟨_, w, f, entry⟩ := first
  let t := put (put w 12 (rv.mask (w 11) 240)) 14 (rv.plus 0 32)
  have held : Fields v t sel := (f.put12 _).put14 _
  have check := code.zeros rv w
  dsimp only at check
  have isZero : t 12 = t 14 ↔ 32 ≤ sel.toNat ∧ sel.toNat < 48 := by
    change rv.mask (w 11) 240 = 32 ↔ _
    rw [f.selector, mask]
  split
  · rename_i zeros
    rw [if_neg (fun ne => ne (isZero.mpr zeros))] at check
    exact ⟨_, _, held, entry.then_tail image (by decide) check⟩
  rename_i nonzero
  rw [if_pos (mt isZero.mp nonzero)] at check
  have next := entry.then_tail image (by decide) check
  have ord := code.ordinal t
  rw [held.selector] at ord
  split
  · rename_i active
    rw [if_neg (fun ne => ne active)] at ord
    exact ⟨_, _, held.put12 48, next.then_tail image (by decide) ord⟩
  rename_i other
  rw [if_pos other] at ord
  have bank := next.then_tail image (by decide) ord
  let r := put t 12 48
  have dest : Fields v (signedRegs rv r) sel :=
    (((held.put12 48).put12 _).put12 _).put14 _
  have test := code.bank rv r
  dsimp only at test
  have outside : rv.signedKey (signedRegs rv r 12) < rv.signedKey (signedRegs rv r 14) ↔
      ¬ (64 ≤ sel.toNat ∧ sel.toNat < 128) := by
    change rv.signedKey (srai (rv.left (r 11) 56) 56) < rv.signedKey 64 ↔ _
    rw [show r 11 = sel.toNat from held.selector, signed]
  split
  · rename_i inside
    rw [if_neg (fun less => outside.mp less inside)] at test
    exact ⟨_, _, dest, bank.then_tail image (by decide) test⟩
  rename_i invalid
  rw [if_pos (outside.mpr invalid)] at test
  exact ⟨_, _, dest, bank.then_tail image (by decide) test⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.SourceOp

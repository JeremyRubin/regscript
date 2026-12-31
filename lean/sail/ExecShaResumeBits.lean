import ExecShaResumePadding

/-! The length stores are split into two four-byte groups. The low byte comes from the bit count, the others from the original byte count. -/
namespace RegScript.RV64.SailProof.ExtensionOp.Sha.Resume

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1700000

open Extensions.StreamingSha

variable {domain : Nat → Prop} {text : List Nat} {v w t u : Registers}
  {m a z : RAM} {s : Cpu} {start update fuel sp ctx pc p i : Nat}
  {st : Extensions.StreamingSha.State} {saved xs ys : Bytes} {parts : List Bytes}
  {finish framed : Bool}
  {base : RAM} {n table ret : Nat}
  {out : Option Bytes}

def bits (n : Nat) := (Host.le 8 (8*n)).reverse

theorem bits.size (n : Nat) : (bits n).length = 8 := by simp [bits,Host.le]

theorem suffix (n : Nat) : pad n ++ bits n = Sha256Frame.suffix n := rfl

def bitRAM (m : RAM) (sp n : Nat) :=
  let a := storeLE m 1 (sp+180) ((n >>> 21)%256)
  let a := storeLE a 1 (sp+181) ((n >>> 13)%256)
  let a := storeLE a 1 (sp+182) ((n >>> 5)%256)
  let a := storeLE a 1 (sp+183) ((8*n)%256)
  let a := storeLE a 1 (sp+176) ((n >>> 53)%256)
  let a := storeLE a 1 (sp+177) ((n >>> 45)%256)
  let a := storeLE a 1 (sp+178) ((n >>> 37)%256)
  storeLE a 1 (sp+179) ((n >>> 29)%256)

theorem bitRAM.keep (free : i < sp+176 ∨ sp+184 ≤ i) : bitRAM m sp n i = m i := by
  unfold bitRAM
  iterate 8 rw [store_outside _ _ _ _ _ (by omega)]

theorem bitRAM.read (inside : i < 8) :
    readLE (bitRAM m sp n) 1 (sp+176 + i) = ((8*n) >>> (8*(7 - i)))%256 := by
  have cases : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals
    unfold bitRAM
    repeat rw [Verifier.read_disjoint _ _ _ _ _ _ (by omega)]
    rw [read_store _ _ _ _ (Nat.mod_lt _ (by decide : 0 < 256))]
    simp only [Nat.shiftRight_eq_div_pow]
    omega

theorem bitRAM.source (stack : Stack domain v pc sp) :
    SourceOp.Borrow domain (bitRAM m sp n) (sp+176) (bits n) := by
  have := stack.top
  have := stack.fits
  have := bits.size n
  refine ⟨by omega,fun j lo hi => stack.here j (by omega) (by omega),?_⟩
  intro i x found
  have inside := (List.getElem?_eq_some_iff.mp found).choose
  rw [bits.size] at inside
  rw [bits,Host.le,List.getElem?_reverse (by simpa using inside),
    List.length_map,List.length_range,List.getElem?_map,List.getElem?_eq_getElem
      (by rw [List.length_range]; omega),List.getElem_range] at found
  cases found
  exact bitRAM.read inside

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ExtensionOp.Sha.Resume

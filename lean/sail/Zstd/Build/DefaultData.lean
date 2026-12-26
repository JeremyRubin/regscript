import Zstd.Build.State
import RegScript.Zstd.Sequence.Codes
import ZstdTableConstants

/-! The three predefined distributions. Check the normalizations and
    all signed halfwords against the linked little-endian bytes. The
    offset table uses 29 counts even though its alphabet has 32 symbols. -/
namespace RegScript.RV64.SailProof.ZstdOp.Table

open Verifier Zstd.BuildFse

noncomputable section

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

def defaultFreq (i : Nat) : List Int :=
  if i = 0 then Zstd.Wire.llDefault
  else if i = 1 then Zstd.Wire.ofDefault
  else Zstd.Wire.mlDefault

theorem defaultValid {i : Nat} (idx : i < 3) :
    Valid (defaultLog i) (defaultFreq i) := by
  have cases : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  constructor
  all_goals try unfold Fits
  all_goals rcases cases with rfl | rfl | rfl <;> decide +kernel

theorem defaultLength {i : Nat} (idx : i < 3) :
    (defaultFreq i).length = defaultSize i :=
  (show ∀ j : Fin 3, (defaultFreq j.val).length = defaultSize j.val by decide +kernel) ⟨i,idx⟩

theorem defaultRange {i : Nat} (idx : i < 3) :
    dataAddress ≤ defaultData i ∧
      defaultData i + 2 * defaultSize i ≤ dataAddress + rodata.length ∧
      dataAddress + rodata.length < 2^64 :=
  (show ∀ j : Fin 3, dataAddress ≤ defaultData j.val ∧
      defaultData j.val + 2 * defaultSize j.val ≤ dataAddress + rodata.length ∧
      dataAddress + rodata.length < 2^64 by decide +kernel) ⟨i,idx⟩

private def checkWords : List Int → List Nat → Bool
  | [], _ => true
  | f :: fs, lo :: hi :: rest =>
    (lo.toUInt8.toNat + 256 * hi.toUInt8.toNat == Build.encoded f) && checkWords fs rest
  | _, _ => false

private theorem defaultWords : ∀ i : Fin 3,
    checkWords (defaultFreq i.val) (rodata.drop (defaultData i.val - dataAddress)) = true := by
  decide +kernel

private theorem checked {fs : List Int} {bytes : List Nat} {j : Nat} {f : Int}
    (check : checkWords fs bytes = true) (read : fs[j]? = some f) :
    readLE (Link.dataBytes bytes) 2 (2 * j) = Build.encoded f := by
  induction fs generalizing bytes j with
  | nil => simp at read
  | cons head fs ih =>
    match bytes with
    | [] | [_] => simp [checkWords] at check
    | lo :: hi :: tail =>
      rw [checkWords, Bool.and_eq_true, Nat.beq_eq_true_eq] at check
      cases j with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at read
        subst f
        simpa [readLE, Link.dataBytes] using check.1
      | succ j =>
        rw [List.getElem?_cons_succ] at read
        have prev := ih check.2 read
        rw [show 2 * (j+1) = 2 * j + 1 + 1 by omega]
        simpa [readLE, Link.dataBytes] using prev

private theorem checkedAt {fs : List Int} {bytes : List Nat} {off j : Nat} {f : Int}
    (check : checkWords fs (bytes.drop off) = true) (read : fs[j]? = some f) :
    readLE (Link.dataBytes bytes) 2 (off + 2 * j) = Build.encoded f := by
  simpa only [readLE, Link.dataBytes, List.getElem?_drop, Nat.add_assoc] using checked check read

theorem defaultMapped {domain : Nat → Prop} {m : RAM} {i : Nat}
    (rom : Link.Rodata domain dataAddress rodata m) (idx : i < 3) :
    Mapped domain (2 * (defaultFreq i).length) (defaultData i) := by
  obtain ⟨base,limit,_⟩ := defaultRange idx
  rw [defaultLength idx]
  exact fun j lo hi => rom.mapped j (by omega) (by omega)

theorem defaultFrequencies {domain : Nat → Prop} {m : RAM} {i : Nat} {u : Registers}
    (rom : Link.Rodata domain dataAddress rodata m) (idx : i < 3) (ptr : u 12 = defaultData i) :
    Build.Frequencies u m (defaultFreq i) := by
  intro j f read
  have lt := (List.getElem?_eq_some_iff.mp read).choose
  rw [defaultLength idx] at lt
  have words := checkedAt (defaultWords ⟨i,idx⟩) read
  obtain ⟨base,limit,_⟩ := defaultRange idx
  have value := (rom.load (offset := defaultData i - dataAddress + 2 * j) (n := 2) (by omega)).2
  rw [ptr, ← show dataAddress + (defaultData i - dataAddress + 2 * j) =
    defaultData i + 2 * j by omega]
  exact value.trans words

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Table

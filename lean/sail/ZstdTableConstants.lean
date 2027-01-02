import Verifier
import ZstdTableCode

/-! sequence_table addresses three arrays of log and alphabet bounds,
  the default table lengths and the pointers to their distributions.
  Derive each runtime value from the release read-only bytes. -/
namespace RegScript.RV64.SailProof.ZstdOp.Table

open Verifier

noncomputable section

def alphabet (i : Nat) := if i = 0 then 36 else if i = 1 then 32 else 53
def maxLog (i : Nat) := if i = 1 then 8 else 9
def defaultLog (i : Nat) := if i = 1 then 5 else 6
def defaultSize (i : Nat) := if i = 1 then 29 else alphabet i
def defaultData (i : Nat) := if i = 0 then 0x1cdb8 else if i = 1 then 0x1ce00 else 0x1ce3a

def WordAt (domain : Nat → Prop) (m : RAM) (n p v : Nat) :=
  Mapped domain n p ∧ readLE m n p = v

structure Constants (domain : Nat → Prop) (m : RAM) (i : Nat) : Prop where
  symbols : WordAt domain m 4 (0x1cd70 + i*4) (alphabet i)
  max : WordAt domain m 4 (0x1cd7c + i*4) (maxLog i)
  log : WordAt domain m 4 (0x1cd88 + i*4) (defaultLog i)
  size : WordAt domain m 4 (0x1cd94 + i*4) (defaultSize i)
  ptr : WordAt domain m 8 (0x1cda0 + i*8) (defaultData i)

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

private theorem within : 0x1118 ≤ rodata.length := by decide +kernel

private theorem words : ∀ i : Fin 3,
    readLE (Link.dataBytes rodata) 4 (0x10d0 + i.val*4) = alphabet i.val ∧
    readLE (Link.dataBytes rodata) 4 (0x10dc + i.val*4) = maxLog i.val ∧
    readLE (Link.dataBytes rodata) 4 (0x10e8 + i.val*4) = defaultLog i.val ∧
    readLE (Link.dataBytes rodata) 4 (0x10f4 + i.val*4) = defaultSize i.val ∧
    readLE (Link.dataBytes rodata) 8 (0x1100 + i.val*8) = defaultData i.val := by
  simp only [← Link.read_drop rodata]
  decide +kernel

theorem Constants.release {domain : Nat → Prop} {m : RAM} {i : Nat}
    (rom : Link.Rodata domain dataAddress rodata m) (index : i < 3) :
    Constants domain m i := by
  obtain ⟨a, b, c, d, e⟩ := words ⟨i, index⟩
  have := within
  have load (n off p v : Nat) (size : off+n ≤ rodata.length)
      (addr : 0x1bca0+off = p) (val : readLE (Link.dataBytes rodata) n off = v) :
      WordAt domain m n p v := by
    obtain ⟨mapped, value⟩ := rom.load size
    rw [show dataAddress = 0x1bca0 from rfl, addr] at mapped value
    exact ⟨mapped, value.trans val⟩
  exact ⟨load _ (0x10d0 + i*4) _ _ (by omega) (by omega) a,
    load _ (0x10dc + i*4) _ _ (by omega) (by omega) b,
    load _ (0x10e8 + i*4) _ _ (by omega) (by omega) c,
    load _ (0x10f4 + i*4) _ _ (by omega) (by omega) d,
    load _ (0x1100 + i*8) _ _ (by omega) (by omega) e⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Table

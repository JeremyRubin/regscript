import VerifierFetch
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
def defaultData (i : Nat) := if i = 0 then 0x19818 else if i = 1 then 0x19860 else 0x1989a

def WordAt (domain : Nat → Prop) (m : RAM) (n p v : Nat) :=
  Mapped domain n p ∧ readLE m n p = v

structure Constants (domain : Nat → Prop) (m : RAM) (i : Nat) : Prop where
  symbols : WordAt domain m 4 (0x197cc + i*4) (alphabet i)
  max : WordAt domain m 4 (0x197d8 + i*4) (maxLog i)
  log : WordAt domain m 4 (0x197e4 + i*4) (defaultLog i)
  size : WordAt domain m 4 (0x197f0 + i*4) (defaultSize i)
  ptr : WordAt domain m 8 (0x19800 + i*8) (defaultData i)

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

private theorem within : 0x690 ≤ rodata.length := by decide +kernel

private theorem words : ∀ i : Fin 3,
    readLE (Link.dataBytes rodata) 4 (0x644 + i.val*4) = alphabet i.val ∧
    readLE (Link.dataBytes rodata) 4 (0x650 + i.val*4) = maxLog i.val ∧
    readLE (Link.dataBytes rodata) 4 (0x65c + i.val*4) = defaultLog i.val ∧
    readLE (Link.dataBytes rodata) 4 (0x668 + i.val*4) = defaultSize i.val ∧
    readLE (Link.dataBytes rodata) 8 (0x678 + i.val*8) = defaultData i.val := by decide +kernel

theorem Constants.release {domain : Nat → Prop} {m : RAM} {i : Nat}
    (rom : Link.Rodata domain dataAddress rodata m) (index : i < 3) :
    Constants domain m i := by
  obtain ⟨a, b, c, d, e⟩ := words ⟨i, index⟩
  have := within
  have load (n off p v : Nat) (size : off+n ≤ rodata.length)
      (addr : 0x19188+off = p) (val : readLE (Link.dataBytes rodata) n off = v) :
      WordAt domain m n p v := by
    obtain ⟨mapped, value⟩ := rom.load size
    rw [show dataAddress = 0x19188 from rfl, addr] at mapped value
    exact ⟨mapped, value.trans val⟩
  exact ⟨load _ (0x644 + i*4) _ _ (by omega) (by omega) a,
    load _ (0x650 + i*4) _ _ (by omega) (by omega) b,
    load _ (0x65c + i*4) _ _ (by omega) (by omega) c,
    load _ (0x668 + i*4) _ _ (by omega) (by omega) d,
    load _ (0x678 + i*8) _ _ (by omega) (by omega) e⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Table

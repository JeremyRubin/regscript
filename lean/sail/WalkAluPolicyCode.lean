import WalkAlu
import VerifierExecPolicy

/-! The grouped ALU finishes the selector pair, reads the operation kind,
then builds a two-byte Reader in the 80-byte frame before calling policy. -/
namespace RegScript.RV64.SailProof.WalkBatch.Grouped

open BatchId Verifier

noncomputable section

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

def descriptorRegs (op : Alu) (w : Registers) (kind : Nat) :=
  let t := put (put w 11 (op.plus (w 2) 36)) 12 0x1d000
  let t := put t 12 (op.plus (t 12) (2^64-1736))
  let t := put t 10 (op.plus (t 12) (w 10))
  put (put t 13 (op.plus 0 2)) 12 kind

def policyArgs (w : Registers) (site : Nat) :=
  let t := put (put (put w 11 (rv.plus (w 2) 8)) 10 (rv.plus (w 9) 0)) 13 (rv.plus (w 8) 0)
  put t 1 (address (site+78))

structure PolicyCode (insns : List Insn) (site policy : Nat) : Prop where
  setup : ∀ op w, runSegment insns op 10 (site+63) w =
    (.write 1 (op.plus (w 2) 37) (op.byte (w 11)) <|
    .read 1 (op.plus (op.plus (op.plus 0x1d000 (2^64-1736)) (w 10)) 0) fun kind =>
      .write 8 (op.plus (w 2) 8) (op.plus (w 2) 36) <|
      .write 8 (op.plus (w 2) 16) (op.plus 0 2) <|
      .write 8 (op.plus (w 2) 24) 0 <|
      .tail (address (site+73)) (descriptorRegs op w kind))
  call : ∀ w, runSegment insns rv 5 (site+73) w =
    .tail (address policy) (policyArgs w site)

theorem policyCode : PolicyCode code 6819 5693 := by
  refine ⟨?_, policy_alu_call⟩
  intro op w
  simp only [Indexed.replay_eq]
  rfl

def KindTable (domain : Nat → Prop) (m : RAM) :=
  ∀ {i : Nat} {kind : UInt8}, Extensions.Alu.kinds[i]? = some kind →
    Mapped domain 1 (0x1c938 + i) ∧ readLE m 1 (0x1c938 + i) = kind.toNat

private theorem kinds :
    ∀ i : Fin 10, readLE (Link.dataBytes rodata) 1 (3224 + i.val) =
      Extensions.Alu.kinds[i.val].toNat := by decide +kernel

theorem kindTable {domain : Nat → Prop} {m : RAM}
    (rom : Link.Rodata domain dataAddress rodata m) : KindTable domain m := by
  intro i kind found
  obtain ⟨lt, rfl⟩ := Array.getElem?_eq_some_iff.mp found
  have bound : i < 10 := lt
  have size : 3234 ≤ rodata.length := by decide +kernel
  have load := rom.load (offset := 3224 + i) (n := 1) (by omega)
  rw [← Nat.add_assoc] at load
  exact ⟨load.1, load.2.trans (kinds ⟨i,bound⟩)⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Grouped

import ExecSegmentDescriptors
import Link.Memory
import RegScript.Extensions.StreamingSha

/-! Call boundary of the portable SHA-256 continuation helper. The saved
  state may already occupy the output buffer. All state and segment
  reads complete before any write to that buffer. -/
namespace RegScript.RV64.SailProof.ExtensionOp.Sha

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1300000

open Extensions

def result (saved : Bytes) (parts : List Bytes) (finish framed : Bool) : Option Bytes := do
  let state ← StreamingSha.decode saved
  let input := if framed then StreamingSha.frameParts parts else parts
  guard (state.count + input.flatten.length < 2^61)
  return StreamingSha.result (if finish then .finalize else .update) state input

/-- The continuation frame is 288 bytes. Its nested update uses an
    additional 432 bytes below that frame, including the word schedule. -/
def base (v : Registers) := v 2 - 720

def Outside (v : Registers) (p n : Nat) :=
  p+n ≤ base v ∨ v 2 ≤ p ∨ n = 0

structure Constants (domain : Nat → Prop) (m : RAM) : Prop where
  words : Mapped domain 256 0x1ba80
  table : ∀ i, i < 64 → readLE m 4 (0x1ba80+4 * i) = Sha256Core.constants[i]!.toNat
  pad : SourceOp.Borrow domain m 0x1bb80 (0x80 :: List.replicate 63 0)

structure Args (domain : Nat → Prop) (v : Registers) (pc : Nat) (m : RAM)
    (saved : Bytes) (parts : List Bytes) (finish framed : Bool) : Prop where
  fits : ∀ i, v i < 2^64
  link : v 1 = address pc
  room : 720 ≤ v 2
  stack : Mapped domain 720 (base v)
  constants : Constants domain m
  below : 0x1bbc0 ≤ base v
  state : SourceOp.Borrow domain m (v 10) saved
  size : v 11 = saved.length
  safe : Outside v (v 10) saved.length
  table : SegmentOp.Descriptors domain m (v 12) parts (Outside v)
  count : v 13 = parts.length
  descriptors : Mapped domain (16*parts.length) (v 12)
  separate : v 2 ≤ v 12
  limit : v 12+16*parts.length+8 < 2^64
  final : v 14 = finish.toNat
  frame : v 15 = framed.toNat
  output : Mapped domain 103 (v 16)
  space : v 16+103 < 2^64
  above : v 2 ≤ v 16

def Answer (text : List Nat) (domain : Nat → Prop) (s : Cpu) (v : Registers) (pc : Nat)
    (m : RAM) (out : Option Bytes) :=
  Link.ThroughMemory text domain (fun back =>
    ∃ n t a, Link.AtPC text domain back n pc t a ∧ Preserved v t ∧
      t 10 = (out.getD []).length ∧ (out.getD []).length ≤ 103 ∧
      SourceOp.Borrow domain a (v 16) (out.getD []) ∧
      ∀ i, (i < base v ∨ v 2 ≤ i) → (i < v 16 ∨ v 16+(out.getD []).length ≤ i) → a i = m i) s

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ExtensionOp.Sha

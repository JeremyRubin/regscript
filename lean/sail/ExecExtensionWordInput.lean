import Link.CallRegisters
import ExecExtensionWordCode
import VerifierOperandReader
import SourceBorrow
import RegScript.ReleaseWords

/-! rs_extension_word consumes exactly one framed selector. The caller
supplies the linked source proof for the resulting scratch and cursor. -/
namespace RegScript.RV64.SailProof.ExtensionOp.Word

noncomputable section

open Verifier

def base (v : Registers) := v 2 - 48

structure Input (domain : Nat → Prop) (v : Registers) (pc p len : Nat) (m : RAM)
    (sel : UInt8) (bs : Bytes) : Prop where
  link : v 1 = address pc
  room : 48 ≤ v 2
  stack : Mapped domain 48 (base v)
  machine : v 10+352 ≤ 2^64
  reader : Mapped domain 24 (v 11)
  program : Mapped domain len p
  data : OperandReader (v 11) p len m (sel::bs)
  out : Mapped domain 8 (v 12)
  above : v 2 ≤ v 12
  below : v 12+8 ≤ v 11
  separate : p+len ≤ base v ∨ v 12+8 ≤ p

def Scratch (v : Registers) (a m : RAM) :=
  ∀ k, (k < base v ∨ v 2 ≤ k) → (k < v 11+16 ∨ v 11+24 ≤ k) → a k = m k

def Resolve (text : List Nat) (domain : Nat → Prop) (v : Registers) (m : RAM)
    (start source : Nat) (sel : UInt8) (value : Option Bytes) :=
  ∀ {s : Cpu} {t : Registers} {a : RAM} {fuel}, Scratch v a m →
    t 10 = v 10 → t 12 = base v → SourceOp.Args t (start+17) sel →
    Link.AtPC text domain s fuel source t a → SourceOp.Reads text domain s t (start+17) a value

def Result (text : List Nat) (domain : Nat → Prop) (s : Cpu) (v : Registers)
    (pc p len : Nat) (m : RAM) (bs : Bytes) (answer : Option UInt64) :=
  ∃ n t a, Preserved v t ∧ t 10 = answer.isSome.toNat ∧
    Link.AtPC text domain s n pc t a ∧ OperandReader (v 11) p len a bs ∧
    (∀ x, answer = some x → readLE a 8 (v 12) = x.toNat) ∧
    ∀ k, (k < base v ∨ v 2 ≤ k) → (k < v 11+16 ∨ v 11+24 ≤ k) →
      (answer = none ∨ k < v 12 ∨ v 12+8 ≤ k) → a k = m k

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ExtensionOp.Word

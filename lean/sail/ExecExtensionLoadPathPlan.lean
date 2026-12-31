import ExecExtensionPool
import ExecExtensionCost
import SourceRingRow

/-! LOADPATH writes only its local span, meter, live range and the
selected bytes. A zero-depth path leaves all arena bytes untouched. -/
namespace RegScript.RV64.SailProof.ExtensionOp.LoadPath

noncomputable section

open Verifier

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {domain : Nat → Prop} {v w t u : Registers} {m a z : RAM} {s : Cpu}
  {text : List Nat} {pc p len fuel start byte source word size : Nat}
  {sel : UInt8} {bs xs : Bytes} {value : Option Bytes}

variable {tx : Link.Transaction} {table pcNext fail machine field index src dst data : Nat}
  {post : Cpu → Prop} {work : CSource.Charge.Work}

open WalkBatch CSource.Charge

variable {arena banks pool rowPtr : Nat} {id : UInt8} {b : ReleaseDirectory.Bank}


def shape (b : ReleaseDirectory.Bank) :=
  b.width = 32 ∧ b.stride = 32 ∧ 128 ≤ b.capacity

instance (b : ReleaseDirectory.Bank) : Decidable (shape b) := by unfold shape; infer_instance

def result (tx : Link.Transaction) (id : UInt8) (banks index : Nat)
    (b : ReleaseDirectory.Bank) (work : Work) : Option Bytes := do
  guard (id.toNat < banks ∧ shape b)
  let xs ← tx.value 256 index
  guard (VM.units xs.length ≤ work.remaining.toNat)
  return xs

def scratch (v : Registers) (i : Nat) := i < base v+1240 ∨ base v+1256 ≤ i

structure Plan (text : List Nat) (domain : Nat → Prop) (tx : Link.Transaction) (v : Registers)
    (m : RAM) (work : Work) (id : UInt8) (index table pool banks arena data : Nat)
    (b : ReleaseDirectory.Bank) : Prop where
  machine : PolicyOp.VerifyMachine domain v m work
  host : Table text domain tx (v 10) table m
  separate : table+88 ≤ base v ∨ v 2 ≤ table
  directory : Pool domain (v 10) pool banks m
  high : v 2 ≤ pool
  apart : pool+1592 ≤ v 10 ∨ v 10+352 ≤ pool
  descriptor : id.toNat < banks → ∃ first count,
    SourceOp.Row domain m (pool + 24 * id.toNat) arena b first count
  storage : readLE m 8 (pool+1584) = arena
  span : id.toNat < banks → shape b →
    Storage domain (v 10) (base v+1240) (base v+1256) data m (tx.value 256 index)
  target : id.toNat < banks → shape b → Mapped domain 4096 (arena+b.offset)
  outside : id.toNat < banks → shape b → arena+b.offset+4096 ≤ base v ∨ v 2 ≤ arena+b.offset
  separateData : id.toNat < banks → shape b → ∀ xs, tx.value 256 index = some xs →
    arena+b.offset+xs.length ≤ data ∨ data+xs.length ≤ arena+b.offset
  separateRow : id.toNat < banks → shape b →
    arena+b.offset+4096 ≤ pool ∨ pool+1592 ≤ arena+b.offset
  separateMachine : id.toNat < banks → shape b →
    arena+b.offset+4096 ≤ v 10 ∨ v 10+352 ≤ arena+b.offset

def replace (m : RAM) (rowPtr depth : Nat) :=
  storeLE (storeLE m 4 (rowPtr+8) 0) 4 (rowPtr+12) depth

def effect (v : Registers) (m : RAM) (work : Work) (rowPtr dst data : Nat) : Option Bytes → RAM
  | none => m
  | some xs =>
    replace (Link.moveBytes (receipt v m (bodyCost work (VM.units xs.length))) dst data xs.length)
      rowPtr (xs.length / 32)

def Done (text : List Nat) (domain : Nat → Prop) (v : Registers) (pc start : Nat)
    (m : RAM) (work : Work) (rowPtr dst data : Nat) (answer : Option Bytes) (s : Cpu) :=
  ∃ n t z, Frame domain v t pc z ∧ t 10 = answer.isSome.toNat ∧
    Link.AtPC text domain s n (start+503) t z ∧
    ∀ i, scratch v i → z i = effect v m work rowPtr dst data answer i

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ExtensionOp.LoadPath

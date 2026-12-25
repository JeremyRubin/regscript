import ExecPolicyEntry
import RegScript.ReleaseWords

/-! The second arithmetic switch subtracts four from the operation
  kind and loads a signed 32-bit target from a separate jump table. -/
namespace RegScript.RV64.SailProof.PolicyOp.Arith

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def Simple (kind : UInt8) : Prop :=
  kind = 4 ∨ kind = 5 ∨ kind = 6 ∨ kind = 7

def result (kind : UInt8) (x y : UInt64) : Bytes :=
  if kind = 4 then ReleaseWords.word (x.toNat + y.toNat)
  else if kind = 5 then ReleaseWords.word (x-y).toNat
  else if kind = 6 then ReleaseWords.predicate (x == y)
  else ReleaseWords.predicate (x < y)

def arm (kind : UInt8) :=
  if kind = 4 then 1033 else if kind = 5 then 1162 else if kind = 6 then 1153 else 1179

def slot (kind : UInt8) := 0x1b4fc + 4*(kind.toNat-4)

structure Target (domain : Nat → Prop) (m : RAM) (policy : Nat) (kind : UInt8) : Prop where
  mapped : Mapped domain 4 (slot kind)
  word : readLE m 4 (slot kind) = address (policy+arm kind)
  small : address (policy+arm kind) < 2^31

def adjust (op : Alu) (w : Registers) :=
  let t := put w 18 (op.plus (w 18) (2^64-4))
  put (put t 11 (op.plus 0 28)) 10 (op.plus 0 0)

def jump (op : Alu) (w : Registers) (dest : Nat) :=
  let scaled := op.left (w 18) 2
  let t := put (put w 18 scaled) 11 0x1b000
  let base := op.plus 0x1b000 0x4fc
  let t := put (put t 11 base) 11 (op.plus base scaled)
  put t 11 (op.signed 32 dest)

structure Dispatch (code : List Insn) (bytes : List Nat) (addr policy : Nat) : Prop where
  guard : ∀ op w, runSegment code op 4 (policy+1023) w =
    let t := adjust op w
    if t 11 < t 18 then .tail (address (policy+988)) t else .tail (address (policy+1027)) t
  select : ∀ op w, runSegment code op 6 (policy+1027) w =
    .read 4 (op.plus (op.plus (op.plus 0x1b000 0x4fc) (op.left (w 18) 2)) 0) fun dest =>
      let t := jump op w dest
      dispatch code.length (jalrTarget (t 11) 0) t (runSegment code op 0)
  target : ∀ {domain m}, Link.Rodata domain addr bytes m → ∀ kind, Simple kind → Target domain m policy kind

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.Arith

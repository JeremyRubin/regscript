import PolicyDataCharge
import VerifierCompact

/-! The packed literal reads a CompactSize length from the program
  reader, charges the receipt, and takes the literal payload before
  joining the ordinary MOVE writer. -/
namespace RegScript.RV64.SailProof.PolicyOp.Const

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier

def priced (op : Alu) (w : Registers) (left : Nat) :=
  let t := put (put w 10 left) 12 (op.plus (w 11) 7)
  put t 12 (op.right (t 12) 3)

def paid (op : Alu) (w : Registers) (spent : Nat) :=
  let t := put (put w 13 (op.signed 32 spent)) 10 (op.subWord (w 10) (w 12))
  put t 12 (op.plus (t 13) (w 12))

structure Code (code : List Insn) (policy compact take : Nat) : Prop where
  input : ∀ w, runSegment code rv 1 (policy+170) w =
    if w 18 = 0 then .tail (address (policy+172)) w else .tail (address (policy+171)) w
  length : ∀ op w, runSegment code op 2 (policy+172) w =
    .tail (address (policy+174))
      (put (put w 11 (op.plus (w 2) 560)) 10 (op.plus (w 19) 0))
  read : Replay.callTarget code (policy+174) = some (address compact)
  valid : ∀ op w, runSegment code op 3 (policy+176) w =
    let t := put (put w 11 (op.plus (w 10) 0)) 10 (op.plus 0 0)
    if op.plus (w 10) 0 = 0 then .tail (address (policy+855)) t else .tail (address (policy+179)) t
  width : ∀ op w, runSegment code op 3 (policy+179) w =
    .read 8 (op.plus (w 2) 560) fun n =>
      let t := put (put w 11 n) 12 (op.plus 0 520)
      if t 12 < n then .tail (address (policy+855)) t else .tail (address (policy+182)) t
  cost : ∀ op w, runSegment code op 4 (policy+182) w =
    .read 4 (op.plus (w 8) 20) fun left =>
      let t := priced op w left
      if left < t 12 then .tail (address (policy+854)) t else .tail (address (policy+186)) t
  debit : ∀ op w, runSegment code op 5 (policy+186) w =
    .read 4 (op.plus (w 8) 16) fun spent =>
      let t := paid op w spent
      .write 4 (op.plus (w 8) 16) (op.low (t 12)) <|
      .write 4 (op.plus (w 8) 20) (op.low (t 10)) <|
        .tail (address (policy+191)) t
  span : ∀ op w, runSegment code op 2 (policy+191) w =
    .tail (address (policy+193)) (put (put w 12 (op.plus (w 2) 16)) 10 (op.plus (w 19) 0))
  call : Replay.callTarget code (policy+193) = some (address take)
  present : ∀ w, runSegment code rv 1 (policy+195) w =
    if w 10 = 0 then .tail (address (policy+855)) w else .tail (address (policy+196)) w
  payload : ∀ op w, runSegment code op 3 (policy+196) w =
    .read 8 (op.plus (w 2) 16) fun p =>
    .read 8 (op.plus (w 2) 24) fun len =>
      .tail (address (policy+696)) (put (put w 12 p) 13 len)

structure Linked (text bytes : List Nat) (addr policy compact take : Nat) : Prop where
  code : Code (loadLinked text 0) policy compact take
  length : Link.Leaf text compact rsCompactBytes
  span : Link.Leaf text take rsTakeBytes
  target : ∀ {domain m}, Link.Rodata domain addr bytes m → Target domain m policy 0 170

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.Const

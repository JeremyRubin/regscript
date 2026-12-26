import ExecPolicyByteFetch
import VerifierOperandReader

/-! The two arithmetic reads call rs_byte and rs_source separately.
  Both keep the selector in a stack byte for numeric validation. -/
namespace RegScript.RV64.SailProof.PolicyOp.Arith

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier Pair CSource.Charge

def byteArgs (op : Alu) (w : Registers) :=
  put (put w 11 (op.plus (w 2) 560)) 10 (op.plus (w 19) 0)

def sourceArgs (op : Alu) (w : Registers) (sel : Nat) :=
  put (put (put w 11 sel) 12 (op.plus (w 2) 16)) 10 (op.plus (w 8) 0)

structure ReadCode (code : List Insn) (policy site byte source : Nat) : Prop where
  setup : ∀ op w, runSegment code op 4 site w =
    runSegment code op 2 (site+2) (byteArgs op w)
  read : Replay.callTarget code (site+2) = some (address byte)
  valid : ∀ w, runSegment code rv 1 (site+4) w =
    if w 10 = 0 then .tail (address (policy+854)) w else .tail (address (site+5)) w
  args : ∀ op w, runSegment code op 5 (site+5) w =
    .read 1 (op.plus (w 2) 560) fun x =>
      runSegment code op 2 (site+8) (sourceArgs op w x)
  call : Replay.callTarget code (site+8) = some (address source)
  room : address (site+10) < 2^64
  status : ∀ w, runSegment code rv 1 (site+10) w =
    if w 10 = 0 then .tail (address (policy+854)) w else .tail (address (site+11)) w

structure InputCode (text bytes : List Nat) (addr policy byte source : Nat) : Prop where
  leaf : Link.Leaf text byte rsByteBytes
  first : ReadCode (loadLinked text 0) policy (policy+67) byte source
  second : ReadCode (loadLinked text 0) policy (policy+521) byte source
  table : ∀ {domain m}, Link.Rodata domain addr bytes m → ∀ i : Fin 47,
    4 ≤ i.val → i.val ≤ 7 → PolicyOp.Target domain m policy i 67

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.Arith

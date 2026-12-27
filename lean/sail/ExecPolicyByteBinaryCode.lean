import ExecPolicyByteState

/-! The byte loop shares one store and advance block. It skips
  each exhausted source independently, substituting zero at that
  position before applying XOR, AND or OR. -/
namespace RegScript.RV64.SailProof.PolicyOp.ByteOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier VM.CPolicyBytes

def binaryStart (op : Alu) (w : Registers) (i j : Nat) :=
  let t := put (put (put w 12 (op.plus 0 0)) 14 i) 15 j
  let t := put (put t 16 (op.plus (w 2) 16)) 17 (op.plus 0 39)
  put (put t 5 (op.plus 0 38)) 6 (op.plus (w 13) 0)

def binaryNext (op : Alu) (w : Registers) :=
  let t := put (put w 12 (op.plus (w 12) 1)) 14 (op.plus (w 14) 1)
  let t := put (put t 15 (op.plus (w 15) 1)) 6 (op.plus (w 6) (2^64-1))
  put t 16 (op.plus (w 16) 1)

structure BinaryCode (code : List Insn) (policy : Nat) : Prop where
  empty : ∀ w, runSegment code rv 1 (policy+588) w =
    if w 13 = 0 then .tail (address (policy+620)) w else .tail (address (policy+589)) w
  init : ∀ op w, runSegment code op 8 (policy+589) w =
    .read 8 (op.plus (w 2) 560) fun i =>
    .read 8 (op.plus (w 2) 544) fun j =>
      .tail (address (policy+605)) (binaryStart op w i j)
  join : ∀ op w, runSegment code op 1 (policy+597) w =
    .tail (address (policy+598)) (put w 7 (op.join (w 28) (w 7)))
  write : ∀ op w, runSegment code op 7 (policy+598) w =
    (.write 1 (op.plus (w 16) 0) (op.byte (w 7)) <|
      let t := binaryNext op w
      if t 6 = 0 then .tail (address (policy+620)) t else .tail (address (policy+605)) t)
  testLeft : ∀ w, runSegment code rv 1 (policy+605) w =
    if w 12 ≥ w 11 then .tail (address (policy+611)) w else .tail (address (policy+606)) w
  left : ∀ op w, runSegment code op 2 (policy+606) w =
    .read 1 (op.plus (w 14) 0) fun b =>
      if w 12 < w 10 then .tail (address (policy+613)) (put w 7 b)
      else .tail (address (policy+608)) (put w 7 b)
  padRight : ∀ op w, runSegment code op 2 (policy+608) w =
    let t := put w 28 (op.plus 0 0)
    if w 18 ≠ w 17 then .tail (address (policy+615)) t else .tail (address (policy+610)) t
  toJoin : ∀ w, runSegment code rv 1 (policy+610) w =
    .tail (address (policy+597)) w
  padLeft : ∀ op w, runSegment code op 2 (policy+611) w =
    let t := put w 7 (op.plus 0 0)
    if w 12 ≥ w 10 then .tail (address (policy+608)) t else .tail (address (policy+613)) t
  right : ∀ op w, runSegment code op 2 (policy+613) w =
    .read 1 (op.plus (w 15) 0) fun b =>
      if w 18 = w 17 then .tail (address (policy+597)) (put w 28 b)
      else .tail (address (policy+615)) (put w 28 b)
  testMask : ∀ w, runSegment code rv 1 (policy+615) w =
    if w 18 ≠ w 5 then .tail (address (policy+618)) w else .tail (address (policy+616)) w
  mask : ∀ op w, runSegment code op 2 (policy+616) w =
    .tail (address (policy+598)) (put w 7 (op.mask (w 28) (w 7)))
  xor : ∀ op w, runSegment code op 2 (policy+618) w =
    .tail (address (policy+598)) (put w 7 (op.xor (w 28) (w 7)))

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.ByteOp

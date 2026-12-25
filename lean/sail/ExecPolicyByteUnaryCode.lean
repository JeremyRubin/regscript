import ExecPolicyByteState

/-! Both unary loops advance the output pointer to an exclusive
  limit. BYTEREV uses the other register for the input and walks it
  backwards. INVERT instead flips the loaded byte before the store. -/
namespace RegScript.RV64.SailProof.PolicyOp.ByteOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace UnaryPath

def src (rev : Bool) := if rev then 11 else 10
def dst (rev : Bool) := if rev then 10 else 11
def setup (rev : Bool) := if rev then 5 else 3
def count (rev : Bool) := if rev then 5 else 6

def start (rev : Bool) (op : Alu) (w : Registers) (p : Nat) :=
  let out := op.plus (w 2) 16
  let t := put (put w (src rev) p) (dst rev) out
  let t := if rev then
      let endPtr := op.plus (w 13) p
      put (put t 11 endPtr) 11 (op.plus endPtr (2^64-1))
    else t
  put t 12 (op.plus out (w 13))

def value (rev : Bool) (op : Alu) (b : Nat) :=
  if rev then b else op.xor b (2^64-1)

def advance (rev : Bool) (op : Alu) (w : Registers) (b : Nat) :=
  let t := put w 14 b
  let t := if rev then t else put t 14 (value rev op b)
  let t := put t (dst rev) (op.plus (w (dst rev)) 1)
  put t (src rev) (op.plus (w (src rev)) (if rev then 2^64-1 else 1))

end UnaryPath

open UnaryPath

structure UnaryPath (code : List Insn) (policy : Nat)
    (rev : Bool) (first loop exit : Nat) : Prop where
  empty : ∀ w, runSegment code rv 1 first w =
    if w 13 = 0 then .tail (address (policy+733)) w else .tail (address (first+1)) w
  init : ∀ op w, runSegment code op (setup rev) (first+1) w =
    .read 8 (op.plus (w 2) 560) fun p => .tail (address loop) (start rev op w p)
  byte : ∀ op w, runSegment code op (count rev) loop w =
    .read 1 (op.plus (w (src rev)) 0) fun b =>
    .write 1 (op.plus (w (dst rev)) 0) (op.byte (value rev op b)) <|
      let t := advance rev op w b
      if t (dst rev) ≠ w 12 then .tail (address loop) t else .tail (address exit) t
  finish : ∀ w, runSegment code rv 1 exit w = .tail (address (policy+733)) w

structure UnaryCode (code : List Insn) (policy : Nat) : Prop where
  invert : UnaryPath code policy false (policy+360) (policy+364) (policy+370)
  reverse : UnaryPath code policy true (policy+689) (policy+695) (policy+700)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.ByteOp

import ExecPolicySchnorrWord
import ExecPolicyPackCompactBytes

/-! The expected register is read after the callback. Its span occupies
  the two words immediately above the saved callback result byte. -/
namespace RegScript.RV64.SailProof.PolicyOp.Schnorr

noncomputable section

set_option maxRecDepth 4096

def claimArgs (op : Alu) (w : Registers) :=
  let t := put (put w 11 (op.mask (w 9) 255)) 12 (op.plus (w 2) 544)
  put t 10 (op.plus (w 8) 0)

def claimRegs (op : Alu) (w : Registers) (p a b c d e f g h bit : Nat) :=
  let t := put (put (put (put (put w 10 p) 11 a) 12 b) 13 c) 14 d
  let x := op.left a 16
  let y := op.left b 8
  let t := put (put (put t 11 x) 12 y) 11 (op.join y x)
  let t := put (put (put (put t 12 e) 15 f) 16 g) 10 h
  let t := put (put t 14 (op.left d 24)) 12 (op.left e 16)
  let t := put t 12 (op.join (t 14) (t 12))
  let t := put t 15 (op.left f 8)
  let t := put t 14 (op.join (t 15) g)
  let t := put t 11 (op.join (t 11) c)
  let t := put t 11 (op.left (t 11) 32)
  let t := put t 11 (op.join (t 11) (t 12))
  let t := put t 12 bit
  let t := put t 11 (op.join (t 14) (t 11))
  let t := put t 11 (op.left (t 11) 8)
  put t 10 (op.join (t 11) h)

structure ClaimCode (code : List Insn) (policy source : Nat) : Prop where
  setup : ∀ op w, runSegment code op 5 (policy+970) w =
    runSegment code op 2 (policy+973) (claimArgs op w)
  target : Replay.callTarget code (policy+973) = some (address source)
  room : address (policy+975) < 2^64
  status : ∀ w, runSegment code rv 3 (policy+975) w =
    let t := put (put w 11 (rv.plus (w 10) 0)) 10 0
    if t 11 = 0 then .tail (address (policy+876)) t else .tail (address (policy+978)) t
  size : ∀ w, runSegment code rv 3 (policy+978) w =
    .read 8 (rv.plus (w 2) 552) fun n =>
      let t := put (put w 11 n) 12 8
      if n ≠ 8 then .tail (address (policy+876)) t else .tail (address (policy+981)) t
  read : ∀ op w, runSegment code op 24 (policy+981) w =
    Pack.octets op (w 2) 544 fun p a b c d e f g h =>
    .read 1 (op.plus (w 2) 543) fun bit =>
      .tail (address (policy+1005)) (claimRegs op w p a b c d e f g h bit)
  compare : ∀ w, runSegment code rv 4 (policy+1005) w =
    .tail (address (policy+876)) (put w 10 (if w 10 = w 12 then 1 else 0))

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.Schnorr

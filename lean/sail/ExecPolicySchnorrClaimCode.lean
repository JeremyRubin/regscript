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
  let t := put (put (put (put (put w 10 p) 11 d) 12 c) 13 b) 14 a
  let t := put (put (put (put t 15 h) 16 g) 17 f) 10 e
  let t := put (put t 14 (op.left a 16)) 13 (op.left b 8)
  let t := put t 13 (op.join (t 13) (t 14))
  let t := put (put t 11 (op.left d 24)) 10 (op.left e 16)
  let t := put t 10 (op.join (t 11) (t 10))
  let t := put t 17 (op.left f 8)
  let t := put t 11 (op.join (t 17) g)
  let t := put t 12 (op.join (t 13) c)
  let t := put t 12 (op.left (t 12) 32)
  let t := put t 10 (op.join (t 12) (t 10))
  let t := put t 12 bit
  let t := put t 10 (op.join (t 11) (t 10))
  let t := put t 10 (op.left (t 10) 8)
  put t 10 (op.join (t 10) h)

structure ClaimCode (code : List Insn) (policy source : Nat) : Prop where
  setup : ∀ op w, runSegment code op 5 (policy+1007) w =
    runSegment code op 2 (policy+1010) (claimArgs op w)
  target : Replay.callTarget code (policy+1010) = some (address source)
  room : address (policy+1012) < 2^64
  status : ∀ w, runSegment code rv 3 (policy+1012) w =
    let t := put (put w 11 (rv.plus (w 10) 0)) 10 0
    if t 11 = 0 then .tail (address (policy+897)) t else .tail (address (policy+1015)) t
  size : ∀ w, runSegment code rv 3 (policy+1015) w =
    .read 8 (rv.plus (w 2) 552) fun n =>
      let t := put (put w 11 n) 12 8
      if n ≠ 8 then .tail (address (policy+897)) t else .tail (address (policy+1018)) t
  read : ∀ op w, runSegment code op 24 (policy+1018) w =
    Pack.octets .word op (w 2) 544 fun p a b c d e f g h =>
    .read 1 (op.plus (w 2) 543) fun bit =>
      .tail (address (policy+1042)) (claimRegs op w p a b c d e f g h bit)
  compare : ∀ w, runSegment code rv 4 (policy+1042) w =
    .tail (address (policy+897)) (put w 10 (if w 10 = w 12 then 1 else 0))

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.Schnorr

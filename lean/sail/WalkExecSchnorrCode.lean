import WalkEffectSchnorr

/-! Rebuild the three-register reader below the seven walker spills.
The high nibble of the first byte is the verdict operand. -/
namespace RegScript.RV64.SailProof.WalkBatch.ShortSignature

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def args (op : Alu) (w : Registers) (x y : Nat) :=
  let t := put (put w 13 x) 10 y
  let t := put (put t 11 (op.plus (w 2) 16)) 12 (op.plus 0 3)
  let t := put (put (put t 11 (op.mask x 15)) 12 (op.right y 4)) 10 (op.mask y 15)
  put (put (put t 13 (op.right x 4)) 11 (op.plus (w 2) 24)) 12 (op.plus 0 36)

structure Code (code : List Insn) (start policy : Nat) : Prop where
  mode : ∀ w, runSegment code rv 1 (start+194) w =
    if w 10 = 0 then .tail (address (start+154)) w else .tail (address (start+195)) w
  pack : ∀ op w, runSegment code op 17 (start+195) w =
    .read 1 (op.plus (w 2) 8) fun x =>
    .read 1 (op.plus (w 2) 55) fun y =>
    .write 8 (op.plus (w 2) 24) (op.plus (w 2) 16) <|
    .write 8 (op.plus (w 2) 32) (op.plus 0 3) <|
    .write 8 (op.plus (w 2) 40) 0 <|
    .write 1 (op.plus (w 2) 16) (op.byte (op.mask x 15)) <|
    .write 1 (op.plus (w 2) 17) (op.byte (op.right y 4)) <|
    .write 1 (op.plus (w 2) 18) (op.byte (op.mask y 15)) <|
    .tail (address (start+592)) (args op w x y)
  setup : ∀ op w, runSegment code op 1 (start+592) w =
    .tail (address (start+593)) (put w 10 (op.plus (w 19) 0))
  call : Replay.callTarget code (start+593) = some (address policy)
  back : ∀ op w, runSegment code op 1 (start+595) w =
    .tail (address (start+154)) w

def localReader (a : RAM) (sp : Nat) (x y : UInt8) :=
  let a := storeLE a 8 (sp+24) (sp+16)
  let a := storeLE a 8 (sp+32) 3
  let a := storeLE a 8 (sp+40) 0
  let a := storeLE a 1 (sp+16) (x%16).toNat
  let a := storeLE a 1 (sp+17) (y/16).toNat
  storeLE a 1 (sp+18) (y%16).toNat

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.ShortSignature

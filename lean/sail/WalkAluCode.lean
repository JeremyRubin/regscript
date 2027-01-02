import WalkAlu

/-! Execution reads the group descriptor only after the scan and range
guards. The two Boolean literal checks precede any policy writes. -/
namespace RegScript.RV64.SailProof.WalkBatch.Grouped

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {domain : Nat → Prop} {v u w : Registers} {pc p len start site byte fuel : Nat}
  {m a : RAM} {s : Cpu} {text : List Nat} {bs : List UInt8} {b x y : UInt8}

def addressRegs (op : Alu) (w : Registers) :=
  let t := put (put w 14 995) 13 (op.left (w 13) 1)
  let t := put (put t 10 0x1c000) 10 (op.plus 0x1c000 (2^64-1316))
  put t 10 (op.plus (t 10) (t 13))

def unpack (op : Alu) (w : Registers) (e : Nat) :=
  let t := put (put (put w 10 e) 12 (op.mask (w 12) 7)) 11 (op.mask (w 11) 7)
  let t := put (put t 13 (op.right e 1)) 15 (op.left e 60)
  let t := put (put t 16 (op.right e 11)) 14 (op.mask (t 13) 120)
  let t := put t 13 (op.right (t 15) 57)
  put (put t 12 (op.join (t 14) (t 12))) 11 (op.join (t 13) (t 11))

structure ExecCode (code : List Insn) (site : Nat) : Prop where
  classify : ∀ w, runSegment code rv 10 (site+20) w =
    .read 1 (rv.plus (w 2) 39) fun x =>
      .read 1 (rv.plus (w 2) 38) fun y =>
        if w 18 ≠ 0 then .tail (address (site+78)) (classified rv w x y)
        else .tail (address (site+30)) (classified rv w x y)
  test : ∀ w, runSegment code rv 2 (site+30) w =
    if 995 < w 13 then .tail (address (site+78)) (put w 14 995)
    else .tail (address (site+32)) (put w 14 995)
  addressOf : ∀ op w, runSegment code op 4 (site+32) (put w 14 995) =
    .tail (address (site+36)) (addressRegs op w)
  entry : ∀ op w, runSegment code op 10 (site+36) w =
    .read 2 (op.plus (w 10) 0) fun e => .tail (address (site+46)) (unpack op w e)
  boolean : ∀ w, runSegment code rv 1 (site+46) w =
    if w 16 = 0 then .tail (address (site+56)) w else .tail (address (site+47)) w
  left : ∀ w, runSegment code rv 2 (site+47) w =
    if w 12 < 18 then .tail (address (site+51)) (put w 15 18)
    else .tail (address (site+49)) (put w 15 18)
  leftGroup : ∀ w, runSegment code rv 2 (site+49) w =
    if w 14 < 24 then .tail (address (site+54)) (put w 16 24)
    else .tail (address (site+51)) (put w 16 24)
  right : ∀ w, runSegment code rv 1 (site+51) w =
    if w 11 < w 15 then .tail (address (site+56)) w else .tail (address (site+52)) w
  rightGroup : ∀ w, runSegment code rv 2 (site+52) w =
    if w 13 ≥ 24 then .tail (address (site+56)) (put w 14 24)
    else .tail (address (site+54)) (put w 14 24)
  reject : ∀ w, runSegment code rv 2 (site+54) w = .tail (address (site+78)) (put w 10 0)
  leftOrdinal : ∀ w, runSegment code rv 2 (site+56) w =
    if w 12 ≠ 15 then .tail (address (site+59)) (put w 13 15)
    else .tail (address (site+58)) (put w 13 15)
  leftTag : ∀ w, runSegment code rv 1 (site+58) w =
    .tail (address (site+59)) (put w 12 48)
  emit : ∀ w, runSegment code rv 3 (site+59) w =
    let t := put w 10 (rv.right (w 10) 8)
    .write 1 (rv.plus (w 2) 36) (rv.byte (w 12))
      (if w 11 ≠ w 13 then .tail (address (site+63)) t else .tail (address (site+62)) t)
  rightTag : ∀ w, runSegment code rv 1 (site+62) w =
    .tail (address (site+63)) (put w 11 48)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Grouped

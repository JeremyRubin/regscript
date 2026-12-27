import ExecBankAged

/-! Literal, extended, cursor and register/ordinal branch sites in rs_deque_op. -/
namespace RegScript.RV64.SailProof.BankOp.Age

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def readTag (alu : Alu) (w : Registers) (p tag : Nat) :=
  let t := put (put w 15 p) 16 (alu.plus (w 12) 1)
  let t := put t 17 (alu.plus p (w 12))
  put (put t 9 tag) 17 (alu.plus 0 64)

def readUpper (alu : Alu) (w : Registers) (upper : Nat) :=
  let t := put (put w 12 (alu.plus (w 12) 2)) 15 (alu.plus (w 15) (w 16))
  let low := alu.plus (w 9) (2^64-176)
  let t := put (put t 12 upper) 14 low
  put (put t 14 (alu.left low 32)) 12 (alu.left upper 3)

def choose (code : List Insn) (start pos : Nat) :=
  ∀ w, runSegment code rv 1 (start+pos) w =
    if w 19 ≠ 0 then .tail (address (start+37)) w else .tail (address (start+pos+1)) w

structure StoreCode (code : List Insn) (start : Nat) : Prop where
  direct : AgeBranch code start
  add : ∀ alu w, runSegment code alu 2 (start+245) w =
    let low := alu.right (w 14) 32
    .tail (address (start+247)) (put (put w 14 low) 9 (alu.plus low (w 12)))
  select : choose code start 247
  reverse : choose code start 473
  back : ∀ w, runSegment code rv 1 (start+474) w = .tail (address (start+248)) w

structure Code (code : List Insn) (start : Nat) : Prop where
  check : ∀ alu w, runSegment code alu 3 (start+26) w =
    .read 8 (alu.plus (w 18) 8) fun len =>
    .read 8 (alu.plus (w 18) 16) fun pos =>
      let t := put (put w 14 len) 12 pos
      if pos = len then .tail (address (start+71)) t else .tail (address (start+29)) t
  tag : ∀ alu w, runSegment code alu 7 (start+29) w =
    .read 8 (alu.plus (w 18) 0) fun ptr =>
    .write 8 (alu.plus (w 18) 16) (alu.plus (w 12) 1) <|
    .read 1 (alu.plus (alu.plus ptr (w 12)) 0) fun b =>
      let t := readTag alu w ptr b
      if t 9 ≥ t 17 then .tail (address (start+234)) t else .tail (address (start+36)) t
  mask : ∀ alu w, runSegment code alu 3 (start+234) w =
    let t := put (put w 17 (alu.mask (w 9) 248)) 5 (alu.plus 0 240)
    if t 17 ≠ t 5 then .tail (address (start+293)) t else .tail (address (start+237)) t
  checkUpper : ∀ w, runSegment code rv 1 (start+237) w =
    if w 16 = w 14 then .tail (address (start+71)) w else .tail (address (start+238)) w
  upper : ∀ alu w, runSegment code alu 7 (start+238) w =
    .write 8 (alu.plus (w 18) 16) (alu.plus (w 12) 2) (
    .read 1 (alu.plus (alu.plus (w 15) (w 16)) 0) fun b =>
      .tail (address (start+245)) (readUpper alu w b))
  word : ∀ alu w, runSegment code alu 2 (start+293) w =
    let t := put w 12 (alu.plus 0 255)
    if t 9 = t 12 then .tail (address (start+400)) t else .tail (address (start+295)) t
  cursor : ∀ alu w, runSegment code alu 2 (start+295) w =
    let t := put w 12 (alu.plus 0 248)
    if t 9 ≠ t 12 then .tail (address (start+414)) t else .tail (address (start+297)) t

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.BankOp.Age

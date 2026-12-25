import ExecBankAged

/-! Literal, extended, cursor and register/ordinal branch sites in rs_deque_op. -/
namespace RegScript.RV64.SailProof.BankOp.Age

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def readTag (alu : Alu) (w : Registers) (p tag : Nat) :=
  let t := put (put w 16 p) 17 (alu.plus (w 14) 1)
  let t := put t 12 (alu.plus p (w 14))
  put (put t 12 tag) 5 (alu.plus 0 63)

def readUpper (alu : Alu) (w : Registers) (upper : Nat) :=
  let t := put (put w 14 (alu.plus (w 14) 2)) 16 (alu.plus (w 16) (w 17))
  let low := alu.plus (w 12) (2^64-176)
  let t := put (put t 11 upper) 12 low
  put (put t 12 (alu.left low 32)) 11 (alu.left upper 3)

def write (code : List Insn) (pos reg : Nat) :=
  ∀ alu w, runSegment code alu 1 pos w =
    .write 8 (alu.plus (w 2) 8) (w reg) (.tail (address (pos+1)) w)

def choose (code : List Insn) (start pos : Nat) :=
  ∀ w, runSegment code rv 1 pos w =
    if w 19 ≠ 0 then .tail (address (start+329)) w else .tail (address (pos+1)) w

structure StoreCode (code : List Insn) (start : Nat) : Prop where
  literal : write code (start+34) 12
  direct : choose code start (start+35)
  add : ∀ alu w, runSegment code alu 2 (start+193) w =
    let low := alu.right (w 12) 32
    .tail (address (start+195)) (put (put w 12 low) 11 (alu.plus low (w 11)))
  extended : write code (start+195) 11
  select : choose code start (start+196)
  read : ∀ w, runSegment code rv 1 (start+197) w = .tail (address (start+36)) w
  subtract : write code (start+456) 12
  reverse : choose code start (start+457)
  back : ∀ w, runSegment code rv 1 (start+458) w = .tail (address (start+36)) w

structure Code (code : List Insn) (start : Nat) : Prop where
  check : ∀ alu w, runSegment code alu 3 (start+24) w =
    .read 8 (alu.plus (w 11) 8) fun len =>
    .read 8 (alu.plus (w 11) 16) fun pos =>
      let t := put (put w 15 len) 14 pos
      if pos = len then .tail (address (start+52)) t else .tail (address (start+27)) t
  tag : ∀ alu w, runSegment code alu 7 (start+27) w =
    .read 8 (alu.plus (w 11) 0) fun ptr =>
    .write 8 (alu.plus (w 11) 16) (alu.plus (w 14) 1) <|
    .read 1 (alu.plus (alu.plus ptr (w 14)) 0) fun b =>
      let t := readTag alu w ptr b
      if t 5 < t 12 then .tail (address (start+182)) t else .tail (address (start+34)) t
  mask : ∀ alu w, runSegment code alu 3 (start+182) w =
    let t := put (put w 5 (alu.mask (w 12) 248)) 6 (alu.plus 0 240)
    if t 5 ≠ t 6 then .tail (address (start+231)) t else .tail (address (start+185)) t
  checkUpper : ∀ w, runSegment code rv 1 (start+185) w =
    if w 17 = w 15 then .tail (address (start+52)) w else .tail (address (start+186)) w
  upper : ∀ alu w, runSegment code alu 7 (start+186) w =
    .write 8 (alu.plus (w 11) 16) (alu.plus (w 14) 2) (
    .read 1 (alu.plus (alu.plus (w 16) (w 17)) 0) fun b =>
      .tail (address (start+193)) (readUpper alu w b))
  word : ∀ alu w, runSegment code alu 2 (start+231) w =
    let t := put w 14 (alu.plus 0 255)
    if t 12 = t 14 then .tail (address (start+317)) t else .tail (address (start+233)) t
  cursor : ∀ alu w, runSegment code alu 2 (start+233) w =
    let t := put w 14 (alu.plus 0 248)
    if t 12 ≠ t 14 then .tail (address (start+361)) t else .tail (address (start+235)) t

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.BankOp.Age

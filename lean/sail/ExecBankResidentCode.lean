import ExecBankShadow

/-! The pushing arms have two inlined register paths.
  Their temporary registers differ, but they write the same span. -/
namespace RegScript.RV64.SailProof.BankOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {text : List Nat} {domain : Nat → Prop} {m : RAM} {s : Cpu} {v w : Registers}
  {start pc fuel pool id reg workspace width len p : Nat} {front : Bool}

def span (v : Registers) (m : RAM) (p len : Nat) :=
  storeLE (storeLE m 8 (base v+16) p) 8 (base v+24) len

theorem span.keep {k : Nat} (away : k < base v+16 ∨ base v+32 ≤ k) :
    span v m p len k = m k :=
  (store_outside _ _ _ _ _ (by omega)).trans (store_outside _ _ _ _ _ (by omega))

theorem span.fields (ptr : p < 2^64) (size : len < 2^64) :
    readLE (span v m p len) 8 (base v+16) = p ∧ readLE (span v m p len) 8 (base v+24) = len :=
  ⟨(read_same _ _ (fun k lo hi => store_outside _ _ _ _ k (by omega))).trans
    (read_store _ _ _ _ ptr), read_store _ _ _ _ size⟩

def workReg (front : Bool) := if front then 14 else 12
def widthReg (front : Bool) := if front then 15 else 14
def sizeReg (front : Bool) := if front then 12 else 15
def limitReg (front : Bool) := if front then 12 else 14

def cellBase (op : Alu) (front : Bool) (w : Registers) (ws : Nat) :=
  put (put (put w (workReg front) ws) (limitReg front) (op.plus 0 15)) 11 (op.plus ws 2047)

def cellData (op : Alu) (front : Bool) (w : Registers) (width : Nat) :=
  let t := put w (widthReg front) (op.signed 32 width)
  let t := put t 11 (op.mul (t (widthReg front)) (t 13))
  let t := put t 11 (op.left (t 11) 32)
  let t := put t 11 (op.right (t 11) 32)
  let t := put t 11 (op.plus (t (workReg front)) (t 11))
  let t := put t 11 (op.plus (t 11) 2047)
  put t 11 (op.plus (t 11) 2033)

def cellIndex (op : Alu) (front : Bool) (w : Registers) :=
  let t := put w 13 (op.left (w 13) 32)
  let t := put t 13 (op.right (t 13) 31)
  put t 13 (op.plus (t (workReg front)) (t 13))

structure ResidentCode (code : List Insn) (start : Nat) : Prop where
  shadow : ∀ (front : Bool) (op : Alu) w, runSegment code op 11 (start + if front then 137 else 115) w =
    .read 8 (op.plus (w 8) 1864) fun shadow =>
      let t := shadowIndex op 11 13 (workReg front) w shadow
      .read 2 (op.plus (t 13) 0) fun len =>
        .tail (address (start + if front then 399 else 297))
          (shadowValue op 11 (workReg front) (sizeReg front) t len)
  cell : ∀ (front : Bool) (op : Alu) w, runSegment code op 4 (start + if front then 261 else 168) w =
    .read 8 (op.plus (w 10) 0) fun ws =>
      let t := cellBase op front w ws
      if t 13 < t (limitReg front) then .tail (address (start + if front then 267 else 174)) t
      else .tail (address (start + if front then 265 else 172)) t
  value : ∀ (front : Bool) (op : Alu) w, runSegment code op 8 (start + if front then 267 else 174) w =
    .read 4 (op.plus (w 11) 2009) fun width =>
      .tail (address (start + if front then 385 else 282)) (cellData op front w width)
  length : ∀ (front : Bool) (op : Alu) w, runSegment code op 5 (start + if front then 385 else 282) w =
    let t := cellIndex op front w
    .read 2 (op.plus (t 13) 2016) fun len =>
      let u := put t (sizeReg front) len
      if u (widthReg front) ≥ u (sizeReg front) then
        .tail (address (start + if front then 399 else 297)) u
      else .tail (address (start + if front then 390 else 287)) u
  publish : ∀ (front : Bool) (op : Alu) w, runSegment code op 2 (start + if front then 399 else 297) w =
    .write 8 (op.plus (w 2) 16) (w 11)
      (.write 8 (op.plus (w 2) 24) (w (sizeReg front))
        (.tail (address (start + if front then 401 else 299)) w))

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.BankOp

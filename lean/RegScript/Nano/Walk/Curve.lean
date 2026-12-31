import RegScript.Nano.Walk.CurveState
import RegScript.Nano.Walk.Equal
import RegScript.Nano.Curve.Ports

namespace RegScript.NanoBase.WalkCurve
open OperandFrame ControlBranch

def fieldPins (t : Layout width m) (w : Nat) (bound : w≤66) : List (CandidateProbe.BytePins m) :=
  List.ofFn fun i : Fin (6*w) => fun j => (parameters t).pin ⟨8*i.val+j.val,by have := i.isLt;have := j.isLt;omega⟩

def save (t : Layout width m) (code : UlebSelect.BytePins m) (pc w : Nat) (bound : w≤66) : Body m :=
  let region := (parameters t).inside (Layout.slice 0 (by omega) : Layout (6*w*8) (6*66*8))
  (Layout.slice 0 (by omega) : Layout m m).load region
    (fun i => .pin (code (pc+i.val/8) ⟨i.val%8,by omega⟩)) (List.finRange _)

def load (t : Layout width m) (fee : Nat → Body m) (code : UlebSelect.BytePins m) (pc len : Nat) : Plan m :=
  .word (code (pc+1)) 66 fun w =>
    if w=0 then if len=3 then .word (code (pc+2)) 1 (fun id => .action (setMode t id)) else WalkValue.fail
    else if ok : w≤66 ∧ len=2+6*w then
      let raw := (List.range (6*w)).map fun j => code (pc+2+j)
      (.action (fee (VM.units (1+6*w) + 4*(VM.units w)^2)) : Plan m).seq
        ((.checked (CurvePorts.domain w raw .skip .reject) : Plan m).seq (.action ((save t code (pc+2) w ok.1).seq (setMode t (1+w)))))
    else WalkValue.fail

def operandPins (r : Layout Width m) (n : Nat) (fit : n≤520) : List (CandidateProbe.BytePins m) :=
  List.ofFn fun i : Fin n => fun j => r.pin ⟨11+8*i.val+j.val,by have := i.isLt;have := j.isLt;change _<4171;omega⟩

def boolean (r : Layout Width m) (v : Bool) : Body m :=
  r.link (Product.constant (BankProgram.encodeValue 520 (ReleaseWords.predicate v)))

def checkVerdict (st : Layout (StoreFrame.size bs cs) m) (row : Layout Width m)
    (dst : Nat) (v : Bool) : Plan m :=
  if h : dst < 14 then
    let reg := st.inside ((StoreFrame.store bs cs).register ⟨dst, by omega⟩)
    WalkEqual.finish reg row (fun _ => .skip)
  else if dst = 14 + v.toNat then .action .skip else WalkValue.fail

def compareVerdict (st : Layout (StoreFrame.size bs cs) m) (row : Layout Width m)
    (dst : Nat) (v : Bool) : Plan m :=
  (.action (boolean row v) : Plan m).seq (checkVerdict st row dst v)

def verify (st : Layout (StoreFrame.size bs cs) m) (t : Layout width m) (_short : 8≤bs)
    (fee : Nat → Body m) (dst : Nat) (sh : CurveSignature.Shape) (fields : List (CandidateProbe.BytePins m))
    (w cost : Nat) (bound : w≤66) : Plan m :=
  let pk := argument t 0
  let sig := argument t 1
  let msg := argument t 2
  .word (rowSize pk.pin) w fun p =>
    if p≠w then WalkValue.fail else .word (rowSize sig.pin) (2*w) fun s =>
    if s≠2*w then WalkValue.fail else .word (rowSize msg.pin) 32 fun mbytes =>
    if mbytes≠32 then WalkValue.fail else
      let verdict := pk.pin live
      (.action (fee cost) : Plan m).seq ((.checked (CurvePorts.signature sh fields
        (operandPins pk w (by omega)) (operandPins sig (2*w) (by omega)) (operandPins msg 32 (by decide))
        (.literal verdict true) (.literal verdict false)) : Plan m).seq
          (.branch verdict (compareVerdict st pk dst true) (compareVerdict st pk dst false)))

def selected (st : Layout (StoreFrame.size bs cs) m) (t : Layout width m) (short : 8≤bs)
    (fee : Nat → Body m) (dst : Nat) : Plan m :=
  .word (mode t).pin 67 fun id =>
    if h : id<2 then
      if id=0 then verify st t short fee dst (.named 0) [] 32 199 (by decide)
      else verify st t short fee dst (.named 1) [] 66 2999 (by decide)
    else if cap : id-1≤66 then
      let w := id-1
      let cost := (VM.schnorrParams (.explicit w [])).2
      verify st t short fee dst (.explicit w) (fieldPins t w cap) w cost cap
    else WalkValue.fail

def signature (st : Layout (StoreFrame.size bs cs) m) (t : Layout width m) (short : 8≤bs)
    (fee : Nat → Body m) (code : UlebSelect.BytePins m) (dst pc : Nat) : Plan m :=
  let read := fun i off next => Plan.word (code (pc+off)) 255 fun sel => WalkValue.source st (argument t i) short fee sel next
  read 0 2 (read 1 3 (read 2 4 (selected st t short fee dst)))

/-- The three captured operands occupy scratch rows. Reuse the key row
for the verdict comparison, leaving all registers and banks intact. -/
def plan (st : Layout (StoreFrame.size bs cs) m) (t : Layout width m) (short : 8≤bs)
    (fee : Nat → Body m) (code : UlebSelect.BytePins m) (next : UInt8 → Nat → Nat → Plan m)
    (h : UInt8) (pc len : Nat) : Plan m :=
  if h.toNat/16=11 then .word (code (pc+1)) 255 fun k =>
    if k=0x24 then
      if len=5 then signature st t short fee code (h.toNat%16) pc else WalkValue.fail
    else next h pc len
  else if h=85 then load t fee code pc len else next h pc len

end RegScript.NanoBase.WalkCurve

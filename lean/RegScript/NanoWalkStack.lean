import RegScript.NanoWalkValue

namespace RegScript.NanoBase.WalkStack
open OperandFrame ControlBranch
open WalkValue (fail withBank)

private def index (row : Layout Width m) (tag limit : Nat) (k : Nat → Plan m) : Plan m :=
  if 16≤tag ∧ tag<32 then k (tag-16)
  else if 32≤tag ∧ tag<48 then k 0
  else if tag=48 then .word (fun i : Fin 8 => row.pin ⟨11+i.val,by have := i.isLt; change _<4171; omega⟩) limit k
  else .word (rowSize row.pin) 8 (fun len => if len=8 then .word (WalkBank.wordPins row) limit k else fail)

private def stackAt (state : Layout (StoreFrame.size bs cs) m) (scratch : Layout Width m)
    (short : 8≤bs) (fee : Nat → Body m) (take : Bool) (dst age : Nat) : Plan m :=
  withBank state ⟨0,by omega⟩ fun b count =>
    if good : age<count ∧ age<cs then
      let row := state.inside (b.slots ⟨age,good.2⟩)
      let capture := WalkBank.move row scratch fee
      let publish := WalkValue.write state scratch (by omega) dst
      if take then
        let older := (((List.finRange cs).take count).drop (age+1)).map (fun i => state.inside (b.slots i))
        let roll := fun stride => (Plan.action (fee (age*VM.units stride))).seq
          ((Plan.action ((WalkBank.removeYoung row older).seq (WalkBank.setWord (state.inside b.count) (count-1)))).seq publish)
        capture.seq (.word (fun i => state.pin (b.width i)) 520 fun w =>
          .branch (state.pin b.variableWidth) (roll (w+2)) (roll w))
      else capture.seq publish
    else fail

/-- Transfers snapshot the source before a destructive stack update. A
stack destination reads bank zero's post-removal count, including when
ROLL removes a main-stack row and immediately pushes that same value. -/
def plan {bs cs : Nat} (state : Layout (StoreFrame.size bs cs) m) (scratch : Layout Width m)
    (short : 8≤bs) (bytes : UlebSelect.BytePins m) (fee : Nat → Body m)
    (dst op pc len : Nat) : Plan m :=
  let read := fun next => Plan.word (bytes (pc+2)) 255 fun tag => WalkValue.source state scratch short fee tag (next tag)
  match op with
  | 22 => if len=2 then withBank state ⟨0,by omega⟩ fun _ count =>
      (Plan.action (scratch.link (Product.constant (BankProgram.encodeValue 520 (ReleaseWords.word count))))).seq
        (WalkValue.write state scratch (by omega) dst) else fail
  | 23 | 24 => if len=3 then read (fun tag => index scratch tag (cs-1) (stackAt state scratch short fee (op=24) dst)) else fail
  | 25 => if len=3 then read fun _ => withBank state ⟨1,by omega⟩ fun b count =>
      WalkBank.push state b scratch count false fee else fail
  | 26 => if len=2 then withBank state ⟨1,by omega⟩ fun b count =>
      (WalkBank.pop state b scratch count false fee).seq (WalkValue.write state scratch (by omega) dst)
    else fail
  | _ => fail

def dispatch {bs cs : Nat} (state : Layout (StoreFrame.size bs cs) m) (scratch : Layout Width m)
    (short : 8≤bs) (bytes : UlebSelect.BytePins m) (fee : Nat → Body m) (next : UInt8 → Nat → Nat → Body m)
    (h : UInt8) (pc len : Nat) : Body m :=
  if h.toNat/16=11 then select (byteBits (bytes (pc+1))) 0 (fun k =>
    if 22≤k ∧ k≤26 then lower (plan state scratch short bytes fee (h.toNat%16) k pc len) else next h pc len)
  else next h pc len

end RegScript.NanoBase.WalkStack

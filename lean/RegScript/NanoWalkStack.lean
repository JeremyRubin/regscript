import RegScript.NanoWalkBank
import RegScript.NanoArithmeticCall

namespace RegScript.NanoBase.WalkStack
open OperandFrame ControlBranch

private def fail : Plan m := .action .reject

private def route (state : Layout n m) (k : α → Plan m) : Route n α → Plan m
  | .reject => fail
  | .send q => k q
  | .branch i yes no => .branch (state.pin i) (route state k yes) (route state k no)
  | .index _ p cap next => if cap=0 then fail else .word (fun i => state.pin (p i)) (cap-1) (fun v => route state k (next v))

private theorem route_eq (state : Layout n m) (k : α → Plan m) (r : Route n α) (f : Frame m) :
    eval (route state k r) f = (r.eval (state.get f)).bind (fun q => eval (k q) f) := by
  induction r with
  | reject => rfl
  | send q => rfl
  | branch i a b ha hb => cases h : f (state.pin i) <;> simp [route,eval,Route.eval,Layout.get,h,ha,hb]
  | index w p cap next ih =>
    cases cap with
    | zero => simp [route,Route.eval,fail,eval,run]
    | succ cap =>
      simp only [route,Nat.succ_ne_zero,if_false,Nat.add_one_sub_one,eval,Route.eval]
      let v := number (state.get f) p
      change (if v≤cap then eval _ f else none) = (if v<cap+1 then _ else none).bind _
      by_cases ok : v≤cap
      · rw [if_pos ok,if_pos (by omega),ih]; rfl
      · simp [ok,show ¬v<cap+1 by omega]

private def source (state : Layout (StoreFrame.size bs cs) m) (scratch : Layout Width m)
    (short : 8≤bs) (fee : Nat → Body m) (tag : Nat) (next : Plan m) :=
  let input := (ArithmeticCall.args bs cs short).left
  route state (fun q => (Plan.action (fee q.2.toNat)).seq
    ((Plan.action (state.load scratch q.1 (List.finRange _))).seq next)) (selector input tag)

private def withBank (state : Layout (StoreFrame.size bs cs) m) (id : Fin bs)
    (next : BankRegion (StoreFrame.size bs cs) cs → Nat → Plan m) : Plan m :=
  let b := StoreFrame.bank id cs
  .branch (state.pin b.present) (.word (state.inside b.count).pin cs (next b)) fail

private def write (state : Layout (StoreFrame.size bs cs) m) (scratch : Layout Width m) (short : 8≤bs) (dst : Nat) : Plan m :=
  if reg : dst<15 then .action (WalkBank.copy scratch (state.inside ((StoreFrame.store bs cs).register ⟨dst,reg⟩)))
  else if dst=15 then withBank state ⟨0,by omega⟩ fun b count =>
    WalkBank.push state b scratch count false (fun _ => .skip)
  else fail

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
      let publish := write state scratch short dst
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
  let read := fun next => Plan.word (bytes (pc+2)) 255 fun tag => source state scratch short fee tag (next tag)
  match op with
  | 22 => if len=2 then withBank state ⟨0,by omega⟩ fun _ count =>
      (Plan.action (scratch.link (Product.constant (BankProgram.encodeValue 520 (ReleaseWords.word count))))).seq
        (write state scratch short dst) else fail
  | 23 | 24 => if len=3 then read (fun tag => index scratch tag (cs-1) (stackAt state scratch short fee (op=24) dst)) else fail
  | 25 => if len=3 then read fun _ => withBank state ⟨1,by omega⟩ fun b count =>
      WalkBank.push state b scratch count false fee else fail
  | 26 => if len=2 then withBank state ⟨1,by omega⟩ fun b count =>
      (WalkBank.pop state b scratch count false fee).seq (write state scratch short dst)
    else fail
  | _ => fail

def dispatch {bs cs : Nat} (state : Layout (StoreFrame.size bs cs) m) (scratch : Layout Width m)
    (short : 8≤bs) (bytes : UlebSelect.BytePins m) (fee : Nat → Body m) (next : UInt8 → Nat → Nat → Body m)
    (h : UInt8) (pc len : Nat) : Body m :=
  if h.toNat/16=11 then select (byteBits (bytes (pc+1))) 0 (fun k =>
    if 22≤k ∧ k≤26 then lower (plan state scratch short bytes fee (h.toNat%16) k pc len) else next h pc len)
  else next h pc len

end RegScript.NanoBase.WalkStack

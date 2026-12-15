import RegScript.NanoControlBranch
import RegScript.NanoStoreFrame
import RegScript.ReleaseBankOps

namespace RegScript.NanoBase.WalkBank
open OperandFrame ControlBranch

private def fail : Plan m := .action .reject
private def copy (a b : Layout w m) := a.load b (fun i => .pin i) (List.finRange _)
private def setWord (p : Layout w m) (v : Nat) := p.link (Product.constant (fun i => v.testBit i.val))

/-- A pop from the newest end moves each remaining live row toward age
zero and clears its former last row. Those copies must run in order. -/
private def removeYoung (head : Layout Width m) : List (Layout Width m) → Body m
  | [] => head.link (Product.constant fun _ => false)
  | next::tail => (copy next head).seq (removeYoung next tail)

private def wordPins (r : Layout Width m) (i : Fin 64) : Fin m :=
  r.pin ⟨11+8*(7-i.val/8)+i.val%8,by have := i.isLt; change _<4171; omega⟩

/-- Ages are selected on the live machine. A register must contain
exactly eight bytes, including when its numeric value would fit in less. -/
private def readAge (state : Layout (StoreFrame.size bs cs) m) (bytes : UlebSelect.BytePins m)
    (start limit : Nat) (read : Nat → Plan m) : Plan m :=
  .word (bytes start) 255 fun mode =>
    if mode<64 then read mode
    else if mode=255 then .uleb (fun j => bytes (start+1+j)) (limit-(start+1)) (cs-1)
      (fun age w => if start+1+w=limit then read age else fail)
    else if reg : 192≤mode ∧ mode<207 then
      let r := state.inside ((StoreFrame.store bs cs).register ⟨mode-192,by omega⟩)
      .word (rowSize r.pin) 8 (fun len => if len=8 then .word (wordPins r) (cs-1) read else fail)
    else .branch (state.pin (StoreFrame.ordinalPresent bs cs))
      (.word (fun i => state.pin (StoreFrame.ordinal bs cs i)) 255 fun ord =>
        if mode<128 then read (mode-64+ord)
        else if mode<192 then if ord≤mode-128 then read (mode-128-ord) else fail
        else if 208≤mode ∧ mode<240 then read (mode-208+2*ord) else fail) fail

private def move (value dst : Layout Width m) (fee : Nat → Body m) : Plan m :=
  .branch (value.pin live) (.word (rowSize value.pin) 520 fun len =>
    .action ((fee (VM.units len)).seq (copy value dst))) fail

private def push (state : Layout (StoreFrame.size bs cs) m) (b : BankRegion (StoreFrame.size bs cs) cs)
    (src : Layout Width m) (count : Nat) (overwrite : Bool) (fee : Nat → Body m) : Plan m :=
  let countOut := state.inside b.count
  .word (rowSize src.pin) 520 fun len => .word (fun i => state.pin (b.width i)) 520 fun size =>
    if len>size then fail else
    let room := Plan.word (fun i => state.pin (b.capacity i)) cs fun capacity =>
      if capacity=0 ∨ count>capacity ∨ (!overwrite && count=capacity) then fail else
      let used := min (count+1) capacity
      let rows := ((List.finRange cs).take used).map (fun i => state.inside (b.slots i))
      .action ((fee (VM.units len)).seq ((OperandFrame.shift src rows).seq (setWord countOut used)))
    if len=size then room else .branch (state.pin b.variableWidth) room fail

private def pop (state : Layout (StoreFrame.size bs cs) m) (b : BankRegion (StoreFrame.size bs cs) cs)
    (dst : Layout Width m) (count : Nat) (oldest : Bool) (fee : Nat → Body m) : Plan m :=
  if inside : 0<count ∧ count≤cs then
    let last := state.inside (b.slots ⟨count-1,by omega⟩)
    let head := state.inside (b.slots ⟨0,by omega⟩)
    let tail := (((List.finRange cs).take count).drop 1).map (fun i => state.inside (b.slots i))
    let update := if oldest then last.link (Product.constant (fun _ => false)) else removeYoung head tail
    (move (if oldest then last else head) dst fee).seq (.action (update.seq (setWord (state.inside b.count) (count-1))))
  else fail

/-- Both compact and extended labels use one bank store. The enclosing
walker already charges instruction dispatch. COUNT has no value-copy fee. -/
def plan {bs cs : Nat} (state : Layout (StoreFrame.size bs cs) m) (bytes : UlebSelect.BytePins m)
    (fee : Nat → Body m) (header kind : UInt8) (pc width : Nat) : Plan m :=
  let dstId := header.toNat%16
  if dstOk : dstId<15 then
    let reg := state.inside ((StoreFrame.store bs cs).register ⟨dstId,dstOk⟩)
    let k := kind.toNat
    let short := k<160
    let operation := if short then (k-64)/16 else k-160
    let use := fun id =>
      if valid : id<bs then
        let b := StoreFrame.bank (⟨id,valid⟩ : Fin bs) cs
        .branch (state.pin b.present) (.word (state.inside b.count).pin cs fun count =>
          match operation with
          | 0 =>
            let start := if short then pc+2 else pc+3
            if start≥pc+width then fail else
            readAge state bytes start (pc+width) fun age =>
              if good : age<count ∧ age<cs then move (state.inside (b.slots ⟨age,good.2⟩)) reg fee else fail
          | 1 => push state b reg count true fee
          | 2 => push state b reg count false fee
          | 3 => pop state b reg count false fee
          | 4 => pop state b reg count true fee
          | 5 => .action (reg.link (Product.constant (BankProgram.encodeValue 520 (ReleaseWords.word count.toUInt32.toNat))))
          | _ => fail) fail
      else fail
    if k<64 ∨ 165<k then fail else if short then use (k%16) else
      if width<3 then fail else .word (bytes (pc+2)) (bs-1) use
  else fail

end RegScript.NanoBase.WalkBank

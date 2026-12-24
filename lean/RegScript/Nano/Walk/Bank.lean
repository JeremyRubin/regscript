import RegScript.Nano.Storage.CheckedLoad
import RegScript.Nano.Storage.StoreFrame
import RegScript.Nano.Bank.Cursor
import RegScript.Nano.Storage.LiveAges

namespace RegScript.NanoBase.WalkBank
open OperandFrame ControlBranch

private def fail : Plan m := .action .reject
def copy (a b : Layout w m) := a.load b (fun i => .pin i) (List.finRange _)
def setWord (p : Layout w m) (v : Nat) := p.link (Product.constant (fun i => v.testBit i.val))

/-- A pop from the newest end moves each remaining live row toward age
zero and clears its former last row. Those copies must run in order. -/
def removeYoung (head : Layout Width m) : List (Layout Width m) → Body m
  | [] => head.link (Product.constant fun _ => false)
  | next::tail => (copy next head).seq (removeYoung next tail)

/-- Newer rows move first. The last live position is explicitly cleared,
including the one-element case where the head is also the last row. -/
def popped (head : Layout Width m) : List (Layout Width m) → Frame m → Frame m
  | [], f => head.put f (fun _ => false)
  | next::tail, f => popped next tail (head.put f (next.get f))

theorem removeYoung_eq (head : Layout Width m) (rows : List (Layout Width m)) (f : Frame m)
    (apart : (head::rows).Pairwise before) :
    run (removeYoung head rows) f=some (popped head rows f) := by
  induction rows generalizing head f with
  | nil => rw [removeYoung,Layout.link_eq,Product.constant_eq];rfl
  | cons next tail ih =>
    obtain ⟨off,rest⟩ := List.pairwise_cons.mp apart
    rw [removeYoung,run,copy,Layout.load_all next head (before_symm _ _ (off next (by simp))),
      Option.bind_some,ih next _ rest];rfl

def finalRow (head : Layout Width m) : List (Layout Width m) → Layout Width m
  | [] => head
  | n::tail => finalRow n tail

theorem vacated (head : Layout Width m) (rows : List (Layout Width m)) (f : Frame m) :
    (finalRow head rows).get (popped head rows f)=fun _ => false := by
  induction rows generalizing head f with
  | nil => exact head.get_put ..
  | cons next tail ih => exact ih next _

def wordPins (r : Layout Width m) (i : Fin 64) : Fin m :=
  r.pin ⟨11+8*(7-i.val/8)+i.val%8,by have := i.isLt; change _<4171; omega⟩

/-- Ages are selected on the live machine. A register must contain
exactly eight bytes, including when its numeric value would fit in less. -/
def readAge (state : Layout (StoreFrame.size bs cs) m) (bytes : UlebSelect.BytePins m)
    (start limit : Nat) (read : Nat → Plan m) : Plan m :=
  .word (bytes start) 255 fun mode =>
    if mode<64 then read mode
    else if 240≤mode ∧ mode≤247 then
      if start+2=limit then .word (bytes (start+1)) 255 fun hi => read (64+(mode-240)+8*hi)
      else fail
    else if mode=248 then
      .uleb (fun j => bytes (start+1+j)) (limit-(start+1)) 510 fun selector first =>
        let second := start+1+first
        .uleb (fun j => bytes (second+j)) (limit-second) (2^32-1) fun arg width =>
          if second+width=limit then cursor state selector arg read else fail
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

def move (value dst : Layout Width m) (fee : Nat → Body m) : Plan m :=
  .branch (value.pin live) (.word (rowSize value.pin) 520 fun len =>
    .action ((fee (VM.units len)).seq (copy value dst))) fail

/-- Occupancy is owned by the bank. An inserted register supplies its
bytes even if its private live pin was clear on entry. -/
def insert (src head : Layout Width m) (tail : List (Layout Width m)) : Body m :=
  (OperandFrame.shift src (head::tail)).seq (.literal (head.pin live) true)

theorem insert_eq (src head : Layout Width m) (tail : List (Layout Width m)) (f : Frame m)
    (apart : (src::head::tail).Pairwise before) :
    run (insert src head tail) f = some (fun j => if j=head.pin live then true else
      OperandFrame.shifted src (head::tail) f j) := by
  change (run (OperandFrame.shift src (head::tail)) f).bind (run (.literal (head.pin live) true))=_
  rw [OperandFrame.shift_eq src (head::tail) f apart];rfl

/-- The oldest destination is written first, so a live row can still
supply its successor when the source and destination bank are the same. -/
def shiftRows (src : Layout Width m) : List (Layout Width m) → Plan m
  | [] => .action .skip
  | head::tail => (shiftRows head tail).seq (src.loadPlan head (fun i => .pin i))

theorem shiftRows_eq (src : Layout Width m) (rows : List (Layout Width m)) (f : Frame m) :
    eval (shiftRows src rows) f = run (OperandFrame.shift src rows) f := by
  induction rows generalizing src f with
  | nil => rfl
  | cons head tail ih =>
    change (eval (shiftRows head tail) f).bind _ = (run (OperandFrame.shift head tail) f).bind _
    rw [ih]
    apply congrArg (Option.bind _)
    funext g
    exact Layout.eval_loadPlan src head _ g

def insertPlan (src head : Layout Width m) (tail : List (Layout Width m)) : Plan m :=
  (shiftRows src (head::tail)).seq (.action (.literal (head.pin live) true))

theorem insertPlan_eq (src head : Layout Width m) (tail : List (Layout Width m)) (f : Frame m) :
    eval (insertPlan src head tail) f = run (insert src head tail) f := by
  change (eval (shiftRows src _) f).bind _ = (run (OperandFrame.shift src _) f).bind _
  rw [shiftRows_eq]
  rfl

def storePush (state : Layout (StoreFrame.size bs cs) m) (b : BankRegion (StoreFrame.size bs cs) cs)
    (src : Layout Width m) (used len : Nat) (fee : Nat → Body m) : Plan m :=
  let rows := (liveAges cs used).map (fun i => state.inside (b.slots i))
  match rows with
  | [] => fail
  | head::tail => (Plan.action (fee (VM.units len))).seq ((insertPlan src head tail).seq (.action (setWord (state.inside b.count) used)))

def roomFor (state : Layout (StoreFrame.size bs cs) m) (b : BankRegion (StoreFrame.size bs cs) cs)
    (src : Layout Width m) (count len : Nat) (overwrite : Bool) (fee : Nat → Body m) : Plan m :=
  .word (fun i => state.pin (b.capacity i)) cs fun cap =>
    if cap=0 ∨ count>cap ∨ (!overwrite && count=cap) then fail
    else storePush state b src (min (count+1) cap) len fee

def push (state : Layout (StoreFrame.size bs cs) m) (b : BankRegion (StoreFrame.size bs cs) cs)
    (src : Layout Width m) (count : Nat) (overwrite : Bool) (fee : Nat → Body m) : Plan m :=
  .word (rowSize src.pin) 520 fun len => .word (fun i => state.pin (b.width i)) 520 fun size =>
    if len>size then fail else
    let room := roomFor state b src count len overwrite fee
    if len=size then room else .branch (state.pin b.variableWidth) room fail

def pop (state : Layout (StoreFrame.size bs cs) m) (b : BankRegion (StoreFrame.size bs cs) cs)
    (dst : Layout Width m) (count : Nat) (oldest : Bool) (fee : Nat → Body m) : Plan m :=
  if inside : 0<count ∧ count≤cs then
    let last := state.inside (b.slots ⟨count-1,by omega⟩)
    let head := state.inside (b.slots ⟨0,by omega⟩)
    let tail := ((liveAges cs count).drop 1).map (fun i => state.inside (b.slots i))
    let update := if oldest then last.link (Product.constant (fun _ => false)) else removeYoung head tail
    (move (if oldest then last else head) dst fee).seq (.action (update.seq (setWord (state.inside b.count) (count-1))))
  else fail

def read (state : Layout (StoreFrame.size bs cs) m) (b : BankRegion (StoreFrame.size bs cs) cs)
    (reg : Layout Width m) (count age : Nat) (fee : Nat → Body m) : Plan m :=
  if good : age<count ∧ age<cs then move (state.inside (b.slots ⟨age,good.2⟩)) reg fee else fail

/-- Check the actual value width before publishing a row. -/
def withWidth (length : Fin 10 → Fin m) (width : Fin 10 → Fin m) (varPin : Fin m)
    (next : Nat → Plan m) : Plan m :=
  .word length 520 fun len => .word width 520 fun size =>
    if len>size then fail else if len=size then next len else .branch varPin (next len) fail

def putRow (reg slot : Layout Width m) : Plan m :=
  reg.loadPlan slot (fun i => if i=live then .literal true else .pin i)

/-- A checked update only copies the selected register into one live row. -/
def replaceAt (state : Layout (StoreFrame.size bs cs) m) (b : BankRegion (StoreFrame.size bs cs) cs)
    (reg : Layout Width m) (count age : Nat) (fee : Nat → Body m) : Plan m :=
  if good : age<count ∧ age<cs then
    let slot := state.inside (b.slots ⟨age,good.2⟩)
    withWidth (rowSize reg.pin) (fun i => state.pin (b.width i)) (state.pin b.variableWidth) fun len =>
      (Plan.action (fee (VM.units len))).seq (putRow reg slot)
  else fail

def indexed (state : Layout (StoreFrame.size bs cs) m) (bytes : UlebSelect.BytePins m)
    (pc width : Nat) (short : Bool) (next : Nat → Plan m) : Plan m :=
  let start := if short then pc+2 else pc+3
  if start≥pc+width then fail else readAge state bytes start (pc+width) next

/-- The store indexes rows by age. Prepending an oldest value fills
the first unused age without shifting any existing rows. -/
def pushFront (state : Layout (StoreFrame.size bs cs) m) (b : BankRegion (StoreFrame.size bs cs) cs)
    (reg : Layout Width m) (count : Nat) (fee : Nat → Body m) : Plan m :=
  if room : count < cs then
    .word (fun i => state.pin (b.capacity i)) cs fun cap =>
      if count < cap then
        withWidth (rowSize reg.pin) (fun i => state.pin (b.width i)) (state.pin b.variableWidth) fun len =>
          (Plan.action (fee (VM.units len))).seq
            ((insertPlan reg (state.inside (b.slots ⟨count,room⟩)) []).seq
              (.action (setWord (state.inside b.count) (count+1))))
      else fail
  else fail

/-- Named operations share the installed bank and its live count. -/
def operation (state : Layout (StoreFrame.size bs cs) m) (bytes : UlebSelect.BytePins m) (fee : Nat → Body m)
    (b : BankRegion (StoreFrame.size bs cs) cs) (reg : Layout Width m) (op pc width count : Nat) (short : Bool) : Plan m :=
  match op with
  | 0 => indexed state bytes pc width short fun age => read state b reg count age fee
  | 6 => indexed state bytes pc width short fun age => replaceAt state b reg count age fee
  | 1 => push state b reg count true fee
  | 2 => push state b reg count false fee
  | 7 => pushFront state b reg count fee
  | 3 => pop state b reg count false fee
  | 4 => pop state b reg count true fee
  | 5 => .action (reg.link (Product.constant (BankProgram.encodeValue 520 (ReleaseWords.word count.toUInt32.toNat))))
  | _ => fail

def use (state : Layout (StoreFrame.size bs cs) m) (bytes : UlebSelect.BytePins m) (fee : Nat → Body m)
    (reg : Layout Width m) (op pc width : Nat) (short : Bool) (id : Nat) : Plan m :=
  if valid : id<bs then
    let b := StoreFrame.bank (⟨id,valid⟩ : Fin bs) cs
    .branch (state.pin b.present) (.word (state.inside b.count).pin cs fun count =>
      operation state bytes fee b reg op pc width count short) fail
  else fail

def front (kind id : Nat) := kind == 0xa2 && (id &&& 64) != 0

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
    let selected := use state bytes fee reg operation pc width short
    if k<64 ∨ 166<k then fail else if short then selected (k%16) else
      if width<3 then fail else .word (bytes (pc+2)) (if k=162 then 255 else bs-1) fun id =>
        if front k id then use state bytes fee reg 7 pc width false (id &&& 0xbf)
        else selected id
  else fail

end RegScript.NanoBase.WalkBank

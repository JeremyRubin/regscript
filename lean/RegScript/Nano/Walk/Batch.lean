import RegScript.Nano.Segments.LiteralRow
import RegScript.Nano.Batch.Registers
import RegScript.Nano.Bank.Cursor
import RegScript.Nano.Control.LoopOrdinal
import RegScript.Nano.Batch.Frame
import RegScript.Nano.Circuit.Wiring

namespace RegScript.NanoBase.WalkBatch
open ControlBranch OperandFrame

set_option maxRecDepth 4096

structure Locations (n m size : Nat) where
  source : Layout n m
  bytes : UlebSelect.BytePins n
  arity : Fin 255 → Fin 32 → Fin m
  returns : Fin 255 → Fin 32 → Fin m
  counts : Fin 64 → Fin 32 → Fin m
  state : Layout size m

abbrev Ports (n m bs cs : Nat) := Locations n m (StoreFrame.size bs cs)

def getByte (p : Ports n m bs cs) (atByte : Nat) (i : Fin 8) := p.source.pin (p.bytes atByte i)
def reg (p : Ports n m bs cs) (i : Fin 15) := p.state.inside ((StoreFrame.store bs cs).register i)
def stop : Plan m := .action .reject
def pass : Plan m := .action .skip
abbrev Fee (m : Nat) := Nat → Nat → Body m
abbrev Invoke (m : Nat) := Nat → Plan m

/-- Cursor declarations are concatenated in bank order. The admitted
selector lies in a declared interval before any private row is read. -/
def chooseBank (counts : Fin 64 → Fin 32 → Fin m) (found : Nat → Plan m) :
    Nat → Nat → Nat → Plan m
  | 0, _, _ => stop
  | fuel+1, bank, idx =>
    if h : bank<64 then .word (counts ⟨bank,h⟩) 255 fun size =>
      if idx<size then found bank else chooseBank counts found fuel (bank+1) (idx-size)
    else stop

def literal (p : Ports n m bs cs) (fee : Fee m) (dst : Fin 15) (start len : Nat) : Plan m :=
  (Plan.action (fee (1+(len+7)/8) 0)).seq
    (.action (p.source.load (reg p dst) (LiteralRow.pins p.bytes start len) (List.finRange _)))

def copyValue (p : Ports n m bs cs) (fee : Fee m) (dst : Fin 15) (id age : Nat) : Plan m :=
  if a : age<cs then
    if b : id<bs then
      let bank := StoreFrame.bank (⟨id,b⟩ : Fin bs) cs
      let row := p.state.inside (bank.slots ⟨age,a⟩)
      .branch (p.state.pin bank.present) (.branch (row.pin live)
        (.word (rowSize row.pin) 520 fun len =>
          (Plan.action (fee (1+(len+7)/8) 0)).seq
            (.action (row.load (reg p dst) (fun i => .pin i) (List.finRange _)))) stop) stop
    else stop
  else stop

def bankArg (p : Ports n m bs cs) (fee : Fee m) (dst : Fin 15) (sel value : Nat) : Plan m :=
  chooseBank p.counts (fun id => WalkBank.cursor p.state sel value (copyValue p fee dst id)) 64 0 ((sel-1)/2)

def argument (p : Ports n m bs cs) (fee : Fee m) (dst : Fin 15) (off endPos : Nat)
    (next : Nat → Plan m) : Plan m :=
  .uleb (fun j => getByte p (off+j)) (endPos-off) 510 fun sel w =>
    .uleb (fun j => getByte p (off+w+j)) (endPos-(off+w)) (2^32-1) fun value u =>
      let start := off+w+u
      if sel=0 then
        if value≤520 ∧ start+value≤endPos then (literal p fee dst start value).seq (next (start+value)) else stop
      else (bankArg p fee dst sel value).seq (next start)

def arguments (p : Ports n m bs cs) (fee : Fee m) (endPos : Nat) (next : Nat → Plan m) :
    Nat → Nat → Nat → Plan m
  | 0, _, off => next off
  | count+1, dest, off =>
    if h : dest<15 then
      argument p fee ⟨dest,h⟩ off endPos (arguments p fee endPos next count (dest+1))
    else stop

def mask (p : Ports n m bs cs) (id : Fin 255) (i : Fin 15) : Fin m :=
  p.returns id ⟨i.val,by omega⟩

def direct (p : Ports n m bs cs) (fee : Fee m) (call : Invoke m) (save : Bool) (off endPos : Nat) : Plan m :=
  .word (getByte p off) 254 fun id =>
    if h : id<255 then
      let index := (⟨id,h⟩ : Fin 255)
      let work := Plan.word (p.arity index) 15 fun count =>
        arguments p fee endPos (fun after => if after=endPos then call id else stop) count 0 (off+1)
      if save then restore (reg p) (mask p index) work else work
    else stop

/-- The continuation owns the next byte offset. A nested call needs
no visit counter and cannot overwrite its caller's position. -/
def records (p : Ports n m bs cs) (fee : Fee m) (call : Invoke m) (endPos : Nat) :
    Nat → Nat → Plan m
  | 0, _ => stop
  | fuel+1, off =>
    .word (getByte p off) 255 fun id =>
      if id=255 then (if off+1=endPos then pass else stop) else
      if h : id<255 then
        .word (p.arity ⟨id,h⟩) 15 fun count =>
          (Plan.action (fee 1 1)).seq (arguments p fee endPos
            (fun after => (call id).seq (records p fee call endPos fuel after)) count 0 (off+1))
      else stop

def plan (p : Ports n m bs cs) (fee : Fee m) (h : UInt8) (pc width : Nat) (call : Invoke m) : Plan m :=
  if h=93 then records p fee call (pc+width) (width-1) (pc+1)
  else direct p fee call (h==94) (pc+1) (pc+width)

end RegScript.NanoBase.WalkBatch

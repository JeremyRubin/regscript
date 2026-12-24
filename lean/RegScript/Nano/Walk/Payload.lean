import RegScript.ReleaseConstant
import RegScript.Nano.Segments.LiteralRow
import RegScript.Nano.Walk.Value

set_option maxRecDepth 4096

namespace RegScript.NanoBase.WalkPayload
open OperandFrame CandidateProbe ControlBranch

/-- The code and witness share the authenticated read-only frame. The
byte readers use absolute offsets into their respective buffers. -/
structure Locations (n m storeWidth rowWidth : Nat) where
  source : Layout n m
  code : UlebSelect.BytePins n
  stream : UlebSelect.BytePins n
  length : Nat
  cursor : Layout 64 m
  store : Layout storeWidth m
  scratch : Layout rowWidth m
  fee : Fee m

abbrev Ports (n m banks cells : Nat) := Locations n m (StoreFrame.size banks cells) Width

private def setWord (out : Layout w m) (value : Nat) : Body m :=
  out.link (Product.constant (fun i => value.testBit i.val))

/-- Ordinary destinations receive the row directly. The stack snapshots
the payload before shifting bank zero. -/
def putRow (p : Ports n m bs cs) (stack : 0<bs) (dst : Fin 16) (value : RowSource n) : Plan m :=
  let copy (out : Layout Width m) := p.source.loadPlan out value
  if h : dst.val<15 then copy (p.store.inside ((StoreFrame.store bs cs).register ⟨dst.val,h⟩))
  else (copy p.scratch).seq (WalkValue.write p.store p.scratch stack dst.val)

theorem put_register (p : Ports n m bs cs) (stack : 0<bs) (dst : Fin 16) (h : dst.val<15)
    (value : RowSource n) (f : Frame m) (off : before p.source (p.store.inside ((StoreFrame.store bs cs).register ⟨dst.val,h⟩))) :
    let r := p.store.inside ((StoreFrame.store bs cs).register ⟨dst.val,h⟩)
    eval (putRow p stack dst value) f = some (r.put f (fun i => (value i).read (p.source.get f))) := by
  simp only [putRow,dif_pos h,Layout.eval_loadPlan]
  exact Layout.load_all p.source _ off value f

private def byteAt (p : Ports n m bs cs) (wire : UlebSelect.BytePins n) (pc : Nat) :=
  fun i => p.source.pin (wire pc i)

private def seek (p : Ports n m bs cs) (k : Nat → Plan m) : Plan m := .word p.cursor.pin p.length k

private def bytes (p : Ports n m bs cs) (stack : 0<bs) (dst : Fin 16)
    (pos start count : Nat) (charge : Bool) : Plan m :=
  if pos+start+count≤p.length then
    let copy := putRow p stack dst (LiteralRow.pins p.stream (pos+start) count)
    let advance := (Plan.action (setWord p.cursor (pos+start+count))).seq copy
    if charge then (p.fee.plan (VM.units count)).seq advance else advance
  else WalkValue.fail

/-- READ consumes an exact single-byte nonzero width. CONST consumes the
entire instruction payload, whereas ARG advances the witness cursor past
both the canonical CompactSize and its payload. -/
def read (p : Ports n m bs cs) (stack : 0<bs) (dst : Fin 16) (pc len : Nat) : Plan m :=
  if len=2 then
    .word (byteAt p p.code (pc+1)) (min 255 p.length)
      (fun count => if count=0 then WalkValue.fail else seek p (fun pos => bytes p stack dst pos 0 count false))
  else WalkValue.fail

def inline (p : Ports n m bs cs) (stack : 0<bs) (dst : Fin 16) (pc len : Nat) : Plan m :=
  if len<2 then WalkValue.fail else
    .compact (fun j => byteAt p p.code (pc+1+j)) (len-1) (min 520 (len-2))
      (fun count used => if 1+used+count=len then
        (p.fee.plan (VM.units count)).seq (putRow p stack dst (LiteralRow.pins p.code (pc+1+used) count))
        else WalkValue.fail) (fun _ => WalkValue.fail)

/-- The only executable escapes have a one-byte canonical ID.
Larger IDs terminate the scan before dispatch. -/
def constantPlan (p : Ports n m bs cs) (stack : 0<bs) (dst : Fin 16) (pc len : Nat) : Plan m :=
  if len<2 then WalkValue.fail else
  .word (byteAt p p.code (pc+1)) 255 fun first =>
    if first=255 then
      if len=3 then .word (byteAt p p.code (pc+2)) ReleaseConstantFields.lastID fun id =>
        match ReleaseMachine.specialStrings[id]? with
        | some value => (p.fee.plan 4).seq (putRow p stack dst (OperandFrame.constant value))
        | none => WalkValue.fail
      else WalkValue.fail
    else inline p stack dst pc len

def argument (p : Ports n m bs cs) (stack : 0<bs) (dst : Fin 16) (len : Nat) : Plan m :=
  if len=2 then seek p fun pos =>
    .compact (fun j => byteAt p p.stream (pos+j)) (p.length-pos) (min 520 (p.length-pos))
      (fun count used => bytes p stack dst pos used count true) (fun _ => WalkValue.fail)
  else WalkValue.fail

/-- READ_U32 and READ_COMPACT return an eight-byte big-endian word.
The encoded input bytes are little-endian. -/
def littleWord (wire : UlebSelect.BytePins n) (pc width : Nat) (j : Fin Width) : Source n :=
  let byte := (j.val-11)/8
  if 11≤j.val ∧ byte<8 ∧ 7-byte<width then
    .pin (wire (pc+(7-byte)) ⟨(j.val-11)%8,by omega⟩)
  else constant (ReleaseWords.word 0) j

def word (p : Ports n m bs cs) (stack : 0<bs) (dst : Fin 16)
    (pos headerSize width ticks : Nat) : Plan m :=
  if pos+headerSize+width≤p.length then
    (p.fee.plan ticks).seq ((Plan.action (setWord p.cursor (pos+headerSize+width))).seq
      (putRow p stack dst (littleWord p.stream (pos+headerSize) width)))
  else WalkValue.fail

def readWord (p : Ports n m bs cs) (stack : 0<bs) (dst : Fin 16) (compact : Bool) (len : Nat) : Plan m :=
  if len=2 then seek p fun pos =>
    if compact then
      .compact (fun j => byteAt p p.stream (pos+j)) (p.length-pos) 252
        (fun _ _ => word p stack dst pos 0 1 1)
        (fun used => word p stack dst pos 1 (used-1) (if used=9 then 2 else 1))
    else word p stack dst pos 0 4 1
  else WalkValue.fail

def plan (p : Ports n m bs cs) (stack : 0<bs) (next : UInt8 → Nat → Nat → Plan m)
    (head : UInt8) (pc len : Nat) : Plan m :=
  let dst : Fin 16 := ⟨head.toNat%16,Nat.mod_lt _ (by decide)⟩
  match head.toNat/16 with
  | 0 => read p stack dst pc len
  | 2 => constantPlan p stack dst pc len
  | 5 => if head=90 ∨ head=91 then
      if len=2 then .action .skip else WalkValue.fail
    else next head pc len
  | 11 => .word (byteAt p p.code (pc+1)) 255 fun
    | 1 => argument p stack dst len
    | 42 => readWord p stack dst false len
    | 43 => readWord p stack dst true len
    | _ => next head pc len
  | _ => next head pc len

def dispatch (p : Ports n m bs cs) (stack : 0<bs) (next : UInt8 → Nat → Nat → Body m)
    (head : UInt8) (pc len : Nat) : Body m :=
  lower (plan p stack (fun h off w => .action (next h off w)) head pc len)

end RegScript.NanoBase.WalkPayload

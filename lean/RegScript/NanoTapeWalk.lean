import RegScript.NanoControlBranch
import RegScript.NanoRecordTape

namespace RegScript.NanoBase.TapeWalk
open ControlBranch ReleaseControl

/-- Raw decoder state, shared with the opcode machine. Both main and
definition geometry have already been computed from the retained program.
Position and end are absolute. Origin is used for SIGSITE-relative offsets. -/
structure Pins (n m : Nat) where
  main : Layout (ProgramFrame.size n) m
  definition : Layout (ProgramFrame.size n) m
  bytes : Nat → Fin 8 → Fin m
  zero : Fin m
  position : Layout 32 m
  endPos : Layout 32 m
  origin : Layout 32 m
  ordinalPresent : Fin m
  ordinal : Layout 64 m
  loopIndex : Fin RoutineDepth.repeatLimit → Layout 8 m
  condition : Fin m
  streamPosition : Layout 64 m
  streamLength : Nat
  routineStart : Fin 255 → Fin 32 → Fin m
  routineLength : Fin 255 → Fin 32 → Fin m

/-- Every leaf is a fixed program on the same physical machine.
The branch-load arm reads the source byte at the given physical offset
and either rejects or leaves its canonical truth value on condition. -/
structure Handlers (m : Nat) where
  ordinary : UInt8 → Nat → Nat → Body m
  bank : UInt8 → UInt8 → Nat → Nat → Body m
  batch : Nat → Nat → (Nat → Nat → Plan m) → Plan m

structure Arms (m : Nat) extends Handlers m where
  dispatch : Body m
  repeatDebit : Nat → Body m
  loadCondition : Nat → Body m

private def skip : Plan m := .action .skip
private def reject : Plan m := .action .reject

private def setWord (p : Layout w m) (v : Nat) := p.link (Product.constant (fun i => v.testBit i.val))

private inductive Ordinal (m : Nat) where
  | constant (v : Nat) | index (slot : Layout 8 m)

private def top (dst : Layout 64 m) : List (Ordinal m) → Body m
  | [] => setWord dst 0
  | .constant v :: _ => setWord dst v
  | .index slot :: _ =>
    slot.load dst (fun i => if h : i.val<8 then .pin ⟨i.val,h⟩ else .literal false) (List.finRange 64)

private def seek (p : Pins n m) (origin pc len : Nat) (ords : List (Ordinal m)) : Plan m :=
  .action ((setWord p.origin origin).seq ((setWord p.position pc).seq ((setWord p.endPos (pc+len)).seq
    ((.literal p.ordinalPresent (!ords.isEmpty) : Body m).seq (top p.ordinal ords)))))

private def carry : List (Fin 8) → Body 8
  | [] => .skip
  | i::is => .branch i ((.literal i false : Body 8).seq (carry is)) (.literal i true)

private def bump (dst : Layout 8 m) := dst.link (carry (List.finRange 8))

private def series (xs : List (Plan m)) : Plan m := xs.foldr Plan.seq skip

private abbrev Call m := List (Ordinal m) → Nat → Nat → Plan m
private abbrev Range m := Nat → Nat → Nat → List (Ordinal m) → Nat → Plan m

private def idPins (p : Pins n m) (pc width : Nat) (i : Fin 35) :=
  if i.val/7<width-2 then p.bytes (pc+2+i.val/7) ⟨i.val%7,by omega⟩ else p.zero

private def atom (p : Pins n m) (a : Arms m) (defs : Bool) (call : Call m)
    (pc width : Nat) (ords : List (Ordinal m)) (ifs : Nat) : Plan m :=
  .word (p.bytes pc) 255 fun header =>
    if header/16=11 then .word (p.bytes (pc+1)) 255 fun kind =>
      if kind=62 then if defs then reject else a.batch pc width (fun id ord => call (.constant ord::ords) ifs id)
      else if kind=63 then if defs then reject else .word (idPins p pc width) 254 (call ords ifs)
      else if 64≤kind ∧ kind≤165 then .action (a.bank header.toUInt8 kind.toUInt8 pc width)
      else .action (a.ordinary header.toUInt8 pc width)
    else .action (a.ordinary header.toUInt8 pc width)

private def one (p : Pins n m) (a : Arms m) (defs : Bool) (call : Call m) (prev : Range m)
    (origin pc len : Nat) (ords : List (Ordinal m)) (ifs : Nat) : Plan m :=
  let table := if defs then p.definition else p.main
  let field (i : Fin 4) := ProgramFrame.fieldPins n pc len ords.length table i
  (seek p origin pc len ords).seq ((.word (field 0) 4 fun
    | 2 => .word (field 1) len fun width =>
      if width=0 then reject else series [.action a.dispatch,atom p a defs call pc width ords ifs,
        prev origin (pc+width) (len-width) ords ifs]
    | 3 =>
      if room : ords.length<RoutineDepth.repeatLimit then
        if len<3 then reject else
        .word (field 1) (len-3) fun size =>
          if size=0 then reject else
          let slot := p.loopIndex ⟨ords.length,room⟩
          let iteration := (prev origin (pc+3) size (.index slot::ords) ifs).seq (.action (bump slot))
          series [.action a.dispatch,.action (a.repeatDebit ((size+7)/8)),.action (setWord slot 0),
            .counted (p.bytes (pc+1)) iteration,prev origin (pc+3+size) (len-3-size) ords ifs]
      else reject
    | 4 =>
      if ifs≥RoutineDepth.conditionalLimit then reject else
      .word (field 1) len fun h => if h=0 then reject else
      .word (field 2) (len-h) fun yes => .word (field 3) (len-h-yes) fun no =>
        series [.action a.dispatch,.action (a.loadCondition (pc+2)),
          .branch p.condition (prev origin (pc+h) yes ords (ifs+1)) (prev origin (pc+h+yes) no ords (ifs+1)),
          prev origin (pc+h+yes+no) (len-h-yes-no) ords ifs]
    | _ => reject))

private def range (p : Pins n m) (a : Arms m) (defs : Bool) (call : Call m) : Nat → Range m
  | 0 => fun origin pc len ords _ => if len=0 then seek p origin pc 0 ords else reject
  | fuel+1 => fun origin pc len ords ifs =>
    if pc+len>n then reject else if len=0 then seek p origin pc 0 ords
    else one p a defs call (range p a defs call fuel) origin pc len ords ifs

private def invoke (p : Pins n m) (a : Arms m) (ords : List (Ordinal m)) (ifs id : Nat) : Plan m :=
  if bound : id<255 then
    let index := (⟨id,bound⟩ : Fin 255)
    .word (p.routineStart index) n fun pc => .word (p.routineLength index) (n-pc) fun len =>
      (Plan.action (ProgramFrame.checkDepth n pc len ⟨ords.length,ifs⟩ p.definition)).seq
        (range p a true (fun _ _ _ => reject) len pc pc len ords ifs)
  else reject

/-- Main's marker short-circuits before any charge or stream check.
Otherwise every ordinary termination requires the physical cursor to equal the witness stream length.
Routine definitions run through their own previously validated tape and
cannot call another routine or execute BATCH. -/
def plan (p : Pins n m) (a : Arms m) (start len : Fin 32 → Fin m) : Plan m :=
  .branch (p.main.pin (ProgramFrame.stopPin n)) skip
    (.word start n fun pc => .word len (n-pc) fun size =>
      (range p a false (invoke p a) size pc pc size [] 0).seq (.word p.streamPosition.pin p.streamLength fun pos => if pos=p.streamLength then skip else reject))

def body (p : Pins n m) (a : Arms m) (start len : Fin 32 → Fin m) :=
  lower (plan p a start len)

theorem body_eq (p : Pins n m) (a : Arms m) (start len : Fin 32 → Fin m) (f : Frame m) :
    run (body p a start len) f = eval (plan p a start len) f := correct ..

end RegScript.NanoBase.TapeWalk

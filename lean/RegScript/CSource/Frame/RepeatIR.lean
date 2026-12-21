import RegScript.CSource.Clang.Verifier
import RegScript.Verifier.Source.Walk
import RegScript.CWalkResume

namespace RegScript.CSource.FrameRepeat
open Native.Execute.FrameEnd (FrameWords)

structure Input where
  pos : UInt64
  last : UInt8
  length : UInt8
  scan : Bool

/-- The active slot may be uninitialized, especially during a scan. -/
structure Cells where
  limit : UInt64
  ordinal : UInt8
  inLoop : Bool
  slot : Option UInt8

namespace IR
open RestrictedC.Verifier (Expr Stmt Program)

private structure State where
  cells : Cells
  stop : Option UInt32 := none
  frame : Option FrameWords := none

private def literal : Expr → Option UInt8
  | .num 0 "int" | .no => some 0
  | .num 1 "int" | .yes => some 1
  | _ => none

private def byte (a : Input) (s : State) : Expr → Option UInt8
  | .load (.param "length" "uint8_t") => some a.length
  | .load (.param "last_ordinal" "uint8_t") => some a.last
  | .load (.arrow "ordinal" "uint8_t" (.load (.param "m" "Machine *"))) => some s.cells.ordinal
  | .convert .integral "uint8_t" x => literal x
  | _ => none

private def size (a : Input) (s : State) : Expr → Option UInt64
  | .load (.arrow "pos" "size_t" (.load (.param "r" "Reader *"))) => some a.pos
  | .load (.dot "len" "size_t" (.arrow "bytes" "RsSpan" (.load (.param "r" "Reader *")))) =>
    some s.cells.limit
  | .convert .integral "size_t" (.load (.var "end" "uint32_t")) => s.stop.map UInt32.toUInt64
  | .convert .integral "size_t" x => return (← byte a s x).toUInt64
  | .op "+" "size_t" x y => return (← size a s x) + (← size a s y)
  | .group x => size a s x
  | _ => none

private def word (a : Input) (s : State) : Expr → Option UInt32
  | .cast .integral "uint32_t" x => return (← size a s x).toUInt32
  | .load (.var "end" "uint32_t") => s.stop
  | _ => none

/-- Integer promotion is exact for a widened byte plus a bit. Only
the selected arm of the conditional evaluates its operands. -/
private def visits (a : Input) (s : State) : Expr → Option UInt16
  | .convert .integral "uint16_t" (.cond "int"
      (.convert .integral "int" (.load (.param "scan" "_Bool"))) scanned
      (.op "+" "int" (.convert .integral "int" (.cast .integral "uint16_t" x)) y)) => do
    if a.scan then return (← literal scanned).toUInt16
    return ((← byte a s x).toNat + (← literal y).toNat).toUInt16
  | _ => none

/-- Clang has already put the initializers in declaration order. -/
private def member (name : String) : Expr → Option Expr
  | .designator key x => if name == key then some x else none
  | x => some x

private def frame (a : Input) (s : State) : Expr → Option FrameWords
  | .load (.literal "Frame" (.init "Frame" [parent,resume,outer,len,n])) => do
    return ⟨← word a s (← member ".parent_end" parent),← word a s (← member ".resume" resume),
      ← byte a s (← member ".outer_ordinal" outer),← byte a s (← member ".repeat_len" len),
      ← visits a s (← member ".visits_left" n)⟩
  | _ => none

private def store (a : Input) (s : State) : Expr → Option State
  | .op "=" "Frame" (.unary "*" "Frame" (.load (.param "f" "Frame *"))) x =>
    return {s with frame := some (← frame a s x)}
  | .op "=" "uint8_t" (.unary "*" "uint8_t" (.load (.param "ordinal" "uint8_t *"))) x =>
    return {s with cells.slot := some (← byte a s x)}
  | .op "=" "_Bool" (.arrow "in_loop" "_Bool" (.load (.param "m" "Machine *")))
      (.convert .truth "_Bool" x) => return {s with cells.inLoop := (← literal x) != 0}
  | .op "=" "uint8_t" (.arrow "ordinal" "uint8_t" (.load (.param "m" "Machine *"))) x =>
    return {s with cells.ordinal := ← byte a s x}
  | .op "=" "size_t" (.dot "len" "size_t" (.arrow "bytes" "RsSpan" (.load (.param "r" "Reader *")))) x =>
    return {s with cells.limit := ← size a s x}
  | _ => none

mutual
  private def execute (a : Input) (s : State) : Stmt → Option State
    | .absent => some s
    | .block xs => sequence a s xs
    | .declare [⟨"end","uint32_t",some x,none,false⟩] =>
      return {s with stop := some (← word a s x)}
    | .eval x => store a s x
    | .branch (.unary "!" "int" (.load (.param "scan" "_Bool"))) yes no =>
      if a.scan then execute a s no else execute a s yes
    | _ => none

  private def sequence (a : Input) (s : State) : List Stmt → Option State
    | [] => some s
    | x :: xs => do sequence a (← execute a s x) xs
end

def run (a : Input) (c : Cells) : Program → Option (FrameWords × Cells)
  | ⟨"enter_repeat","void","static ",[⟨"m","Machine *",none,none,false⟩,
      ⟨"r","Reader *",none,none,false⟩,⟨"f","Frame *",none,none,false⟩,
      ⟨"ordinal","uint8_t *",none,none,false⟩,⟨"last_ordinal","uint8_t",none,none,false⟩,
      ⟨"length","uint8_t",none,none,false⟩,⟨"scan","_Bool",none,none,false⟩],.block xs⟩ => do
    let s ← sequence a {cells := c} xs
    return (← s.frame,s.cells)
  | _ => none

open RestrictedC.Verifier.Walk (enterRepeat importedEnterRepeat)

set_option maxRecDepth 8192

theorem round_trip (a : Input) (c : Cells) :
    (Clang.read importedEnterRepeat).bind (run a c) = run a c enterRepeat := by
  cases a with
  | mk pos last len scan => cases scan <;> rfl

theorem scan (pos : UInt64) (last len : UInt8) (c : Cells) :
    let stop := (pos + len.toUInt64).toUInt32
    run ⟨pos,last,len,true⟩ c enterRepeat =
      some (⟨c.limit.toUInt32,stop,c.ordinal,len,1⟩,{c with limit := stop.toUInt64}) := by rfl

theorem active (pos : UInt64) (last len : UInt8) (c : Cells) :
    let stop := (pos + len.toUInt64).toUInt32
    run ⟨pos,last,len,false⟩ c enterRepeat =
      some (⟨c.limit.toUInt32,stop,c.ordinal,len,(last.toNat+1).toUInt16⟩,
        ⟨stop.toUInt64,0,true,some 0⟩) := by rfl

end IR
end RegScript.CSource.FrameRepeat

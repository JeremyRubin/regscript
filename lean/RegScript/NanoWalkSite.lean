import RegScript.NanoTapeWalk

namespace RegScript.NanoBase.WalkSite
open ControlBranch TapeWalk

/-- Add one power of two. Carry beyond the 32-bit site rejects. -/
private def bump (start : Fin 32) : Body 32 := (List.finRange 32).foldr (fun i tail =>
  if i.val<start.val then tail else
    .branch i ((.literal i false : Body 32).seq tail) (.literal i true)) .reject

def add (out : Layout 32 m) (amount : Nat) : Plan m :=
  if amount≥2^32 then reject else .action (out.link ((List.finRange 32).foldr (fun i tail =>
    if amount.testBit i.val then (bump i).seq tail else tail) .skip))

abbrev Range (m : Nat) := Nat → Nat → Nat → Nat → Option Nat → Plan m

private def atom (prev : Range m) (out : Layout 32 m) (pc len width depth factor : Nat) (target : Option Nat) : Plan m :=
  if width=0 then reject else if target==some pc then skip else
    (add out factor).seq (prev (pc+width) (len-width) depth factor target)

private def loop (p : Pins n m) (prev : Range m) (pc len size depth factor : Nat) (target : Option Nat) : Plan m :=
  if size=0 then reject else if h : depth<RoutineDepth.repeatLimit then
    let begin_ := pc+3
    let end_ := begin_+size
    let rest := len-3-size
    match target with
    | some k => if k<end_ then if k<begin_ then reject else
        .word (p.loopIndex ⟨depth,h⟩).pin 255 fun iteration =>
          (prev begin_ size (depth+1) (factor*iteration) none).seq (prev begin_ size (depth+1) factor target)
      else .word (p.bytes (pc+1)) 255 fun last =>
        (prev begin_ size (depth+1) (factor*(last+1)) none).seq (prev end_ rest depth factor target)
    | none => .word (p.bytes (pc+1)) 255 fun last =>
        (prev begin_ size (depth+1) (factor*(last+1)) none).seq (prev end_ rest depth factor none)
  else reject

private def arms (prev : Range m) (out : Layout 32 m) (pc len h yes no depth factor : Nat) (target : Option Nat) : Plan m :=
  let begin_ := pc+h
  let split := begin_+yes
  let end_ := split+no
  let rest := len-h-yes-no
  let each := fun selected =>
    (prev begin_ yes depth factor none).seq ((prev split no depth factor none).seq (prev end_ rest depth factor selected))
  if h=0 then reject else (add out factor).seq (match target with
    | none => each none
    | some j => if j<begin_ then reject else if j<split then prev begin_ yes depth factor target
      else if j<end_ then (prev begin_ yes depth factor none).seq (prev split no depth factor target)
      else each target)

/-- Whole intervals contribute their expanded width. On the unique path
containing the requested PC, previous loop iterations contribute the full
body width times the live ordinal. IF contributes its header and both
lexical arms. REPEAT contributes just its repeated body. -/
def range (p : Pins n m) (out : Layout 32 m) : Nat → Range m
  | 0 => fun _ len _ factor target => if (len=0 ∨ factor=0) ∧ target.isNone then skip else reject
  | fuel+1 => fun pc len depth factor target =>
    if factor=0 ∧ target.isNone then skip else if len=0 then if target.isNone then skip else reject
    else if pc+len>n then reject else
      let field := fun r => ProgramFrame.fieldPins n pc len depth p.main r
      let recurse := range p out fuel
      .word (field 0) 4 fun
        | 2 => .word (field 1) len fun width => atom recurse out pc len width depth factor target
        | 3 => if len<3 then reject else .word (field 1) (len-3) fun size => loop p recurse pc len size depth factor target
        | 4 => .word (field 1) len fun h => .word (field 2) (len-h) fun yes =>
            .word (field 3) (len-h-yes) fun no => arms recurse out pc len h yes no depth factor target
        | _ => reject

/-- Site coordinates are computed over the original main interval on the
scanner tape, with the active loop ordinals preserved by the walker. -/
def plan (p : Pins n m) (start length : Fin 32 → Fin m) (target : Nat) (out : Layout 32 m) : Plan m :=
  .word start n fun pc => .word length (n-pc) fun len => if pc≤target ∧ target<pc+len then
    (Plan.action (setWord out 0)).seq (range p out len pc len 0 1 (some target)) else reject

end RegScript.NanoBase.WalkSite

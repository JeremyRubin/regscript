import RegScript.Nano.Storage.CheckedLoad
import RegScript.Nano.Control.RecordTape
import RegScript.Nano.Control.CallDepth
import RegScript.Nano.Control.LoopOrdinal

namespace RegScript.NanoBase.TapeWalk
open ControlBranch ReleaseControl

/-- Raw decoder state, shared with the opcode machine. Both main and
definition geometry have already been computed from the retained program.
Position and end are absolute. Origin identifies the start of this code span. -/
structure Pins (n m : Nat) where
  main : Layout (ProgramFrame.size n) m
  definition : Layout (ProgramFrame.size n) m
  bytes : Nat → Fin 8 → Fin m
  position : Layout 32 m
  endPos : Layout 32 m
  origin : Layout 32 m
  ordinalPresent : Fin m
  ordinal : Layout 64 m
  loopIndex : Fin RoutineDepth.repeatLimit → Layout 8 m
  condition : Fin m
  streamPosition : Layout 64 m
  streamLength : Nat
  routineCount : Fin 32 → Fin m
  routineStart : Fin 255 → Fin 32 → Fin m
  routineLength : Fin 255 → Fin 32 → Fin m

/-- Fixed scalar opcode families share the caller-owned machine. -/
structure Handlers (m : Nat) where
  ordinary : UInt8 → Nat → Nat → Plan m

structure Arms (m : Nat) extends Handlers m where
  policy : UInt8 → UInt8 → Nat → Nat → Plan m
  bank : UInt8 → UInt8 → Nat → Nat → Plan m
  invoke : UInt8 → Nat → Nat → (Nat → Plan m) → Plan m
  dispatch : Plan m
  repeatDebit : Nat → Plan m
  conditionStep : Nat → Checked m

def Arms.loadCondition (a : Arms m) (pc : Nat) : Body m := (a.conditionStep pc).body ()

theorem Arms.condition_eq (a : Arms m) (pc : Nat) (f : Frame m) :
    eval (.checked (a.conditionStep pc)) f=run (a.loadCondition pc) f := ((a.conditionStep pc).correct f).symm

def skip : Plan m := .action .skip
def reject : Plan m := .action .reject

def setWord (p : Layout w m) (v : Nat) := p.link (Product.constant (fun i => v.testBit i.val))

inductive Ordinal (m : Nat) where
  | index (slot : Layout 8 m)

private def top (dst : Layout 64 m) : List (Ordinal m) → Body m
  | [] => setWord dst 0
  | .index slot :: _ =>
    slot.load dst (fun i => if h : i.val<8 then .pin ⟨i.val,h⟩ else .literal false) (List.finRange 64)

def snapshot : List (Ordinal m) → Frame m → Frame 64
  | [],_ => fun _ => false
  | .index slot::_,f => fun i => if bit : i.val<8 then slot.get f ⟨i.val,bit⟩ else false

theorem top_eq (dst : Layout 64 m) (ords : List (Ordinal m)) (f : Frame m)
    (off : ∀ slot, ords.head?=some (.index slot) → ∀ i, dst.localPin (slot.pin i)=none) :
    run (top dst ords) f=some (dst.put f (snapshot ords f)) := by
  cases ords with
  | nil => simp [top,setWord,Layout.link_eq,Product.constant_eq,snapshot]
  | cons o os =>
    obtain ⟨slot⟩ := o
    rw [top,Layout.load_all _ _ (off slot rfl)]
    congr 2;funext i
    by_cases h : i.val<8 <;> simp [snapshot,h,Source.read]

private def seekBody (p : Pins n m) (origin pc len : Nat) (ords : List (Ordinal m)) : Body m :=
  ((setWord p.origin origin).seq ((setWord p.position pc).seq ((setWord p.endPos (pc+len)).seq
    ((.literal p.ordinalPresent (!ords.isEmpty) : Body m).seq (top p.ordinal ords)))))

/-- Control writes are independent of decoded operand rows. The active
loop ordinal is read after the cursor and presence flag are installed. -/
def cursorFrame (p : Pins n m) (origin pc len : Nat) (ords : List (Ordinal m)) (f : Frame m) : Frame m :=
  let base := p.origin.put f (fun i => origin.testBit i.val)
  let atPc := p.position.put base (fun i => pc.testBit i.val)
  let last := p.endPos.put atPc (fun i => (pc+len).testBit i.val)
  fun j => if j=p.ordinalPresent then !ords.isEmpty else last j

private def fastTop (dst : Layout 64 m) (refs : List (Ordinal m)) (f : Frame m) :=
  match refs with
  | [] => some (dst.put f (snapshot [] f))
  | .index slot::tail =>
    if ∀ i, dst.localPin (slot.pin i)=none then some (dst.put f (snapshot (.index slot::tail) f))
    else run (top dst (.index slot::tail)) f

private theorem fastTop_eq (dst : Layout 64 m) (refs : List (Ordinal m)) (f : Frame m) :
    run (top dst refs) f=fastTop dst refs f := by
  cases refs with
  | nil => exact top_eq _ _ _ (by intro slot h;contradiction)
  | cons r rs =>
    obtain ⟨slot⟩ := r
    by_cases apart : ∀ i, dst.localPin (slot.pin i)=none
    · simp only [fastTop,if_pos apart]; exact top_eq dst (.index slot::rs) f (by intro other h;cases h;exact apart)
    · simp only [fastTop,if_neg apart]

private theorem fastTop_preserves (dst : Layout 64 m) (refs : List (Ordinal m)) (f g : Frame m)
    (ran : fastTop dst refs f = some g) (j : Fin m) (miss : dst.localPin j = none) : g j = f j := by
  cases refs with
  | nil => cases ran; simp [Layout.put,miss]
  | cons o refs =>
    cases o with
    | index slot =>
      simp only [fastTop] at ran
      split at ran
      · cases ran; simp [Layout.put,miss]
      · exact Layout.load_outside _ dst _ _ _ g j miss ran

/-- Interpret each live cursor transition on the actual physical pins.
Only an overlapping source in a custom pin layout needs the ordered
ordinal-copy gates. Mounted loop slots are disjoint. -/
def seek (p : Pins n m) (origin pc len : Nat) (ords : List (Ordinal m)) : Plan m :=
  let step : Checked m :=
    { body := fun _ => seekBody p origin pc len ords
      evaluate := fun f => fastTop p.ordinal ords (cursorFrame p origin pc len ords f)
      correct := by
        intro f
        simp only [seekBody,run,setWord,Layout.link_eq,Product.constant_eq,Option.map_some,Option.bind_some]
        exact fastTop_eq _ _ _ }
  .checked (step.withRegions [.layout p.origin, .layout p.position, .layout p.endPos,
    .pin p.ordinalPresent, .layout p.ordinal] fun f g ran j miss => by
    rw [fastTop_preserves _ _ _ _ ran j (PinRegion.local_none (miss _ (by simp)))]
    have ne : j ≠ p.ordinalPresent := fun h => by
      subst j; exact miss _ (by simp) (PinRegion.contains_self _)
    simp only [cursorFrame,ne,if_false,Layout.put,PinRegion.local_none (miss (.layout p.origin) (by simp)),
      PinRegion.local_none (miss (.layout p.endPos) (by simp)),
      PinRegion.local_none (miss (.layout p.position) (by simp))])

theorem seek_eq (p : Pins n m) (origin pc len : Nat) (ords : List (Ordinal m)) (f : Frame m)
    (off : ∀ slot, ords.head?=some (.index slot) → ∀ i, p.ordinal.localPin (slot.pin i)=none) :
    let g := cursorFrame p origin pc len ords f
    eval (seek p origin pc len ords) f=some (p.ordinal.put g (snapshot ords g)) := by
  change fastTop _ _ _=_
  rw [←fastTop_eq];exact top_eq _ _ _ off

def series (xs : List (Plan m)) : Plan m := xs.foldr Plan.seq skip

abbrev Call m := List (Ordinal m) → Nat → Nat → Plan m
abbrev Range m := Nat → Nat → Nat → List (Ordinal m) → Nat → Plan m

def atom (p : Pins n m) (a : Arms m) (_defs : Bool) (call : Call m)
    (pc width : Nat) (ords : List (Ordinal m)) (ifs : Nat) : Plan m :=
  .word (p.bytes pc) 255 fun header =>
    if header=92 ∨ header=93 ∨ header=94 then
      a.invoke header.toUInt8 pc width (call ords ifs)
    else if header/16=11 then .word (p.bytes (pc+1)) 255 fun kind =>
      if 64≤kind ∧ kind≤166 then a.bank header.toUInt8 kind.toUInt8 pc width
      else a.policy header.toUInt8 kind.toUInt8 pc width
    else a.ordinary header.toUInt8 pc width

def one (p : Pins n m) (a : Arms m) (defs : Bool) (call : Call m) (prev : Range m)
    (origin pc len : Nat) (ords : List (Ordinal m)) (ifs : Nat) : Plan m :=
  let table := if defs then p.definition else p.main
  let field (i : Fin 4) := ProgramFrame.fieldPins n pc len ords.length table i
  (seek p origin pc len ords).seq ((.word (field 0) 4 fun
    | 2 => .word (field 1) len fun width =>
      if width=0 then reject else series [a.dispatch,atom p a defs call pc width ords ifs,
        prev origin (pc+width) (len-width) ords ifs]
    | 3 =>
      if room : ords.length<RoutineDepth.repeatLimit then
        if len<3 then reject else
        .word (field 1) (len-3) fun size =>
          if size=0 then reject else
          let slot := p.loopIndex ⟨ords.length,room⟩
          let iteration := (prev origin (pc+3) size (.index slot::ords) ifs).seq (.action (LoopOrdinal.bump slot))
          series [a.dispatch,a.repeatDebit ((size+7)/8),.action (setWord slot 0),
            .counted (p.bytes (pc+1)) iteration,prev origin (pc+3+size) (len-3-size) ords ifs]
      else reject
    | 4 =>
      if ifs≥RoutineDepth.conditionalLimit then reject else
      .word (field 1) len fun h => if h=0 then reject else
      .word (field 2) (len-h) fun yes => .word (field 3) (len-h-yes) fun no =>
        series [a.dispatch,.checked (a.conditionStep (pc+1)),
          .branch p.condition (prev origin (pc+h) yes ords (ifs+1)) (prev origin (pc+h+yes) no ords (ifs+1)),
          prev origin (pc+h+yes+no) (len-h-yes-no) ords ifs]
    | _ => reject))

def range (p : Pins n m) (a : Arms m) (defs : Bool) (call : Call m) : Nat → Range m
  | 0 => fun origin pc len ords _ => if len=0 then seek p origin pc 0 ords else reject
  | fuel+1 => fun origin pc len ords ifs =>
    if pc+len>n then reject else if len=0 then seek p origin pc 0 ords
    else one p a defs call (range p a defs call fuel) origin pc len ords ifs

/-- Fuel bounds the static call tree. Preflight ensures every nested
call targets an earlier body, so at most the directory size is needed. -/
def invoke (p : Pins n m) (a : Arms m) : Nat → Call m
  | 0, _, _, _ => reject
  | fuel+1, ords, ifs, id =>
    if bound : id<255 then
      let index := (⟨id,bound⟩ : Fin 255)
      .word (p.routineStart index) n fun pc => .word (p.routineLength index) (n-pc) fun len =>
        (Plan.checked {
          body := fun _ => ProgramFrame.checkDepth n pc len ⟨ords.length,ifs⟩ p.definition
          evaluate := ProgramFrame.checkDepthRun n pc len ⟨ords.length,ifs⟩ p.definition
          correct := fun _ => rfl }).seq
          (range p a true (invoke p a fuel) len pc pc len ords ifs)
    else reject

/-- Main's marker short-circuits before any charge or stream check.
Otherwise every ordinary termination requires the physical cursor to equal the witness stream length.
Calls inherit the caller’s lexical ordinals and use the same table. -/
def plan (p : Pins n m) (a : Arms m) (start len : Fin 32 → Fin m) : Plan m :=
  .branch (p.main.pin (ProgramFrame.stopPin n)) skip
    (.word start n fun pc => .word len (n-pc) fun size =>
      .word p.routineCount 255 fun count =>
        (range p a false (invoke p a count) size pc pc size [] 0).seq (.word p.streamPosition.pin p.streamLength fun pos => if pos=p.streamLength then skip else reject))

def body (p : Pins n m) (a : Arms m) (start len : Fin 32 → Fin m) :=
  lower (plan p a start len)

theorem body_eq (p : Pins n m) (a : Arms m) (start len : Fin 32 → Fin m) (f : Frame m) :
    run (body p a start len) f = eval (plan p a start len) f := correct ..

end RegScript.NanoBase.TapeWalk

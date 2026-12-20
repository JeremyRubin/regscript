import RegScript.CSource.Walk.Calls
import RegScript.Verifier.Source.Walk
import RegScript.CWalkResume

namespace RegScript.CSource.Repeat
open Native.Execute.FrameEnd

/-- Each address names a complete scalar subobject. The caller supplies
live, disjoint locations for the fields of its frame, reader, machine and
active ordinal slot. A size_t cursor is 64 bits in this source check. -/
inductive Field where
  | visits | length | stop | ordinal | machineOrdinal | cursor
  deriving DecidableEq

inductive Scalar where
  | byte (value : UInt8) | half (value : UInt16) | word (value : UInt32) | size (value : UInt64)
  deriving DecidableEq

abbrev Heap := Nat → Option Scalar

structure Locations where
  addr : Field → Nat
  disjoint : Function.Injective addr

def put (p : Locations) (h : Heap) (f : Field) (v : Scalar) : Heap :=
  fun a => if a = p.addr f then some v else h a

private theorem get_put (p : Locations) (h : Heap) (w q : Field) (v : Scalar) :
    put p h w v (p.addr q) = if q = w then some v else h (p.addr q) := by
  simp [put, p.disjoint.eq_iff]

structure Values where
  visits : UInt16
  length : UInt8
  stop : UInt32
  ordinal : UInt8
  machineOrdinal : UInt8
  cursor : UInt64

def Values.field (v : Values) : Field → Scalar
  | .visits => .half v.visits | .length => .byte v.length | .stop => .word v.stop
  | .ordinal => .byte v.ordinal | .machineOrdinal => .byte v.machineOrdinal
  | .cursor => .size v.cursor

def Live (p : Locations) (h : Heap) (v : Values) : Prop :=
  ∀ f, h (p.addr f) = some (v.field f)

private inductive Stmt where
  | returnIfPredecZero (field : Field) (value : Bool)
  | assignPreinc (dst src : Field)
  | assignSub (dst word byte : Field)
  | ret (value : Bool)

private def frame : Tree → Bool
  | .node "ImplicitCastExpr LValueToRValue:Frame *" [.node "DeclRefExpr ParmVarDecl f:Frame *" []] => true
  | _ => false

private def byteCell : Tree → Option Field
  | .node "MemberExpr ->ordinal:uint8_t" [m] => do
    guard (DirectoryLoop.machine m)
    return .machineOrdinal
  | .node "UnaryOperator *:uint8_t" [.node "ImplicitCastExpr LValueToRValue:uint8_t *"
      [.node "DeclRefExpr ParmVarDecl ordinal:uint8_t *" []]] => some .ordinal
  | _ => none

private def result : Tree → Option Bool
  | .node "ReturnStmt" [.node "ImplicitCastExpr IntegralToBoolean:_Bool" [x]] => Walk.bit x
  | _ => none

/-- Distinguish pre-increment from post-increment and check the promotion
of the byte count to a word before widening the difference to size_t. -/
private def statement : Tree → Option Stmt
  | .node "IfStmt" [.node "UnaryOperator !:int" [.node "UnaryOperator --:uint16_t"
      [.node "MemberExpr ->visits_left:uint16_t" [f]]],ret] => do
    guard (frame f)
    return .returnIfPredecZero .visits (← result ret)
  | .node "BinaryOperator =:uint8_t" [dst,.node "UnaryOperator ++:uint8_t" [src]] => do
    let target ← byteCell dst
    let source ← byteCell src
    guard (target ≠ source)
    return .assignPreinc target source
  | .node "BinaryOperator =:size_t" [.node "MemberExpr ->pos:size_t" [r],
      .node "ImplicitCastExpr IntegralCast:size_t" [.node "BinaryOperator -:uint32_t" [
        .node "ImplicitCastExpr LValueToRValue:uint32_t" [.node "MemberExpr ->resume:uint32_t" [f]],
        .node "ImplicitCastExpr IntegralCast:uint32_t" [.node "ImplicitCastExpr LValueToRValue:uint8_t"
          [.node "MemberExpr ->repeat_len:uint8_t" [g]]]]]] => do
    guard (DirectoryLoop.reader r && frame f && frame g)
    return .assignSub .cursor .stop .length
  | x => Stmt.ret <$> result x

private def decode : Tree → Option (List Stmt)
  | .node "FunctionDecl static next_repeat:_Bool (Frame *, uint8_t *, Machine *, Reader *)" [
      .node "ParmVarDecl f:Frame *" [],.node "ParmVarDecl ordinal:uint8_t *" [],
      .node "ParmVarDecl m:Machine *" [],.node "ParmVarDecl r:Reader *" [],
      .node "CompoundStmt" body] => body.mapM statement
  | _ => none

open RestrictedC.Verifier.Walk (importedNextRepeat)

private theorem decoded : (decode importedNextRepeat).isSome = true := by rfl

private def imported := (decode importedNextRepeat).get decoded

private theorem imported_eq : imported =
    [.returnIfPredecZero .visits false, .assignPreinc .machineOrdinal .ordinal,
     .assignSub .cursor .stop .length, .ret true] := by rfl

private def run (p : Locations) : List Stmt → Heap → Option (Bool × Heap)
  | [], _ => none
  | .returnIfPredecZero f b :: rest, h => do
    let .half n ← h (p.addr f) | none
    let next := put p h f (.half (n - 1))
    if n - 1 = 0 then return (b, next) else run p rest next
  | .assignPreinc dst src :: rest, h => do
    let .byte n ← h (p.addr src) | none
    let .byte _ ← h (p.addr dst) | none
    let v := Scalar.byte (n + 1)
    run p rest (put p (put p h src v) dst v)
  | .assignSub dst w b :: rest, h => do
    let .word n ← h (p.addr w) | none
    let .byte k ← h (p.addr b) | none
    let .size _ ← h (p.addr dst) | none
    run p rest (put p h dst (.size (n - k.toUInt32).toUInt64))
  | .ret b :: _, h => some (b, h)

/-- Semantics of the imported production declaration in the typed field memory. -/
def call (p : Locations) (h : Heap) := run p imported h

theorem round_trip (p : Locations) (h : Heap) :
    (decode (RestrictedC.Verifier.Walk.nextRepeat.tree false)).bind (fun body => run p body h) =
      call p h := by
  rw [← RestrictedC.Verifier.Walk.next_repeat_source, ← Option.some_get decoded]
  rfl

/-- The last visit reads only the frame count. In scan mode the ordinal
slot may be uninitialized because enter_repeat did not write it. -/
theorem call_last (p : Locations) (h : Heap) (one : h (p.addr .visits) = some (.half 1)) :
    call p h = some (false, put p h .visits (.half 0)) := by
  simp [call, imported_eq, run, one]

/-- Complete heap after the decremented frame is tested. The final visit
writes only the visit count; another visit updates both ordinal locations
and rewinds the cursor. Cells outside these writes retain their old values. -/
def afterCall (p : Locations) (h : Heap) (v : Values) : Heap :=
  let counted := put p h .visits (.half (v.visits - 1))
  if again v.visits then
    let o := Scalar.byte (v.ordinal + 1)
    put p (put p (put p counted .ordinal o) .machineOrdinal o) .cursor
      (.size (nextPC v.stop v.length v.visits).toUInt64)
  else counted

/-- On every active REPEAT the actual declaration returns the walker's
repeat decision and produces precisely the stated writes to the heap. -/
theorem call_eq (p : Locations) (h : Heap) (v : Values) (live : Live p h v)
    (active : v.visits ≠ 0) :
    call p h = some (again v.visits, afterCall p h v) := by
  have nz : v.visits.toNat ≠ 0 := fun h => active (UInt16.toNat_inj.mp h)
  have le : (1 : UInt16) ≤ v.visits := UInt16.le_iff_toNat_le.mpr (by
    change 1 ≤ v.visits.toNat
    omega)
  have dec : v.visits - 1 = 0 ↔ again v.visits = false := by
    simp only [← UInt16.toNat_inj (a := v.visits - 1) (b := 0),
      UInt16.toNat_sub_of_le _ _ le, UInt16.reduceToNat, again, decide_eq_false_iff_not,
      UInt16.lt_iff_toNat_lt]
    omega
  unfold Live at live
  simp only [call, imported_eq, run, bind, get_put]
  cases more : again v.visits with
  | false => simp [live, Values.field, afterCall, more, dec.mpr more]
  | true =>
    have nz : v.visits - 1 ≠ 0 := fun eq => by simp [more] at dec; exact dec eq
    simp [nz, live, Values.field, afterCall, nextPC, more]

private def continuedState (p : Locations) (heap : Heap) (f : FrameWords)
    (rest : List Native.Execute.Saved) (ids : Bytes) : Option Native.Execute.State := do
  let .half visits ← heap (p.addr .visits) | none
  let .byte i ← heap (p.addr .ordinal) | none
  let .size pc ← heap (p.addr .cursor) | none
  return ⟨pc.toNat, f.resume.toNat, {f with visits}.view :: rest, (i :: ids.tail).map UInt8.toNat⟩

/-- On another loop iteration, projecting the production helper's resulting
frame, cursor and ordinal slot from memory gives the exact next walker step.
The caller has already bounded the repeat length against its end offset. -/
theorem revisit_executionStep (ctx : VM.Context) (wire : Bytes) (st : VM.Machine)
    (p : Locations) (heap : Heap) (f : FrameWords) (rest : List Native.Execute.Saved)
    (ids : Bytes) (endPos : UInt64) (machineOrd : UInt8)
    (live : Live p heap ⟨f.visits, f.len, f.resume, ids.headD 0, machineOrd, endPos⟩)
    (revisit : 1 < f.visits.toNat) (fits : f.len.toUInt32 ≤ f.resume) :
    (do let (more, out) ← call p heap
        guard more
        let next ← continuedState p out f rest ids
        return Sum.inr (next, st)) =
      Native.Execute.executionStep ctx wire
        (⟨endPos.toNat, endPos.toNat, f.view :: rest, ids.map UInt8.toNat⟩, st) := by
  have liveFrame : f.visits ≠ 0 := by intro eq; simp [eq] at revisit
  have again' : again f.visits = true := by simpa [again, UInt16.lt_iff_toNat_lt] using revisit
  rw [call_eq p heap _ live liveFrame,
    executionStep_resume ctx wire endPos.toNat st f rest ids (fun _ => fits) (by omega)]
  simp [again', afterCall, guard, continuedState, get_put, nextState, nextLimit, machineOrdinal]

end RegScript.CSource.Repeat

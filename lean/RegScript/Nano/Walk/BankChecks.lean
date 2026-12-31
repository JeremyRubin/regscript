import RegScript.Nano.Stack.AltPopSource
import RegScript.Nano.Stack.AltPushSource
import RegScript.Nano.Stack.StackPickSource

namespace RegScript.NanoBase.WalkBank.Checks
open OperandFrame ControlBranch ReleaseMachine

private abbrev Grid := StoreFrame.size 8 3
private abbrev Space := 64+(Grid+(Width+ExecMeter.Width))
private def src := Product.left 64 (Grid+(Width+ExecMeter.Width))
private def rest := Product.right 64 (Grid+(Width+ExecMeter.Width))
private def state := rest.inside (Product.left Grid (Width+ExecMeter.Width))
private def temp := rest.inside (Product.right Grid (Width+ExecMeter.Width))
private def scratch := temp.inside (Product.left Width ExecMeter.Width)
private def meter := temp.inside (Product.right Width ExecMeter.Width)
private def atByte (pc : Nat) (i : Fin 8) := src.pin ⟨(pc%8)*8+i.val,by have := i.isLt; omega⟩
private def counters := state.inside (StoreFrame.counters 8 3)

private def fees (n : Nat) : Body Space := WalkMeter.body counters meter ⟨n.toUInt32,0,0,0⟩

private def st (vs : List Bytes) (var : Bool) (v : Bytes) (ticks : Nat) : State :=
  { banks := [⟨⟨2,3,var⟩,vs⟩,⟨⟨2,3,var⟩,vs⟩],registers := fun i => if i.val=0 then v else ReleaseWords.word 1,
    remaining := ticks }

private def raw (bs : List UInt8) (s : State) (ord : Option Nat) :=
  let input := src.put (fun _ => false) (fun i => (bs[i.val/8]?.getD 0).toBitVec.getLsbD (i.val%8))
  state.put input (StoreFrame.encode 8 3 s (fun _ => 0) ord)

private def observe (id : Fin 8) (f : Frame Space) :=
  let b := StoreFrame.bank id 3
  let count := number f (state.inside b.count).pin
  let vals := (((List.finRange 3).take count).reverse).map (fun i => valueOf (state.inside (b.slots i)) f)
  ((ExecMeter.unpack (CandidateProbe.bits (counters.get f))).remaining.toNat,
    valueOf (state.inside ((StoreFrame.store 8 3).register 0)) f,vals)

private def check (s : State) (head kind : UInt8) (tail : List UInt8) (id : Fin 8) (ord : Option Nat := none) :=
  let wire := head::kind::tail
  let out := (evalVector (WalkBank.plan state atByte fees head kind 0 wire.length)
    (Vector.ofFn (raw wire s ord))).map fun v =>
      let f := readVector v
      let ages := ((List.finRange 255).take s.ages.length).map fun slot => number f (StoreFrame.cursorAge state slot).pin
      (observe id f,ages)
  let expected := do
    let .special (.bank dst k bid a) [] ← ReleaseControl.bankFrame (List.replicate s.ages.length id.val.toUInt8) (head.toNat%16) kind.toNat tail | none
    let (_,t) ← ReleaseMachine.bankOp ord dst k bid a s
    let b ← t.banks[id.val]?
    return ((t.remaining,t.registers 0,b.values),t.ages)
  out == expected

private def full := st [[1],[2],[3]] true [55] 4
private def half := st [[1],[2]] true [55] 4

-- Compact labels share bank zero. Full overwrite drops the oldest row.
#guard check full 176 80 [] 0 && check full 176 96 [] 0 && check half 176 96 [] 0
#guard check full 176 112 [] 0 && check full 176 128 [] 0 && check half 176 144 [] 0
-- Extended labels select bank one for all six operations.
#guard check full 176 160 [1,1] 1 && check full 176 161 [1] 1 && check half 176 162 [1] 1
#guard check half 176 163 [1] 1 && check half 176 164 [1] 1 && check full 176 165 [1] 1
-- PUSHFRONT preserves age zero and rejects full banks and high-bit aliases.
#guard check half 176 162 [65] 1 && check full 176 162 [65] 1 && check half 176 162 [193] 1
#guard check (st [] false [1,2] 1) 176 162 [64] 0 && check (st [] false [1] 1) 176 162 [64] 0
#guard check (st [] true [1] 0) 176 162 [64] 0 && check half 176 165 [65] 1
-- Literal, escaped uint32, little-endian register, and the three ordinal
-- forms address the same newest-first cells as the release semantics.
#guard check full 176 64 [2] 0 && check full 176 64 [255,2] 0 && check full 176 64 [193] 0
#guard check full 176 64 [64] 0 (some 1) && check full 176 64 [130] 0 (some 1)
#guard check full 176 64 [208] 0 (some 1) && check full 176 64 [128] 0 (some 1)
#guard check full 176 64 [192] 0 && check full 176 64 [208] 0
#guard check (st [] true [] 0) 176 112 [] 0 && check (st [[1]] true [] 0) 176 112 [] 0
#guard check (st [] false [1] 1) 176 96 [] 0 && check (st [] false [1,2] 1) 176 96 [] 0

-- Two calls from the same cursor keep the updated age in the physical
-- register file. Scan checks the binding before the execution plan runs.
private def twice : Bool := Id.run do
  let s := {full with ages := [0]}
  let wire : Bytes := [176,64,248,1,2]
  let read := WalkBank.plan state atByte fees 176 64 0 wire.length
  let out := evalVector (read.seq read) (Vector.ofFn (raw wire s none))
  return (out.map fun v =>
    let f := readVector v
    (observe 0 f,number f (StoreFrame.cursorAge state 0).pin)) == some ((2,[1],[[1],[2],[3]]),2)

#guard twice
#guard check {full with ages := [1]} 176 166 [0,248,1,1] 0
#guard check {full with ages := [0]} 176 64 [248,1,1] 0
#guard check {full with ages := [2]} 176 64 [248,1,2] 0
#guard check {full with ages := List.replicate 255 1} 176 160 [1,248,254,3,2] 1

-- The standalone stack plans use the old meanings of 0x16–0x1a.
-- Exercise these plans against
-- their own state transitions, including the post-removal write.
private def stackStep (s : State) (ord : Option Nat) (dst : Nat) (kind : UInt8)
    (args : List UInt8) : Option State := do
  match kind, args with
  | 22, [] =>
    let bank ← s.banks[0]?
    return (← ReleaseMachine.write dst (ReleaseWords.word bank.values.length) s).2
  | 23, [tag] | 24, [tag] =>
    let (x,t) ← ReleaseMachine.source ord tag s
    WalkStack.stackResult t tag x dst (kind == 24)
  | 25, [tag] =>
    let (x,t) ← ReleaseMachine.source ord tag s
    WalkStack.deposit t x
  | 26, [] => WalkStack.withdraw s dst
  | _, _ => none

private def stackCheck (s : State) (head kind : UInt8) (args : List UInt8) (ord : Option Nat := none) :=
  let wire := head::kind::args
  let out := (evalVector (WalkStack.plan state scratch (by decide) atByte fees (head.toNat%16)
    kind.toNat 0 wire.length) (Vector.ofFn (raw wire s ord))).map fun v =>
      (observe 0 (readVector v),observe 1 (readVector v))
  let expected := do
    let t ← stackStep s ord (head.toNat%16) kind args
    let a ← t.banks[0]?
    let b ← t.banks[1]?
    return ((t.remaining,t.registers 0,a.values),(t.remaining,t.registers 0,b.values))
  out == expected

-- The selected value survives removal and a final stack write aliases
-- the updated main stack. Age two charges two element strides on TAKE.
#guard stackCheck full 176 22 [] && stackCheck half 191 22 []
#guard stackCheck full 176 23 [17] && stackCheck full 191 23 [17]
#guard stackCheck full 176 24 [17] && stackCheck full 191 24 [18]
#guard stackCheck full 176 24 [1] && stackCheck full 176 24 [0]
#guard stackCheck full 176 23 [48] (some 2) && stackCheck full 176 23 [48]
#guard stackCheck half 176 25 [64] && stackCheck full 176 25 [64]
#guard stackCheck half 191 26 [] && stackCheck half 176 26 []
#guard stackCheck (st [[77]] true [] 0) 176 26 [] && stackCheck (st [] true [] 4) 176 26 []
#guard stackCheck (st [[77]] true [] 1) 176 25 [64]

end RegScript.NanoBase.WalkBank.Checks

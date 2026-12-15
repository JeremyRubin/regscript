import RegScript.NanoArithmeticCall
import RegScript.NanoArithmeticFuel
import RegScript.NanoValueTest
import RegScript.NanoPortProgram

set_option maxRecDepth 8192
set_option exponentiation.threshold 8192

namespace RegScript.NanoBase.ConditionFrame
open OperandFrame CandidateProbe Std.Tactic.BVDecide

private def expression : BVExpr 131 := .append
  (ValueTest.condition (.var 0))
  (ArithmeticCharge.update false (.var 2) (.var 1) (.const 0) (.const 0)) rfl

private def circuit := Circuit.wordProgram expression
abbrev InputWidth := TransferWidth+128
def scratchWidth := InputWidth+131+circuit.size

private def input : Layout InputWidth scratchWidth := .slice 0 (by unfold scratchWidth;omega)
private def xfer : Layout TransferWidth scratchWidth := .slice 0 (by unfold scratchWidth InputWidth;omega)
private def old : Layout 128 scratchWidth := .slice TransferWidth (by unfold scratchWidth InputWidth;omega)
private def advice : Layout circuit.size scratchWidth := .slice (InputWidth+131) (by unfold scratchWidth;omega)
private def packet : Layout 131 scratchWidth := .slice InputWidth (by unfold scratchWidth;omega)
private def receipt : Layout 128 scratchWidth := .slice InputWidth (by unfold scratchWidth;omega)

private def row (i : Fin Width) : Fin InputWidth := ⟨i.val,by have := i.isLt;unfold InputWidth TransferWidth;omega⟩
private def costPin (i : Fin 64) : Fin InputWidth := ⟨Width+i.val,by have := i.isLt;unfold InputWidth TransferWidth;omega⟩
private def counter (i : Fin 128) : Fin InputWidth := ⟨TransferWidth+i.val,by have := i.isLt;unfold InputWidth;omega⟩

private def ports : Lean.RArray (PortProgram.Port InputWidth) :=
  .branch 2 (.branch 1 (.leaf ⟨Width,row⟩) (.leaf ⟨64,costPin⟩)) (.leaf ⟨128,counter⟩)

private def funded : Fin scratchWidth := packet.pin 128
private def one : Fin scratchWidth := packet.pin 129
private def canonical : Fin scratchWidth := packet.pin 130

private def compute : Body scratchWidth :=
  circuit.call input advice packet (PortProgram.wire ports)

private def checked : Body scratchWidth :=
  .seq compute (.branch funded (.branch canonical .skip .reject) .reject)

private def copy (src dst : Layout n m) : Body m := src.load dst (fun i => .pin i) (List.finRange n)

private theorem copy_eq (src dst : Layout n m) (f : Frame m) (off : before src dst) :
    run (copy src dst) f = some (dst.put f (src.get f)) := Layout.load_all src dst off _ f

/-- The selector is metadata byte one. The circuit debits its bank read,
checks canonical IF encoding, and writes both the meter and truth flag. -/
def body (bs cs : Nat) (short : 8≤bs) (store : Layout (StoreFrame.size bs cs) frame)
    (extra : Layout scratchWidth frame) (truth : Fin frame) : Body frame :=
  let p := (ArithmeticCall.args bs cs short).left
  let meters := embedding store (StoreFrame.counters bs cs)
  .seq (source p store (embedding extra xfer))
    (.seq (copy meters (embedding extra old))
      (.seq (extra.link checked) (.seq (copy (embedding extra receipt) meters) (copyBit truth (extra.pin one)))))

private def assigned (u : Frame InputWidth) := PortProgram.assign u ports

private def expected (u : Frame InputWidth) := do
  let t ← ArithmeticCharge.expected false (ExecMeter.unpack (bits fun i => u (counter i))) (number u costPin) 0 0
  let b ← ValueTest.canonical (ValueProgram.read (bits fun i => u (row i)))
  return (t,b)

private def result (g : Frame scratchWidth) := (ExecMeter.unpack (bits (receipt.get g)),g one)

private theorem packetPart (g : Frame scratchWidth) : (bits (packet.get g)).extractLsb' 0 128 = bits (receipt.get g) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_extractLsb',show decide (i<128)=true from decide_eq_true hi,Bool.true_and,Nat.zero_add,
    bits_at _ (⟨i,by omega⟩ : Fin 131),bits_at _ ⟨i,hi⟩]
  rfl

private theorem outcome (f g : Frame scratchWidth) (answer : bits (packet.get g)=expression.eval (assigned (input.get f))) :
    (if g funded && g canonical then some (result g) else none) = expected (input.get f) := by
  let a := assigned (input.get f)
  let expr : BVExpr 129 := ArithmeticCharge.update false (.var 2) (.var 1) (.const 0) (.const 0)
  let cond : BVExpr 2 := ValueTest.condition (.var 0)
  change bits (packet.get g)=cond.eval a ++ expr.eval a at answer
  have p0 : (bits (packet.get g)).extractLsb' 0 129 = expr.eval a := by rw [answer,BitVec.extractLsb'_append_eq_right]
  have p1 : (bits (packet.get g)).extractLsb' 129 2 = cond.eval a := by rw [answer,BitVec.extractLsb'_append_eq_left]
  have meter := ArithmeticCharge.update_eq false (.var 2) (.var 1) (.const 0) (.const 0) a
  have truth_ := ValueTest.condition_eq (.var 0) a
  rw [←show expr.eval a = _ from rfl,←p0,ExecMeter.answer] at meter
  rw [←show cond.eval a = _ from rfl,←p1,ValueTest.decode] at truth_
  have ok0 : ((bits (packet.get g)).extractLsb' 0 129).getLsbD 128 = g funded := by
    rw [BitVec.getLsbD_extractLsb']; exact congrArg (true && ·) (bits_at (packet.get g) (128 : Fin 131))
  have ok1 : ((bits (packet.get g)).extractLsb' 129 2).getLsbD 1 = g canonical := by
    rw [BitVec.getLsbD_extractLsb']; exact congrArg (true && ·) (bits_at (packet.get g) (130 : Fin 131))
  have yes : ((bits (packet.get g)).extractLsb' 129 2).getLsbD 0 = g one := by
    rw [BitVec.getLsbD_extractLsb']; exact congrArg (true && ·) (bits_at (packet.get g) (129 : Fin 131))
  rw [ok0,BitVec.extractLsb'_extractLsb'_of_le (by decide : 0+128≤129),packetPart] at meter
  rw [ok1,yes] at truth_
  change (if g funded then some (ExecMeter.unpack (bits (receipt.get g))) else none) =
    ArithmeticCharge.expected false (ExecMeter.unpack (bits fun i => input.get f (counter i))) (number (input.get f) costPin) 0 0 at meter
  change (if g canonical then some (g one) else none) =
    ValueTest.canonical (ValueProgram.read (bits fun i => input.get f (row i))) at truth_
  unfold expected
  change (if _ then some (result g) else none) =
    (ArithmeticCharge.expected false _ _ 0 0).bind (fun t => (ValueTest.canonical _).bind (fun b => some (t,b)))
  rw [←meter,←truth_]
  cases g funded <;> cases g canonical <;> rfl

theorem checked_eq (f : Frame scratchWidth) :
    (run checked f).map result = expected (input.get f) := by
  obtain ⟨g,ran,proj,_⟩ := Circuit.call_eq expression input advice packet (PortProgram.wire ports) f (assigned (input.get f))
    (by intro i; have lower : ¬InputWidth+131≤i.val := by have := i.isLt;omega
        simp [input,advice,Layout.slice,lower] <;> rfl)
    (by intro i;simp [packet,advice,Layout.slice]) (PortProgram.wire_eq _ _)
  have answer : bits (packet.get g)=expression.eval (assigned (input.get f)) :=
    BitVec.eq_of_getLsbD_eq fun i hi => (bits_at _ ⟨i,hi⟩).trans (proj ⟨i,hi⟩)
  rw [←outcome f g answer,checked,run,show run compute f=some g from ran,Option.bind_some]
  cases h : g funded <;> cases j : g canonical <;> simp [run,h,j]

private theorem separated (a : Layout k frame) (b : Layout m frame) (x : Layout l k) (y : Layout r m)
    (off : before a b) : before (embedding a x) (embedding b y) := by
  intro i; change ((b.localPin (a.pin (x.pin i))).bind y.localPin)=none
  rw [off]; rfl

private def publish (meter : Layout 128 frame) (extra : Layout scratchWidth frame)
    (truth : Fin frame) (f : Frame frame) :=
  let g := meter.put f ((embedding extra receipt).get f)
  fun j => if j=truth then g (extra.pin one) else g j

private def observe (meter : Layout 128 frame) (truth : Fin frame) (f : Frame frame) :=
  (ExecMeter.unpack (bits (meter.get f)),f truth)

private theorem publish_eq (meter : Layout 128 frame) (extra : Layout scratchWidth frame)
    (truth : Fin frame) (f : Frame frame) (off : before extra meter) (flag : meter.localPin truth=none) :
    observe meter truth (publish meter extra truth f) = result (extra.get f) := by
  have bits_ : meter.get (publish meter extra truth f)=(embedding extra receipt).get f := by
    funext i
    have dif : meter.pin i ≠ truth := by intro same; rw [←same,meter.read_pin] at flag;contradiction
    simp [publish,Layout.get,Layout.put,dif,meter.read_pin]
  rw [observe,bits_]
  simp only [result,publish,if_pos rfl,Layout.put,off one,embedding_get]
  rfl

private theorem finish (meter : Layout 128 frame) (extra : Layout scratchWidth frame)
    (truth : Fin frame) (f : Frame frame) (off : before extra meter) (flag : meter.localPin truth=none) :
    (run (.seq (extra.link checked) (.seq (copy (embedding extra receipt) meter)
      (copyBit truth (extra.pin one)))) f).map (observe meter truth) = expected (input.get (extra.get f)) := by
  have rOff : before (embedding extra receipt) meter := fun i => off (receipt.pin i)
  rw [←checked_eq (extra.get f),run,Layout.link_eq]
  cases done_ : run checked (extra.get f) with
  | none => rfl
  | some g =>
    simp only [Option.map_some,Option.bind_some,run,copy_eq _ _ _ rOff,copyBit_eq]
    exact congrArg some ((publish_eq meter extra truth (extra.put f g) off flag).trans (congrArg result (Layout.get_put ..)))

/-- Observe the counter words and truth pin after the IF arm. Raw
selector failure, insufficient funds and noncanonical values all reject. -/
theorem body_eq (bs cs : Nat) (short : 8≤bs) (store : Layout (StoreFrame.size bs cs) frame)
    (extra : Layout scratchWidth frame) (truth : Fin frame) (f : Frame frame)
    (off : before store extra) (flag : store.localPin truth=none) :
    let p := (ArithmeticCall.args bs cs short).left
    let meter := embedding store (StoreFrame.counters bs cs)
    (run (body bs cs short store extra truth) f).map (observe meter truth) =
      (evalSource p store (embedding extra xfer) f).bind (fun g =>
        expected (input.get (extra.get ((embedding extra old).put g (meter.get g))))) := by
  let p := (ArithmeticCall.args bs cs short).left
  let meter := embedding store (StoreFrame.counters bs cs)
  have src := outside_embedding extra xfer store off
  have mOff := separated store extra (StoreFrame.counters bs cs) old off
  have wOff : before extra meter := outside_embedding store _ extra (before_symm _ _ off)
  have mFlag : meter.localPin truth=none := by change (store.localPin truth).bind _=none; rw [flag];rfl
  dsimp only
  rw [body,run,evalSource_eq p store (embedding extra xfer) f src]
  cases evalSource p store (embedding extra xfer) f with
  | none => rfl
  | some g =>
    simp only [Option.bind_some,run,copy_eq _ _ _ mOff]
    exact finish meter extra truth _ wOff mFlag

end RegScript.NanoBase.ConditionFrame

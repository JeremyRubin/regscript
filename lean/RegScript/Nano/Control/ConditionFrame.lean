import RegScript.Nano.Arithmetic.Call
import RegScript.Nano.Arithmetic.Fuel
import RegScript.Nano.Values.ValueTest
import RegScript.Nano.Program.PortProgram

set_option maxRecDepth 8192
set_option exponentiation.threshold 8192

namespace RegScript.NanoBase.ConditionFrame
open OperandFrame CandidateProbe Std.Tactic.BVDecide

private def expression : BVExpr 131 := .append
  (ValueTest.condition (.var 3) (.var 0))
  (ArithmeticCharge.update false (.var 2) (.var 1) (.const 0) (.const 0)) rfl

private def circuit := Circuit.wordProgram expression
abbrev InputWidth := TransferWidth+128+8
def scratchWidth := InputWidth+131+circuit.size

private def input : Layout InputWidth scratchWidth := .slice 0 (by unfold scratchWidth;omega)
private def xfer : Layout TransferWidth scratchWidth := .slice 0 (by unfold scratchWidth InputWidth;omega)
private def old : Layout 128 scratchWidth := .slice TransferWidth (by unfold scratchWidth InputWidth;omega)
private def tag : Layout 8 scratchWidth := .slice (TransferWidth+128) (by unfold scratchWidth InputWidth;omega)
private def advice : Layout circuit.size scratchWidth := .slice (InputWidth+131) (by unfold scratchWidth;omega)
private def packet : Layout 131 scratchWidth := .slice InputWidth (by unfold scratchWidth;omega)
private def receipt : Layout 128 scratchWidth := .slice InputWidth (by unfold scratchWidth;omega)

private def row (i : Fin Width) : Fin InputWidth := ⟨i.val,by have := i.isLt;unfold InputWidth TransferWidth;omega⟩
private def costPin (i : Fin 64) : Fin InputWidth := ⟨Width+i.val,by have := i.isLt;unfold InputWidth TransferWidth;omega⟩
private def counter (i : Fin 128) : Fin InputWidth := ⟨TransferWidth+i.val,by have := i.isLt;unfold InputWidth;omega⟩

private def tagPin (i : Fin 8) : Fin InputWidth := ⟨TransferWidth+128+i.val,by have := i.isLt;unfold InputWidth;omega⟩

private def ports : Lean.RArray (PortProgram.Port InputWidth) :=
  .branch 2 (.branch 1 (.leaf ⟨Width,row⟩) (.leaf ⟨64,costPin⟩)) (.branch 3 (.leaf ⟨128,counter⟩) (.leaf ⟨8,tagPin⟩))

private def funded : Fin scratchWidth := packet.pin 128
private def takeYes : Fin scratchWidth := packet.pin 129
private def validWidth : Fin scratchWidth := packet.pin 130

private def compute : Body scratchWidth :=
  circuit.call input advice packet (PortProgram.wire ports)

private def checked : Body scratchWidth :=
  .seq compute (.branch funded (.branch validWidth .skip .reject) .reject)

private def copy (src dst : Layout n m) : Body m := src.load dst (fun i => .pin i) (List.finRange n)

private theorem copy_eq (src dst : Layout n m) (f : Frame m) (off : before src dst) :
    run (copy src dst) f = some (dst.put f (src.get f)) := Layout.load_all src dst off _ f

/-- The selector is metadata byte one. The circuit debits its bank read,
checks numeric IF width, and writes both the meter and truth flag. -/
def body (bs cs : Nat) (short : 8≤bs) (store : Layout (StoreFrame.size bs cs) frame)
    (extra : Layout scratchWidth frame) (truth : Fin frame) : Body frame :=
  let p := (ArithmeticCall.args bs cs short).left
  let meters := embedding store (StoreFrame.counters bs cs)
  .seq (source p store (embedding extra xfer))
    (.seq (copy meters (embedding extra old))
      (.seq (copy (embedding store (StoreFrame.instructionLayout bs cs 1)) (embedding extra tag))
        (.seq (extra.link checked) (.seq (copy (embedding extra receipt) meters) (copyBit truth (extra.pin takeYes))))))

private def assigned (u : Frame InputWidth) := PortProgram.assign u ports

private def expected (u : Frame InputWidth) := do
  let t ← ArithmeticCharge.expected false (ExecMeter.unpack (bits fun i => u (counter i))) (number u costPin) 0 0
  let b ← ReleaseControl.branchTruth (octet u tagPin) (ValueProgram.read (bits fun i => u (row i)))
  return (t,b)

private def result (g : Frame scratchWidth) := (ExecMeter.unpack (bits (receipt.get g)),g takeYes)

private theorem packetPart (g : Frame scratchWidth) : (bits (packet.get g)).extractLsb' 0 128 = bits (receipt.get g) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_extractLsb',show decide (i<128)=true from decide_eq_true hi,Bool.true_and,Nat.zero_add,
    bits_at _ (⟨i,by omega⟩ : Fin 131),bits_at _ ⟨i,hi⟩]
  rfl

private theorem outcome (f g : Frame scratchWidth) (answer : bits (packet.get g)=expression.eval (assigned (input.get f))) :
    (if g funded && g validWidth then some (result g) else none) = expected (input.get f) := by
  let a := assigned (input.get f)
  let expr : BVExpr 129 := ArithmeticCharge.update false (.var 2) (.var 1) (.const 0) (.const 0)
  let cond : BVExpr 2 := ValueTest.condition (.var 3) (.var 0)
  change bits (packet.get g)=cond.eval a ++ expr.eval a at answer
  have p0 : (bits (packet.get g)).extractLsb' 0 129 = expr.eval a := by rw [answer,BitVec.extractLsb'_append_eq_right]
  have p1 : (bits (packet.get g)).extractLsb' 129 2 = cond.eval a := by rw [answer,BitVec.extractLsb'_append_eq_left]
  have meter := ArithmeticCharge.update_eq false (.var 2) (.var 1) (.const 0) (.const 0) a
  have truth_ := ValueTest.condition_eq (.var 3) (.var 0) a
  rw [←show expr.eval a = _ from rfl,←p0,ExecMeter.answer] at meter
  rw [←show cond.eval a = _ from rfl,←p1,ValueTest.decode] at truth_
  have ok0 : ((bits (packet.get g)).extractLsb' 0 129).getLsbD 128 = g funded := by
    rw [BitVec.getLsbD_extractLsb']; exact congrArg (true && ·) (bits_at (packet.get g) (128 : Fin 131))
  have ok1 : ((bits (packet.get g)).extractLsb' 129 2).getLsbD 1 = g validWidth := by
    rw [BitVec.getLsbD_extractLsb']; exact congrArg (true && ·) (bits_at (packet.get g) (130 : Fin 131))
  have yes : ((bits (packet.get g)).extractLsb' 129 2).getLsbD 0 = g takeYes := by
    rw [BitVec.getLsbD_extractLsb']; exact congrArg (true && ·) (bits_at (packet.get g) (129 : Fin 131))
  rw [ok0,BitVec.extractLsb'_extractLsb'_of_le (by decide : 0+128≤129),packetPart] at meter
  rw [ok1,yes] at truth_
  change (if g funded then some (ExecMeter.unpack (bits (receipt.get g))) else none) =
    ArithmeticCharge.expected false (ExecMeter.unpack (bits fun i => input.get f (counter i))) (number (input.get f) costPin) 0 0 at meter
  change (if g validWidth then some (g takeYes) else none) =
    ReleaseControl.branchTruth (octet (input.get f) tagPin) (ValueProgram.read (bits fun i => input.get f (row i))) at truth_
  unfold expected
  change (if _ then some (result g) else none) =
    (ArithmeticCharge.expected false _ _ 0 0).bind (fun t => (ReleaseControl.branchTruth _ _).bind (fun b => some (t,b)))
  rw [←meter,←truth_]
  cases g funded <;> cases g validWidth <;> rfl

theorem checked_eq (f : Frame scratchWidth) :
    (run checked f).map result = expected (input.get f) := by
  obtain ⟨g,ran,proj,_⟩ := Circuit.call_eq expression input advice packet (PortProgram.wire ports) f (assigned (input.get f))
    (by intro i; have lower : ¬InputWidth+131≤i.val := by have := i.isLt;omega
        simp [input,advice,Layout.slice,lower] <;> rfl)
    (by intro i;simp [packet,advice,Layout.slice]) (PortProgram.wire_eq _ _)
  have answer : bits (packet.get g)=expression.eval (assigned (input.get f)) :=
    BitVec.eq_of_getLsbD_eq fun i hi => (bits_at _ ⟨i,hi⟩).trans (proj ⟨i,hi⟩)
  rw [←outcome f g answer,checked,run,show run compute f=some g from ran,Option.bind_some]
  cases h : g funded <;> cases j : g validWidth <;> simp [run,h,j]

private theorem separated (a : Layout k frame) (b : Layout m frame) (x : Layout l k) (y : Layout r m)
    (off : before a b) : before (embedding a x) (embedding b y) := by
  intro i; change ((b.localPin (a.pin (x.pin i))).bind y.localPin)=none
  rw [off]; rfl

private def publish (meter : Layout 128 frame) (extra : Layout scratchWidth frame)
    (truth : Fin frame) (f : Frame frame) :=
  let g := meter.put f ((embedding extra receipt).get f)
  fun j => if j=truth then g (extra.pin takeYes) else g j

def observe (meter : Layout 128 frame) (truth : Fin frame) (f : Frame frame) :=
  (ExecMeter.unpack (bits (meter.get f)),f truth)

/-- Run only the selected transfer. The private gate frame and both
published outputs have exactly the values written by the scalar body. -/
def evaluate (bs cs : Nat) (short : 8≤bs) (store : Layout (StoreFrame.size bs cs) frame)
    (extra : Layout scratchWidth frame) (truth : Fin frame) (f : Frame frame) : Option (Frame frame) := do
  let meter := embedding store (StoreFrame.counters bs cs)
  let g ← evalSource (ArithmeticCall.args bs cs short).left store (embedding extra xfer) f
  let h := (embedding extra old).put g (meter.get g)
  let k := (embedding extra tag).put h ((embedding store (StoreFrame.instructionLayout bs cs 1)).get h)
  let v ← run checked (extra.get k)
  return publish meter extra truth (extra.put k v)

theorem evaluate_eq (bs cs : Nat) (short : 8≤bs) (store : Layout (StoreFrame.size bs cs) frame)
    (extra : Layout scratchWidth frame) (truth : Fin frame) (f : Frame frame) (off : before store extra) :
    run (body bs cs short store extra truth) f=evaluate bs cs short store extra truth f := by
  let p := (ArithmeticCall.args bs cs short).left
  let meter := embedding store (StoreFrame.counters bs cs)
  have tagOff := separated store extra (StoreFrame.instructionLayout bs cs 1) tag off
  have a := outside_embedding extra xfer store off
  have b := separated store extra (StoreFrame.counters bs cs) old off
  have c := outside_embedding store (StoreFrame.counters bs cs) extra (before_symm _ _ off)
  have d : before (embedding extra receipt) (embedding store (StoreFrame.counters bs cs)) := fun i => c (receipt.pin i)
  rw [body,run,evalSource_eq p store (embedding extra xfer) f a]
  unfold evaluate
  cases evalSource p store (embedding extra xfer) f with
  | none => rfl
  | some g =>
    simp only [bind,Option.bind_some,run,copy_eq _ _ _ b,copy_eq _ _ _ tagOff,Layout.link_eq]
    let h := (embedding extra old).put g (meter.get g)
    cases run checked (extra.get ((embedding extra tag).put h ((embedding store (StoreFrame.instructionLayout bs cs 1)).get h))) with
    | none => rfl
    | some v => simp only [Option.map_some,Option.bind_some,copy_eq _ _ _ d,copyBit_eq];rfl

private theorem publish_eq (meter : Layout 128 frame) (extra : Layout scratchWidth frame)
    (truth : Fin frame) (f : Frame frame) (off : before extra meter) (flag : meter.localPin truth=none) :
    observe meter truth (publish meter extra truth f) = result (extra.get f) := by
  have bits_ : meter.get (publish meter extra truth f)=(embedding extra receipt).get f := by
    funext i
    have dif : meter.pin i ≠ truth := by intro same; rw [←same,meter.read_pin] at flag;contradiction
    simp [publish,Layout.get,Layout.put,dif,meter.read_pin]
  rw [observe,bits_]
  simp only [result,publish,if_pos rfl,Layout.put,off takeYes,embedding_get]
  rfl

private theorem finish (meter : Layout 128 frame) (extra : Layout scratchWidth frame)
    (truth : Fin frame) (f : Frame frame) (off : before extra meter) (flag : meter.localPin truth=none) :
    (run (.seq (extra.link checked) (.seq (copy (embedding extra receipt) meter)
      (copyBit truth (extra.pin takeYes)))) f).map (observe meter truth) = expected (input.get (extra.get f)) := by
  have rOff : before (embedding extra receipt) meter := fun i => off (receipt.pin i)
  rw [←checked_eq (extra.get f),run,Layout.link_eq]
  cases done_ : run checked (extra.get f) with
  | none => rfl
  | some g =>
    simp only [Option.map_some,Option.bind_some,run,copy_eq _ _ _ rOff,copyBit_eq]
    exact congrArg some ((publish_eq meter extra truth (extra.put f g) off flag).trans (congrArg result (Layout.get_put ..)))

/-- Observe the counter words and truth pin after the IF arm. Raw
selector failure, insufficient funds and invalid widths all reject. -/
theorem body_eq (bs cs : Nat) (short : 8≤bs) (store : Layout (StoreFrame.size bs cs) frame)
    (extra : Layout scratchWidth frame) (truth : Fin frame) (f : Frame frame)
    (off : before store extra) (flag : store.localPin truth=none) :
    let p := (ArithmeticCall.args bs cs short).left
    let meter := embedding store (StoreFrame.counters bs cs)
    (run (body bs cs short store extra truth) f).map (observe meter truth) =
      (evalSource p store (embedding extra xfer) f).bind (fun g =>
        let h := (embedding extra old).put g (meter.get g)
        expected (input.get (extra.get ((embedding extra tag).put h
          ((embedding store (StoreFrame.instructionLayout bs cs 1)).get h))))) := by
  let p := (ArithmeticCall.args bs cs short).left
  let meter := embedding store (StoreFrame.counters bs cs)
  have tagOff := separated store extra (StoreFrame.instructionLayout bs cs 1) tag off
  have src := outside_embedding extra xfer store off
  have mOff := separated store extra (StoreFrame.counters bs cs) old off
  have wOff : before extra meter := outside_embedding store _ extra (before_symm _ _ off)
  have mFlag : meter.localPin truth=none := by change (store.localPin truth).bind _=none; rw [flag];rfl
  dsimp only
  rw [body,run,evalSource_eq p store (embedding extra xfer) f src]
  cases evalSource p store (embedding extra xfer) f with
  | none => rfl
  | some g =>
    simp only [Option.bind_some,run,copy_eq _ _ _ mOff,copy_eq _ _ _ tagOff]
    exact finish meter extra truth _ wOff mFlag

/-- The conditional reader writes only its private transfer/decoder area,
the meter receipt and the chosen truth bit. -/
theorem outside (bs cs : Nat) (short : 8≤bs) (store : Layout (StoreFrame.size bs cs) m)
    (extra : Layout scratchWidth m) (truth : Fin m) (f g : Frame m) (off : before store extra)
    (ran : run (body bs cs short store extra truth) f=some g) (j : Fin m)
    (scratch : extra.localPin j=none) (free : (embedding store (StoreFrame.counters bs cs)).localPin j=none)
    (skip : j≠truth) : g j=f j := by
  let p := (ArithmeticCall.args bs cs short).left
  let meter := embedding store (StoreFrame.counters bs cs)
  let dest := embedding extra xfer
  have tagOff := separated store extra (StoreFrame.instructionLayout bs cs 1) tag off
  have src := outside_embedding extra xfer store off
  have met := separated store extra (StoreFrame.counters bs cs) old off
  have output : before (embedding extra receipt) meter := fun i =>
    outside_embedding store (StoreFrame.counters bs cs) extra (before_symm _ _ off) (receipt.pin i)
  rw [body,run,OperandFrame.source_eq p store dest f src] at ran
  cases q : (selector p (number (store.get f) p.selector)).eval (store.get f) with
  | none => rw [q] at ran;contradiction
  | some pair =>
    have skipDest : dest.localPin j=none := by simp [dest,embedding,scratch]
    have skipTag : (embedding extra tag).localPin j=none := by simp [embedding,scratch]
    have skipOld : (embedding extra old).localPin j=none := by simp [embedding,scratch]
    simp only [q,Option.map_some,Option.bind_some,run,copy_eq _ _ _ met,copy_eq _ _ _ tagOff,Layout.link_eq] at ran
    simp only [Option.bind_eq_some_iff,Option.map_eq_some_iff] at ran
    obtain ⟨_,⟨x,_,rfl⟩,_,copied,published⟩ := ran
    rw [copy_eq _ _ _ output,Option.some.injEq] at copied
    subst_vars
    rw [copyBit_eq,Option.some.injEq] at published
    rw [←published]
    change meter.localPin j=none at free
    simp [Layout.put,skip,free,scratch,skipTag,skipOld,skipDest]

private theorem unchanged (r : Layout n frame) (w : Layout k frame) (f : Frame frame) (v : Frame k)
    (off : before r w) : r.get (w.put f v) = r.get f := by
  funext i; simp [Layout.get,Layout.put,off i]

private def model (sel : UInt8) (s : Frame n) (meter : Frame 128) (q : Transfer n) := do
  let c ← ArithmeticCharge.expected false (ExecMeter.unpack (bits meter)) q.2.toNat 0 0
  let yes ← ReleaseControl.branchTruth sel (rowValue s q.1)
  return (c,yes)

private theorem prepared (s : Frame n) (q : Transfer n) (meter : Layout 128 frame) (extra : Layout scratchWidth frame)
    (src : Layout 8 frame) (f : Frame frame) (off : before meter extra) (apart : before src extra) :
    let g := (embedding extra xfer).put f (materialize s q)
    let h := (embedding extra old).put g (meter.get g)
    let k := (embedding extra tag).put h (src.get h)
    expected (input.get (extra.get k))=model ⟨bits (src.get f)⟩ s (meter.get f) q := by
  let g := (embedding extra xfer).put f (materialize s q)
  let h := (embedding extra old).put g (meter.get g)
  let k := (embedding extra tag).put h (src.get h)
  let u := input.get (extra.get k)
  have xTag : before xfer tag := by
    intro i; have low : ¬TransferWidth+128≤i.val := by have := i.isLt; omega
    simp [xfer,tag,Layout.slice,low]
  have mTag : before old tag := by
    intro i; have low : ¬TransferWidth+128≤TransferWidth+i.val := by have := i.isLt; omega
    simp [old,tag,Layout.slice,low]
  have key : (embedding extra tag).get k = src.get f := by
    dsimp only [k,h,g]
    rw [Layout.get_put,unchanged _ _ _ _ (outside_embedding extra old src apart),
      unchanged _ _ _ _ (outside_embedding extra xfer src apart)]
  have byteEq : octet u tagPin = ⟨bits (src.get f)⟩ := by
    have inputs : (fun i => u (tagPin i)) = src.get f := by
      funext i; simpa [u,tagPin,input,tag,Layout.get,Layout.slice,embedding] using congrFun key i
    unfold octet; rw [inputs]
  have separate_ : before xfer old := by
    intro i;have low : ¬TransferWidth≤i.val := Nat.not_le_of_lt i.isLt
    simp [xfer,old,Layout.slice,low]
  have keep : (embedding extra xfer).get k=materialize s q := by
    dsimp only [k,h]; rw [unchanged _ _ _ _ (embedding_before extra xfer tag xTag),unchanged _ _ _ _ (embedding_before extra xfer old separate_)]
    exact Layout.get_put ..
  have count_ : (embedding extra old).get k = meter.get f := by
    dsimp only [k,h]; rw [unchanged _ _ _ _ (embedding_before extra old tag mTag),Layout.get_put]; exact unchanged _ _ _ _ (outside_embedding extra xfer meter off)
  have count : (fun i => u (counter i))=meter.get f := by
    funext i; simpa [u,counter,input,old,Layout.get,Layout.slice,embedding] using congrFun count_ i
  have amount : number u costPin=q.2.toNat := by
    apply number_of _ _ _ q.2.toNat_lt
    intro i
    exact (congrFun keep ⟨Width+i.val,by have := i.isLt; unfold TransferWidth;omega⟩).trans (transfer_charge s q i)
  have rows : (fun i => u (row i)) = fun i => (q.1 i).read s := by
    apply Eq.trans _ (transfer_row s q)
    exact funext fun i => congrFun keep ⟨i.val,Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right ..)⟩
  have value : ValueProgram.read (bits fun i => u (row i))=rowValue s q.1 := by rw [rows]; exact ValueProgram.read_frame _
  change expected u=_
  simp only [expected,model,count,amount,value,byteEq]

theorem selected_eq (bs cs : Nat) (short : 8≤bs) (store : Layout (StoreFrame.size bs cs) frame)
    (extra : Layout scratchWidth frame) (truth : Fin frame) (f : Frame frame)
    (off : before store extra) (flag : store.localPin truth=none) :
    let p := (ArithmeticCall.args bs cs short).left
    let meter := embedding store (StoreFrame.counters bs cs)
    (run (body bs cs short store extra truth) f).map (observe meter truth) =
      (selected p (store.get f)).bind (model (octet (store.get f) p.selector) (store.get f) (meter.get f)) := by
  let p := (ArithmeticCall.args bs cs short).left
  let meter := embedding store (StoreFrame.counters bs cs)
  have counterOff : before meter extra := fun i => off ((StoreFrame.counters bs cs).pin i)
  dsimp only
  rw [body_eq bs cs short store extra truth f off flag]
  change ((selected p (store.get f)).map (fun q => (embedding extra xfer).put f (materialize (store.get f) q))).bind _ = _
  cases selected p (store.get f) with
  | none => rfl
  | some q =>
    exact prepared (store.get f) q meter extra (embedding store (StoreFrame.instructionLayout bs cs 1)) f counterOff
      (fun i => off ((StoreFrame.instructionLayout bs cs 1).pin i))

private theorem debit_eq (st : ReleaseMachine.State) (n : Nat) (budget : st.remaining<2^32) :
    ArithmeticCharge.expected false (ExecMeter.ofState st) n 0 0 =
      (ReleaseMachine.debit n st).map (fun q => ExecMeter.ofState q.2) := by
  rw [ArithmeticCharge.expected_state _ _ _ _ _ budget]
  simp only [ArithmeticCharge.paid,Bool.toNat_false,Nat.add_zero]
  cases ReleaseMachine.debit n st with
  | none => rfl
  | some q => obtain ⟨_,t⟩ := q; rfl

/-- Match both public IF outputs to the actual release source and its
numeric condition. A charged bank value can still fail the width check. -/
theorem source_eq (bs cs : Nat) (short : 8≤bs) (store : Layout (StoreFrame.size bs cs) frame)
    (extra : Layout scratchWidth frame) (truth : Fin frame) (f : Frame frame)
    (off : before store extra) (flag : store.localPin truth=none)
    (st : ReleaseMachine.State) (ord : Option Nat) (sel : UInt8) (budget : st.remaining<2^32)
    (holds : Holds (ArithmeticCall.args bs cs short).left (store.get f) st ord)
    (wire : number (store.get f) (ArithmeticCall.args bs cs short).left.selector=sel.toNat)
    (count : ExecMeter.unpack (bits ((embedding store (StoreFrame.counters bs cs)).get f)) = ExecMeter.ofState st) :
    (run (body bs cs short store extra truth) f).map (observe (embedding store (StoreFrame.counters bs cs)) truth) =
      (ReleaseMachine.source ord sel st).bind (fun r => (ReleaseControl.branchTruth sel r.1).map (fun b => (ExecMeter.ofState r.2,b))) := by
  let p := (ArithmeticCall.args bs cs short).left
  let s := store.get f
  have physical : (selected p s).bind (charged s st)=ReleaseMachine.source ord sel st := by
    unfold selected;rw [wire];exact selector_eq p s st ord holds sel
  rw [selected_eq bs cs short store extra truth f off flag,←physical]
  have tagEq : octet s p.selector = sel := UInt8.toNat_inj.mp wire
  rw [tagEq]
  cases hx : selected p s with
  | none => rfl
  | some q =>
    change model sel s _ q = (charged s st q).bind _
    unfold model charged
    rw [count,debit_eq st _ budget]
    cases ReleaseMachine.debit q.2.toNat st with
    | none => rfl
    | some t =>
      change (ReleaseControl.branchTruth sel (rowValue s q.1)).bind _ = (ReleaseControl.branchTruth sel (rowValue s q.1)).map _
      cases ReleaseControl.branchTruth sel (rowValue s q.1) <;> rfl

end RegScript.NanoBase.ConditionFrame

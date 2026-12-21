import RegScript.Nano.Ordinary.Packet
import RegScript.Nano.Arithmetic.Call

set_option maxRecDepth 8192

namespace RegScript.NanoBase.OrdinaryFrame
open OperandFrame

abbrev InputWidth := TransferWidth+TransferWidth+128

/-- Proofs about the surrounding store use the circuit size without
unfolding the selected gate graph. -/
private opaque gates (op : OrdinaryRow.Op) : {n : Nat // n=(OrdinaryRow.circuit op).size} := ⟨_,rfl⟩
def width (op : OrdinaryRow.Op) := InputWidth+OrdinaryRow.PacketWidth+(gates op).val

def args (op : OrdinaryRow.Op) : Layout InputWidth (width op) := .slice 0 (by unfold width;omega)
def left (op : OrdinaryRow.Op) : Layout TransferWidth (width op) := .slice 0 (by unfold width InputWidth;omega)
def right (op : OrdinaryRow.Op) : Layout TransferWidth (width op) := .slice TransferWidth (by unfold width InputWidth;omega)
def old (op : OrdinaryRow.Op) : Layout 128 (width op) := .slice (TransferWidth+TransferWidth) (by unfold width InputWidth;omega)
def out (op : OrdinaryRow.Op) : Layout OrdinaryRow.PacketWidth (width op) := .slice InputWidth (by unfold width;omega)
def row (op : OrdinaryRow.Op) : Layout Width (width op) := .slice (InputWidth+129) (by unfold width OrdinaryRow.PacketWidth Width ValueProgram.Width;omega)
def next (op : OrdinaryRow.Op) : Layout 128 (width op) := .slice InputWidth (by unfold width OrdinaryRow.PacketWidth;omega)
private def scratch (op : OrdinaryRow.Op) : Layout (OrdinaryRow.circuit op).size (width op) :=
  .slice (InputWidth+OrdinaryRow.PacketWidth) (by unfold width;rw [(gates op).property];exact Nat.le_refl _)

def ports : OrdinaryRow.Inputs InputWidth where
  left i := ⟨i.val,by have bound := i.isLt;unfold InputWidth TransferWidth Width;change _ < BankProgram.bits 520 at bound;omega⟩
  right i := ⟨TransferWidth+i.val,by have bound := i.isLt;unfold InputWidth TransferWidth Width;change _ < BankProgram.bits 520 at bound;omega⟩
  leftCost i := ⟨Width+i.val,by have := i.isLt;unfold InputWidth TransferWidth;omega⟩
  rightCost i := ⟨TransferWidth+Width+i.val,by have := i.isLt;unfold InputWidth TransferWidth;omega⟩
  counters i := ⟨TransferWidth+TransferWidth+i.val,by have := i.isLt;unfold InputWidth;omega⟩

def calculate (op : OrdinaryRow.Op) := OrdinaryRow.call op ports (args op) (scratch op) (out op)

theorem calculate_eq (op : OrdinaryRow.Op) (f : Frame (width op))
    (hx : (ValueProgram.read (CandidateProbe.bits fun i => (args op).get f (ports.left i))).length≤520)
    (hy : OrdinaryRow.binary op=true → (ValueProgram.read (CandidateProbe.bits fun i => (args op).get f (ports.right i))).length≤520) :
    (run (calculate op) f).bind (fun g => OrdinaryRow.observe (CandidateProbe.bits ((out op).get g))) =
      OrdinaryRow.expected op ports ((args op).get f) := by
  apply OrdinaryRow.call_eq op _ _ _ _ f hx hy
  · intro i
    have low : ¬ InputWidth+OrdinaryRow.PacketWidth≤i.val := by have := i.isLt;omega
    simp [args,scratch,Layout.slice,low]
  · intro i;simp [out,scratch,Layout.slice]

theorem calculate_present (op : OrdinaryRow.Op) (f g : Frame (width op))
    (writes : OrdinaryRow.writes op=true) (ran : run (calculate op) f=some g) : (row op).get g live=true := by
  have full := OrdinaryRow.call_present op ports (args op) (scratch op) (out op) f g
  have pos : (row op).pin live=(out op).pin 129 := by apply Fin.ext;change InputWidth+129+0=InputWidth+129;omega
  change g ((row op).pin live)=true
  rw [pos]
  apply full _ _ writes ran
  · intro i; have low : ¬ InputWidth+OrdinaryRow.PacketWidth≤i.val := by have := i.isLt;omega
    simp [args,scratch,Layout.slice,low]
  · intro i;simp [out,scratch,Layout.slice]

private def copy (from_ to_ : Layout n m) : Body m := from_.load to_ (fun i => .pin i) (List.finRange n)
private theorem copy_eq (from_ to_ : Layout n m) (f : Frame m) (off : before from_ to_) :
    run (copy from_ to_) f=some (to_.put f (from_.get f)) := Layout.load_all from_ to_ off _ f

def writer (op : OrdinaryRow.Op) (bs cs : Nat) (stack : 0<bs) (store : Layout (StoreFrame.size bs cs) m)
    (temp : Layout (width op) m) := ((StoreFrame.store bs cs).embed store).writer stack (embedding temp (row op))
      (store.pin ∘ StoreFrame.instructionByte bs cs 3)

/-- The result and updated meter are computed before the destination
write. An aliased destination always sees the original input rows. -/
def body (op : OrdinaryRow.Op) (bs cs : Nat) (short : 8≤bs) (store : Layout (StoreFrame.size bs cs) m)
    (temp : Layout (width op) m) : Body m :=
  let p := ArithmeticCall.args bs cs short
  let meter := embedding store (StoreFrame.counters bs cs)
  .seq (source p.left store (embedding temp (left op)))
    (.seq (if OrdinaryRow.binary op then source p.right store (embedding temp (right op)) else .skip)
    (.seq (copy meter (embedding temp (old op)))
    (.seq (temp.link (calculate op))
    (.seq (if OrdinaryRow.writes op then write (writer op bs cs (by omega) store temp) else .skip) (copy (embedding temp (next op)) meter)))))

def steps (a b c d e g : Frame m → Option (Frame m)) (f : Frame m) :=
  (a f).bind fun x => (b x).bind fun y => (c y).bind fun z => (d z).bind fun u => (e u).bind g

private theorem ordered (a b c d e g : Body m) (f : Frame m) :
    run (.seq a (.seq b (.seq c (.seq d (.seq e g))))) f =
      steps (run a) (run b) (run c) (run d) (run e) (run g) f := rfl

private theorem replaceSteps {a b c d e g aa bb cc dd ee gg : Frame m → Option (Frame m)} (f : Frame m)
    (ha : a=aa) (hb : b=bb) (hc : c=cc) (hd : d=dd) (he : e=ee) (hg : g=gg) :
    steps a b c d e g f=steps aa bb cc dd ee gg f := by subst aa;subst bb;subst cc;subst dd;subst ee;subst gg;rfl

private theorem sep (a : Layout k m) (b : Layout n m) (x : Layout u k) (y : Layout v n)
    (off : before a b) : before (embedding a x) (embedding b y) := by
  intro i;change ((b.localPin (a.pin (x.pin i))).bind y.localPin)=none;rw [off];rfl

attribute [local irreducible] calculate writer source write OrdinaryRow.circuit evalSource evalWrite

set_option maxHeartbeats 900000 in
theorem body_eq (op : OrdinaryRow.Op) (bs cs : Nat) (short : 8≤bs) (store : Layout (StoreFrame.size bs cs) m)
    (temp : Layout (width op) m) (f : Frame m) (off : before store temp) :
    let p := ArithmeticCall.args bs cs short
    let meter := embedding store (StoreFrame.counters bs cs)
    run (body op bs cs short store temp) f =
      steps (evalSource p.left store (embedding temp (left op)))
        (if OrdinaryRow.binary op then evalSource p.right store (embedding temp (right op)) else some)
        (fun g => some ((embedding temp (old op)).put g (meter.get g)))
        (fun g => (run (calculate op) (temp.get g)).map (temp.put g))
        (if OrdinaryRow.writes op then evalWrite (writer op bs cs (by omega) store temp) else some)
        (fun g => some (meter.put g ((embedding temp (next op)).get g))) f := by
  let p := ArithmeticCall.args bs cs short
  let meter := embedding store (StoreFrame.counters bs cs)
  let w := writer op bs cs (show 0<bs by omega) store temp
  have l := outside_embedding temp (left op) store off
  have r := outside_embedding temp (right op) store off
  have prior := sep store temp (StoreFrame.counters bs cs) (old op) off
  have after_ := sep temp store (next op) (StoreFrame.counters bs cs) (before_symm _ _ off)
  have apart : WriteApart w := by
    unfold w writer
    exact StoreFrame.writer_apart bs cs (by omega) store (embedding temp (row op))
      (fun i => (before_symm _ _ off) ((row op).pin i)) _
  dsimp only
  unfold body
  rw [ordered]
  apply replaceSteps
  · exact funext (fun f => evalSource_eq p.left store _ f l)
  · split
    · exact funext (fun f => evalSource_eq p.right store _ f r)
    · rfl
  · exact funext (fun f => copy_eq meter _ f prior)
  · exact funext (fun f => Layout.link_eq temp (calculate op) f)
  · split
    · exact funext (fun f => evalWrite_eq w f apart.valueReg apart.slots)
    · rfl
  · exact funext (fun f => copy_eq _ meter f after_)

private def evaluate (op : OrdinaryRow.Op) (bs cs : Nat) (short : 8≤bs) (store : Layout (StoreFrame.size bs cs) m)
    (temp : Layout (width op) m) (f : Frame m) : Option (Frame m) :=
  let p := ArithmeticCall.args bs cs short
  let meter := embedding store (StoreFrame.counters bs cs)
  steps (evalSource p.left store (embedding temp (left op)))
    (if OrdinaryRow.binary op then evalSource p.right store (embedding temp (right op)) else some)
    (fun g => some ((embedding temp (old op)).put g (meter.get g)))
    (fun g => (OrdinaryRow.execute op ports (args op) (scratch op) (out op) (temp.get g)).map (temp.put g))
    (if OrdinaryRow.writes op then evalWrite (writer op bs cs (by omega) store temp) else some)
    (fun g => some (meter.put g ((embedding temp (next op)).get g))) f

/-- Preserve every produced gate pin while evaluating only the selected
source and destination routes. The local gate array survives publication. -/
def execute (op : OrdinaryRow.Op) (bs cs : Nat) (short : 8≤bs) (store : Layout (StoreFrame.size bs cs) m)
    (temp : Layout (width op) m) (_off : before store temp) (f : Frame m) := run (body op bs cs short store temp) f

private def executeImpl (op : OrdinaryRow.Op) (bs cs : Nat) (short : 8≤bs) (store : Layout (StoreFrame.size bs cs) m)
    (temp : Layout (width op) m) (_off : before store temp) (f : Frame m) := evaluate op bs cs short store temp f

@[csimp] private theorem execute_impl : @execute = @executeImpl := by
  funext m op bs cs short store temp off f
  rw [execute,body_eq op bs cs short store temp f off]
  unfold executeImpl evaluate
  apply replaceSteps _ rfl rfl rfl _ rfl rfl
  funext g
  apply congrArg (Option.map (temp.put g))
  unfold calculate
  apply OrdinaryRow.execute_eq
  · intro i
    have low : ¬ InputWidth+OrdinaryRow.PacketWidth≤i.val := by have := i.isLt;omega
    simp [args,scratch,Layout.slice,low]
  · intro i;simp [out,scratch,Layout.slice]

end RegScript.NanoBase.OrdinaryFrame

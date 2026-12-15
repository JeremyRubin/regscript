import RegScript.NanoMeteredArithmetic
import RegScript.NanoArithmeticCall
import RegScript.NanoArithmeticFuel

set_option maxRecDepth 8192

namespace RegScript.NanoBase.MeteredCall
open OperandFrame ArithmeticCall MeteredArithmetic ReleaseMachine CandidateProbe

abbrev Size (bs cs : Nat) (enter : Bool) :=
  MeteredArithmetic.Size (StoreFrame.size bs cs) extent extent enter

def window (bs cs : Nat) (short : 8≤bs) (enter : Bool) : Body (Size bs cs enter) :=
  MeteredArithmetic.body enter (args bs cs short) (StoreFrame.counterResult bs cs)
    (StoreFrame.store bs cs) (by omega) (StoreFrame.instructionByte bs cs 3) (StoreFrame.instructionByte bs cs 4)

def start (bs cs : Nat) (st : State) (a : Args) (ord : Option Nat) : Frame (Size bs cs enter) :=
  caller.put (fun _ => false) (initial bs cs st a ord)

def readCounters (bs cs : Nat) (f : Frame (Size bs cs enter)) :=
  ChargeFrame.counters (meter (StoreFrame.counterResult bs cs)) f

def recover (enter : Bool) (st : State) (c : ExecMeter.Counters) : State :=
  {st with remaining := c.remaining.toNat, dispatched := st.dispatched+enter.toNat}

theorem recover_paid (enter : Bool) (st t : State) (x y w : Nat) (bound : st.remaining < 2^32)
    (h : ArithmeticCharge.paid st enter x y w = some t) : recover enter st (ExecMeter.ofState t) = t := by
  simp only [ArithmeticCharge.paid,debit,bind] at h
  split at h <;> try contradiction
  cases h
  simp [recover,ExecMeter.ofState,UInt32.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt (Nat.sub_le ..) bound)]

private theorem old_eq (bs cs : Nat) (st : State) (a : Args) (ord : Option Nat) (f : Frame (FrameSize bs cs))
    (old : ArithmeticFrame.state.get f=grid bs cs st a ord) :
    initialCounters (StoreFrame.counterResult bs cs) f = ExecMeter.ofState st := by
  unfold initialCounters
  rw [old]
  have eq : (fun i : Fin 128 => grid bs cs st a ord ((StoreFrame.counterResult bs cs).pin ⟨i.val,by have := i.isLt; omega⟩)) =
      (StoreFrame.counters bs cs).get (grid bs cs st a ord) := rfl
  rw [eq,grid,StoreFrame.counters_eq,ExecMeter.unpack_encode]

private def writing (bs cs : Nat) (stack : 0<bs) :=
  ArithmeticFrame.publish (machine bs cs) stack (atByte bs cs 3) (atByte bs cs 4)

private def writer (bs cs : Nat) (stack : 0<bs) :=
  (machine bs cs).writer stack ArithmeticFrame.low (atByte bs cs 3)

def observe (enter : Bool) (bs cs : Nat) (stack : 0<bs) (st : State) (f : Frame (Size bs cs enter)) :=
  ((),snapshot (writer bs cs stack) (caller.get f) (recover enter st (readCounters bs cs f)))

private theorem counter_bits (bs cs : Nat) (f : Frame (Size bs cs enter)) :
    readCounters bs cs f = ExecMeter.unpack (bits ((StoreFrame.counters bs cs).get (ArithmeticFrame.state.get (caller.get f)))) := by
  apply congrArg ExecMeter.unpack
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_extractLsb',show decide (i<128) = true from decide_eq_true hi,Bool.true_and,Nat.zero_add,
    bits_at _ ⟨i,by omega⟩,bits_at _ ⟨i,hi⟩]
  rfl

private theorem after_publish (bs cs : Nat) (stack : 0<bs) (f : Frame (Size bs cs enter))
    (u : Frame (FrameSize bs cs)) (h : run (writing bs cs stack) (caller.get f) = some u) :
    readCounters bs cs (caller.put f u) = readCounters bs cs f := by
  rw [counter_bits,counter_bits,Layout.get_put]
  apply congrArg ExecMeter.unpack
  apply congrArg bits
  funext i
  let j : Fin 129 := ⟨i.val,by have := i.isLt; omega⟩
  have free := StoreFrame.stable_pin (s:=StoreFrame.store bs cs) ArithmeticFrame.state stack ArithmeticFrame.low
    (atByte bs cs 3) ((StoreFrame.counterResult bs cs).pin j) (StoreFrame.counter_free ⟨0,stack⟩ cs j)
  exact ArithmeticFrame.publish_other (machine bs cs) stack (atByte bs cs 3) (atByte bs cs 4) _ u _
    (lower_apart ..) (upper_apart ..) free h

private def finish (enter : Bool) (bs cs : Nat) (stack : 0<bs) (st : State) (f : Frame (Size bs cs enter)) :=
  (run (charge enter (StoreFrame.counterResult bs cs)) f).bind fun g =>
    (run (writing bs cs stack) (caller.get g)).map fun u => observe enter bs cs stack st (caller.put g u)

def model (enter : Bool) (bs cs : Nat) (st : State) (f : Frame (FrameSize bs cs)) := do
  let t ← ArithmeticCharge.paid st enter (cost ArithmeticFrame.first f) (cost ArithmeticFrame.second f) (f ArithmeticFrame.wide).toNat
  ArithmeticFrame.writeResults (number f (atByte bs cs 3)) (number f (atByte bs cs 4))
    (ValueALU.packet (bits (ArithmeticFrame.packet.get f))) t

private theorem before_packet (bs cs : Nat) : before (ArithmeticFrame.packet (n:=StoreFrame.size bs cs) (nx:=extent) (ny:=extent)) ArithmeticFrame.state := by
  intro i; simp [ArithmeticFrame.packet,ArithmeticFrame.state,Layout.slice,ArithmeticFrame.Args]; omega

private theorem inner_eq (s : Layout m n) (c : Layout k m) (a b : Frame n)
    (h : ∀ j, (embedding s c).localPin j=none → b j=a j) (j : Fin m) (off : c.localPin j=none) :
    s.get b j = s.get a j := h (s.pin j) (by simp [embedding,s.read_pin,off])

private theorem adjacent_eq (s : Layout m n) (c : Layout k m) (p : Layout v n) (a b : Frame n)
    (h : ∀ j, (embedding s c).localPin j=none → b j=a j) (off : before p s) :
    p.get b = p.get a := by
  funext i
  exact h (p.pin i) (by simp [embedding,off i])

private theorem relocated (bs cs : Nat) (f g : Frame (Size bs cs enter)) (h : run (charge enter (StoreFrame.counterResult bs cs)) f = some g) :
    (∀ j, (StoreFrame.counterResult bs cs).localPin j = none →
      ArithmeticFrame.state.get (caller.get g) j = ArithmeticFrame.state.get (caller.get f) j) ∧
    ArithmeticFrame.packet.get (caller.get g) = ArithmeticFrame.packet.get (caller.get f) := by
  let s := ArithmeticFrame.state (n:=StoreFrame.size bs cs) (nx:=extent) (ny:=extent)
  let c := StoreFrame.counterResult bs cs
  have kept := preserved enter c f g h
  exact ⟨inner_eq s c (caller.get f) (caller.get g) kept,
    adjacent_eq s c _ (caller.get f) (caller.get g) kept (before_packet bs cs)⟩

private theorem unchanged (st t : State) (enter : Bool) (x y w : Nat)
    (h : ArithmeticCharge.paid st enter x y w = some t) :
    st.registers=t.registers ∧ st.banks=t.banks := by
  simp only [ArithmeticCharge.paid,debit,bind] at h
  split at h <;> try contradiction
  cases h
  exact ⟨rfl,rfl⟩

private theorem pinNumber (a b : Frame n) (layout : Layout m n) (q : Fin 8 → Fin m)
    (eq : ∀ j, (layout.get a) (q j) = (layout.get b) (q j)) :
    number a (layout.pin ∘ q) = number b (layout.pin ∘ q) :=
  congrArg (fun v : Frame 8 => (bits v).toNat) (funext eq)

private theorem address_eq (bs cs : Nat) (f g : Frame (Size bs cs enter))
    (ok : run (charge enter (StoreFrame.counterResult bs cs)) f = some g) (i : Fin 16) :
    number (caller.get g) (atByte bs cs i) = number (caller.get f) (atByte bs cs i) := by
  have pins := fun j => (relocated bs cs f g ok).1 (StoreFrame.instructionByte bs cs i j)
    (StoreFrame.counter_instruction bs cs i j)
  exact pinNumber (caller.get g) (caller.get f) (ArithmeticFrame.state (n:=StoreFrame.size bs cs) (nx:=extent) (ny:=extent)) _ pins

private theorem observed_writes (bs cs : Nat) (stack : 0<bs) (st t : State)
    (g : Frame (Size bs cs enter)) (original : recover enter st (readCounters bs cs g) = t) :
    (run (writing bs cs stack) (caller.get g)).map (fun u => observe enter bs cs stack st (caller.put g u)) =
      commitRows bs cs stack t (caller.get g) := by
  change _ = (run (writing bs cs stack) (caller.get g)).map _
  cases hx : run (writing bs cs stack) (caller.get g) with
  | none => rfl
  | some u =>
    simp only [Option.map_some,observe,Layout.get_put,after_publish bs cs stack g u hx,original]
    rfl

attribute [local irreducible] ValueALU.circuit selected rowValue ValueALU.reference
private theorem finish_eq (enter : Bool) (bs cs : Nat) (stack : 0<bs) (st : State)
    (f : Frame (Size bs cs enter)) (ok : StoreHolds (StoreFrame.store bs cs) (ArithmeticFrame.state.get (caller.get f)) st)
    (old : initialCounters (StoreFrame.counterResult bs cs) (caller.get f) = ExecMeter.ofState st) (bounded : st.remaining < 2^32) :
    finish enter bs cs stack st f = model enter bs cs st (caller.get f) := by
  let x := cost ArithmeticFrame.first (caller.get f)
  let y := cost ArithmeticFrame.second (caller.get f)
  let w := ((caller.get f) ArithmeticFrame.wide).toNat
  have payment := charge_eq enter (StoreFrame.counterResult bs cs) f
  rw [old,ArithmeticCharge.expected_state _ _ _ _ _ bounded] at payment
  change (run (charge enter (StoreFrame.counterResult bs cs)) f).map (readCounters bs cs) =
    (ArithmeticCharge.paid st enter x y w).map ExecMeter.ofState at payment
  unfold finish model
  cases hp : ArithmeticCharge.paid st enter x y w with
  | none =>
    cases hg : run (charge enter (StoreFrame.counterResult bs cs)) f with
    | none => simp only [bind,Option.bind_none]
    | some g => simp [hp,hg] at payment
  | some t =>
    cases hg : run (charge enter (StoreFrame.counterResult bs cs)) f with
    | none => simp [hp,hg] at payment
    | some g =>
      rw [hp,hg,Option.map_some,Option.map_some] at payment
      have ct := Option.some.inj payment
      have observed := (congrArg (recover enter st) ct).trans (recover_paid enter st t x y w bounded hp)
      have moved := relocated bs cs f g hg
      have stored := StoreFrame.after_counters bs cs _ _ st ok moved.1
      have data := unchanged st t enter x y w hp
      have live := preservedStore stored t data.1 data.2
      simp only [bind,Option.bind_some]
      rw [observed_writes bs cs stack st t g observed,commitRows_eq _ _ _ _ _ (live.embed _ _),
        address_eq bs cs f g hg 3,address_eq bs cs f g hg 4,moved.2]

private theorem map_three (x : Option α) (k : α → Option β) (l : β → Option γ)
    (put : β → γ → δ) (out : δ → ε) :
    (do let a ← x; let b ← k a; let c ← l b; return put b c).map out =
    x.bind (fun a => (k a).bind fun b => (l b).map (fun c => out (put b c))) := by
  cases x with
  | none => rfl
  | some a =>
    cases y : k a with
    | none => simp [bind,y]
    | some b => cases z : l b <;> simp [bind,y,z]

private theorem retained (p : ArithmeticFrame.Inputs n cells) (s : Frame n) (v)
    (h : some v = ArithmeticFrame.result p s) : v.1=s := by
  unfold ArithmeticFrame.result at h
  cases x : ArithmeticFrame.inputs p s with
  | none => simp [x] at h
  | some pair => rw [x] at h; exact congrArg Prod.fst (Option.some.inj h)

/-- A mounted arithmetic instruction may start with arbitrary scratch and
padding. The proof only reads the represented store and the meter. -/
theorem observed (bs cs : Nat) (short : 8≤bs) (enter : Bool) (st : State) (f : Frame (Size bs cs enter))
    (stored : StoreHolds (StoreFrame.store bs cs) (ArithmeticFrame.state.get (caller.get f)) st)
    (old : initialCounters (StoreFrame.counterResult bs cs) (caller.get f)=ExecMeter.ofState st)
    (bounded : st.remaining<2^32) :
    (run (window bs cs short enter) f).map (observe enter bs cs (by omega) st) =
      (run (ArithmeticFrame.body extent extent (args bs cs short)) (caller.get f)).bind (model enter bs cs st) := by
  let p := args bs cs short
  let s := ArithmeticFrame.state.get (caller.get f)
  have captured := captures bs cs short (caller.get f)
  unfold window
  rw [MeteredArithmetic.run_eq,map_three]
  change (run (ArithmeticFrame.body extent extent p) (caller.get f)).bind
    (fun u => finish enter bs cs (by omega) st (caller.put f u)) = _
  cases h : run (ArithmeticFrame.body extent extent p) (caller.get f) with
  | none => rfl
  | some u =>
    have found : some (ArithmeticFrame.observe u)=ArithmeticFrame.result p s := by
      change (run (ArithmeticFrame.body extent extent p) (caller.get f)).map ArithmeticFrame.observe = _ at captured
      rw [h,Option.map_some] at captured;exact captured
    have same : ArithmeticFrame.state.get u=s := retained p s _ found
    have meterEq : initialCounters (StoreFrame.counterResult bs cs) u = ExecMeter.ofState st := by
      unfold initialCounters;rw [same];exact old
    simpa only [Option.bind_some,Layout.get_put] using
      finish_eq enter bs cs (by omega) st (caller.put f u) (by rwa [Layout.get_put,same]) (by rwa [Layout.get_put]) bounded

/-- Observe the register, bank and counter effects of a single physical
instruction. The control walker supplies the consumed code suffix. -/
def execute (bs cs : Nat) (short : 8≤bs) (enter : Bool) (st : State)
    (a : Args) (ord : Option Nat) (tail : Bytes) :=
  (run (window bs cs short enter) (start bs cs st a ord)).map
    (observe enter bs cs (by omega) {st with code:=tail})

theorem execute_eq (bs cs : Nat) (short : 8≤bs) (enter : Bool) (st : State)
    (a : Args) (ord : Option Nat) (tail : Bytes) (fit : StoreFrame.fits bs cs st) (bound : st.remaining < 2^32) :
    execute bs cs short enter st a ord tail =
      (run (ArithmeticFrame.body extent extent (args bs cs short)) (initial bs cs st a ord)).bind
        (model enter bs cs {st with code:=tail}) := by
  let t := {st with code:=tail}
  have live := preservedStore (StoreFrame.holds bs cs st a.bytes ord fit) t rfl rfl
  have meter := old_eq bs cs st a ord (initial bs cs st a ord) (by rw [initial,Layout.get_put])
  unfold execute start
  rw [observed bs cs short enter t _ (by simp only [Layout.get_put,initial];exact live)
    (by rw [Layout.get_put]; exact meter) bound,Layout.get_put]

end RegScript.NanoBase.MeteredCall

import RegScript.Nano.Arithmetic.Frame
import RegScript.Nano.Circuit.MachineStore
import RegScript.Nano.Operand.Eval
import RegScript.Nano.Storage.WriteSequence

namespace RegScript.NanoBase.ArithmeticFrame
open OperandFrame CandidateProbe

def low : Layout Width (Size n nx ny) := .slice (Args n) (by unfold Size PacketWidth; omega)
def high : Layout Width (Size n nx ny) := .slice (Args n+Width) (by unfold Size PacketWidth; omega)
def wide : Fin (Size n nx ny) := packet.pin ⟨Width+Width,by unfold PacketWidth; omega⟩
def valid : Fin (Size n nx ny) := packet.pin ⟨1+(Width+Width),by unfold PacketWidth; omega⟩

attribute [local irreducible] ValueALU.circuit write destination

private theorem projection (f : Frame (Size n nx ny)) (offset : Nat)
    (fit : offset+Width ≤ PacketWidth) :
    (bits (packet.get f)).extractLsb' offset Width = bits
      ((Layout.slice (Args n+offset) (show Args n+offset+Width ≤ Size n nx ny by unfold Size; omega)).get f) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_extractLsb',show decide (i<Width) = true from decide_eq_true hi,Bool.true_and,
    bits_at _ (⟨offset+i,by omega⟩ : Fin PacketWidth),bits_at _ ⟨i,hi⟩]
  simp [packet,Layout.slice,Layout.get,Nat.add_assoc]

theorem packet_fields (f : Frame (Size n nx ny)) :
    ValueALU.packet (bits (packet.get f)) =
      if f valid then some (valueOf low f,if f wide then some (valueOf high f) else none) else none := by
  have a := projection f 0 (by unfold PacketWidth; omega)
  have b := projection f Width (by unfold PacketWidth; omega)
  simp only [Nat.add_zero] at a
  unfold ValueALU.packet
  rw [bits_at _ ⟨_,by omega⟩,bits_at _ ⟨_,by omega⟩,a,b]
  change (if f valid then some (ValueProgram.read (bits (low.get f)),
    if f wide then some (ValueProgram.read (bits (high.get f))) else none) else none) = _
  rw [show ValueProgram.read (bits (low.get f)) = valueOf low f from ValueProgram.read_frame _,
    show ValueProgram.read (bits (high.get f)) = valueOf high f from ValueProgram.read_frame _]

/-- MUL publishes its upper row first. The low write reads the stack
count after that push, including when both destinations are bank zero. -/
def publish (s : MachineStore (Size n nx ny) banks cells) (stack : 0<banks)
    (dst upper : BytePins (Size n nx ny)) : Body (Size n nx ny) :=
  .branch valid (.seq (.branch wide (write (s.writer stack high upper)) .skip)
    (write (s.writer stack low dst))) .reject

theorem publish_steps (s : MachineStore (Size n nx ny) banks cells) (stack : 0<banks)
    (dst upper : BytePins (Size n nx ny)) (f : Frame (Size n nx ny)) :
    run (publish s stack dst upper) f=if f valid then
      (if f wide then run (write (s.writer stack high upper)) f else some f).bind (run (write (s.writer stack low dst))) else none := by
  rfl

theorem publish_eq (s : MachineStore (Size n nx ny) banks cells) (stack : 0<banks)
    (dst upper : BytePins (Size n nx ny)) (f : Frame (Size n nx ny))
    (lo : WriteApart (s.writer stack low dst)) (hi : WriteApart (s.writer stack high upper)) :
    run (publish s stack dst upper) f =
      if f valid then
        (if f wide then evalWrite (s.writer stack high upper) f else some f).bind
          (evalWrite (s.writer stack low dst))
      else none := by
  have lower : run (write (s.writer stack low dst)) = evalWrite (s.writer stack low dst) :=
    funext (fun g => evalWrite_eq _ g lo.valueReg lo.slots)
  simp only [publish,run,lower,evalWrite_eq _ f hi.valueReg hi.slots]

theorem unchanged_pin (w : WriteInputs frame cells) (apart : WriteApart w)
    (f g : Frame frame) (ok : run (write w) f = some g)
    (j : Fin frame) (off : stable w j) : g j = f j := by
  rw [write_eq _ _ apart.valueReg apart.slots] at ok
  cases h : (destination w).eval f with
  | none => rw [h] at ok; contradiction
  | some d => rw [h,Option.map_some,Option.some.injEq] at ok; exact ok ▸ written_other w f d j off

theorem snapshot_next (a b : WriteInputs frame cells) (f g : Frame frame)
    (st : ReleaseMachine.State) :
    snapshot b g (snapshot a f st) = snapshot b g st := by
  cases head : st.banks <;> simp [snapshot,head]

theorem publish_other (s : MachineStore (Size n nx ny) banks cells) (stack : 0<banks)
    (dst upper : BytePins (Size n nx ny)) (f g : Frame (Size n nx ny)) (j : Fin (Size n nx ny))
    (lo : WriteApart (s.writer stack low dst)) (hi : WriteApart (s.writer stack high upper))
    (free : stable (s.writer stack low dst) j) (done_ : run (publish s stack dst upper) f=some g) :
    g j=f j := by
  unfold publish at done_
  simp only [run] at done_
  split at done_ <;> try contradiction
  split at done_
  · cases h : run (write (s.writer stack high upper)) f with
    | none => rw [h] at done_; contradiction
    | some t =>
      rw [h,Option.bind_some] at done_
      exact (unchanged_pin _ lo t g done_ j free).trans (unchanged_pin _ hi f t h j free)
  · exact unchanged_pin _ lo f g done_ j free

private theorem rebind (s : MachineStore frame banks cells) (stack : 0<banks) (a b : Layout Width frame)
    (aa bb : BytePins frame) (f : Frame frame) (st : ReleaseMachine.State)
    (h : WriteHolds (s.writer stack a aa) f st) : WriteHolds (s.writer stack b bb) f st :=
  ⟨h.reg,h.present,h.count,h.values,h.width,h.varWidth,h.capacity,h.room⟩

def writeResults (dst upper : Nat) (rows : Option (Bytes × Option Bytes)) : ReleaseMachine.Op Unit := do
  let (x,y) ← liftM rows
  if let some h := y then ReleaseMachine.write upper h
  ReleaseMachine.write dst x

/-- The publication proof covers aliased registers, two adjacent stack
pushes, and a failing low write after a successful upper write. -/
theorem publish_release (s : MachineStore (Size n nx ny) banks cells) (stack : 0<banks)
    (dst upper : BytePins (Size n nx ny)) (f : Frame (Size n nx ny)) (st : ReleaseMachine.State)
    (lo : WriteApart (s.writer stack low dst)) (hi : WriteApart (s.writer stack high upper))
    (metadata : MetadataApart (s.writer stack high upper))
    (rep : WriteHolds (s.writer stack high upper) f st)
    (payload : ∀ i, stable (s.writer stack high upper) (low.pin i))
    (addr : ∀ i, stable (s.writer stack high upper) (dst i)) :
    (run (publish s stack dst upper) f).map (fun g => ((),snapshot (s.writer stack low dst) g st)) =
      writeResults (number f dst) (number f upper) (ValueALU.packet (bits (packet.get f))) st := by
  let l := s.writer stack low dst
  let h := s.writer stack high upper
  rw [packet_fields]
  cases good : f valid with
  | false => simp only [publish,run,good,Bool.false_eq_true,if_false]; rfl
  | true =>
    simp only [publish,run,good,if_true]
    cases tag : f wide with
    | false =>
      simp only [Bool.false_eq_true,if_false,Option.bind_some]
      exact write_release l f st _ lo (rebind s stack high low upper dst f st rep) rfl
    | true =>
      simp only [if_true]
      change ((run (write h) f).bind (run (write l))).map _ =
        (ReleaseMachine.write (number f upper) (valueOf high f) st).bind
          (fun t => ReleaseMachine.write (number f dst) (valueOf low f) t.2)
      have first : (run (write h) f).map (fun g => ((),snapshot h g st)) =
          ReleaseMachine.write (number f upper) (valueOf high f) st := write_release h f st _ hi rep rfl
      rw [←first]
      cases done_ : run (write h) f with
      | none => rfl
      | some g =>
        have holds : WriteHolds l g (snapshot h g st) :=
          rebind s stack high low upper dst g _ (holds_after h f g st hi metadata rep done_)
        have same := unchanged_pin h hi f g done_
        have low_ : valueOf low g = valueOf low f := congrArg (BankProgram.decodeRow 520) (funext fun i => same _ (payload i))
        have dst_ : number g dst = number f dst :=
          congrArg (fun b : Frame 8 => (bits b).toNat) (funext fun i => same _ (addr i))
        simp only [Option.map_some,Option.bind_some]
        have ref : (run (write l) g).map (fun u => ((),snapshot l u (snapshot h g st))) =
            ReleaseMachine.write (number f dst) (valueOf low g) (snapshot h g st) :=
          write_release l g (snapshot h g st) (number f dst) lo holds dst_
        change (run (write l) g).map _ = ReleaseMachine.write _ (valueOf low f) (snapshot h g st)
        rw [←low_,←ref]
        exact congrArg (fun k => (run (write l) g).map k) (funext fun u => congrArg (Prod.mk ()) (snapshot_next h l g u st).symm)

def instruction (p : Inputs n cells) (s : MachineStore (Size n nx ny) banks cells) (stack : 0<banks)
    (dst upper : BytePins (Size n nx ny)) : Body (Size n nx ny) :=
  .seq (body nx ny p) (publish s stack dst upper)

end RegScript.NanoBase.ArithmeticFrame

import RegScript.Nano.Arithmetic.Read
import RegScript.Nano.Arithmetic.Write
import RegScript.Nano.Arithmetic.Window
import RegScript.Nano.Storage.StoreWriteLayout

set_option maxRecDepth 8192

namespace RegScript.NanoBase.ArithmeticCall
open OperandFrame ReleaseMachine CandidateProbe


structure Args where
  op : UInt8
  sx : UInt8
  sy : UInt8
  dst : UInt8
  upper : UInt8

def Args.bytes (a : Args) (i : Fin 16) : UInt8 :=
  match i.val with
  | 0 => a.op | 1 => a.sx | 2 => a.sy | 3 => a.dst | 4 => a.upper | _ => 0

/-- Register and bank numbers must have exactly eight bytes; tiny and
ordinal operands have one. Zero selectors ignore their payload. -/
def extent := 8
abbrev FrameSize (b c : Nat) := ArithmeticFrame.Size (StoreFrame.size b c) extent extent

def args (banks cells : Nat) (short : 8≤banks) : ArithmeticFrame.Inputs (StoreFrame.size banks cells) cells :=
  let store := StoreFrame.store banks cells
  let sel := StoreFrame.instructionByte banks cells
  let make (i : Fin 16) := store.reader short (sel i) (StoreFrame.ordinalPresent banks cells) (StoreFrame.ordinal banks cells)
  ⟨sel 0,make 1,make 2⟩

def grid (banks cells : Nat) (st : State) (a : Args) (o : Option Nat) : Frame (StoreFrame.size banks cells) :=
  StoreFrame.encode banks cells st a.bytes o

def initial (bs cs : Nat) (st : State) (a : Args) (o : Option Nat) : Frame (FrameSize bs cs) :=
  ArithmeticFrame.state.put (fun _ => false) (grid bs cs st a o)

def machine (bs cs : Nat) : MachineStore (FrameSize bs cs) bs cs :=
  (StoreFrame.store bs cs).embed ArithmeticFrame.state

def atByte (bs cs : Nat) (i : Fin 16) : BytePins (FrameSize bs cs) := ArithmeticFrame.state.pin ∘ StoreFrame.instructionByte bs cs i

private theorem number_lift (l : Layout n m) (s : Frame m) (p : BytePins n) :
    number s (l.pin ∘ p) = number (l.get s) p := rfl

theorem selectorExtent (p : Inputs n cells) (f : Frame n) (sel : UInt8) (q : Transfer n)
    (ok : (selector p sel.toNat).eval f=some q) :
    ValueNumber.Sufficient extent sel (rowValue f q.1) := by
  let i := sel.toNat
  intro typed nonzero
  change (i<15 ∨ 64≤i ∧ i<128) → (rowValue f q.1).length=8 at typed
  change ¬(32≤i ∧ i<48) at nonzero
  by_cases reg : i < 15
  · exact Nat.le_of_eq (typed (Or.inl reg))
  by_cases bank : 64≤i ∧ i<128
  · exact Nat.le_of_eq (typed (Or.inr bank))
  change (selector p i).eval f=some q at ok
  unfold selector at ok
  rw [dif_neg reg, if_neg nonzero, dif_neg bank] at ok
  by_cases tiny : 16≤i ∧ i<32
  · simp only [if_pos tiny,Route.eval,Option.some.injEq] at ok
    subst q
    have decoded : rowValue f (constant [(i-16).toUInt8])=[(i-16).toUInt8] :=
      BankProgram.decode_encode 520 _ (by simp) (by simp)
    rw [decoded]; exact (by decide : 1≤8)
  · simp only [if_neg tiny] at ok
    by_cases ordinal : i=48
    · rw [if_pos ordinal,Route.eval] at ok
      cases h : f p.ordinalPresent <;> simp only [h,Bool.false_eq_true,if_false,if_true,Route.eval,Option.some.injEq] at ok
      · contradiction
      · subst q; rw [ordinal_eq]; exact (by decide : 1≤8)
    · simp [ordinal,Route.eval] at ok

private theorem numericExtent (p : Inputs n cells) (f : Frame n) (q : Transfer n) (ok : selected p f=some q) :
    ValueNumber.Sufficient extent (octet f p.selector) (rowValue f q.1) :=
  selectorExtent p f (octet f p.selector) q ok

attribute [local irreducible] extent

theorem number_eq (bs cs : Nat) (st : State) (a : Args) (o : Option Nat) (i : Fin 16) :
    number (grid bs cs st a o) (StoreFrame.instructionByte bs cs i) = (a.bytes i).toNat := StoreFrame.instruction_eq ..

private theorem octet_eq (bs cs : Nat) (st : State) (a : Args) (o : Option Nat) (i : Fin 16) :
    octet (grid bs cs st a o) (StoreFrame.instructionByte bs cs i) = a.bytes i :=
  UInt8.toNat_inj.mp (number_eq bs cs st a o i)

theorem captures (bs cs : Nat) (short : 8≤bs) (f : Frame (FrameSize bs cs)) :
    (run (ArithmeticFrame.body extent extent (args bs cs short)) f).map ArithmeticFrame.observe =
      ArithmeticFrame.result (args bs cs short) (ArithmeticFrame.state.get f) := by
  apply ArithmeticFrame.body_eq _ _ (fun x h => numericExtent _ _ x h) (fun x h => numericExtent _ _ x h)

theorem read_eq (bs cs : Nat) (short : 8≤bs) (st : State) (a : Args) (o : Option Nat) :
    (run (ArithmeticFrame.body extent extent (args bs cs short)) (initial bs cs st a o)).map ArithmeticFrame.observe =
      ArithmeticFrame.result (args bs cs short) (grid bs cs st a o) := by
  rw [captures,initial,Layout.get_put]

theorem preservedStore (ok : StoreHolds s f (st : State)) (t : State)
    (registers : st.registers=t.registers) (banks : st.banks=t.banks) : StoreHolds s f t where
  reg i := (ok.reg i).trans (congrFun registers i)
  installed i := (ok.installed i).trans (congrArg (fun bs : List Bank => (bs[i.val]?).isSome) banks)
  count i b h := ok.count i b (banks ▸ h)
  capacity i b h := ok.capacity i b (banks ▸ h)
  width i b h := ok.width i b (banks ▸ h)
  variableWidth i b h := ok.variableWidth i b (banks ▸ h)
  room i b h := ok.room i b (banks ▸ h)
  occupied i b h := ok.occupied i b (banks ▸ h)
  value i b h := ok.value i b (banks ▸ h)

private theorem debit_sameStore (st : State) (cost : Nat) (t : State) (ok : debit cost st=some ((),t)) :
    st.registers=t.registers ∧ st.banks=t.banks := by
  unfold debit at ok; split at ok
  · cases ok; exact ⟨rfl,rfl⟩
  · contradiction

theorem pay_sameStore (st : State) (cx cy : Nat) (t : State) (ok : pay st cx cy=some t) :
    st.registers=t.registers ∧ st.banks=t.banks := by
  unfold pay at ok
  cases hx : debit cx st with
  | none => simp [hx,bind] at ok
  | some x =>
    obtain ⟨_,sx⟩ := x
    cases hy : debit cy sx with
    | none => simp [hx,hy,bind] at ok
    | some y =>
      obtain ⟨_,sy⟩ := y
      simp [hx,hy,bind] at ok
      subst t
      obtain ⟨r,b⟩ := debit_sameStore _ _ _ hx
      obtain ⟨rr,bb⟩ := debit_sameStore _ _ _ hy
      exact ⟨r.trans rr,b.trans bb⟩

attribute [local irreducible] ValueALU.circuit

private theorem outside {n nx ny : Nat} (start : Nat) (width : Nat) (fits : start+width≤ArithmeticFrame.Size n nx ny) (later : n≤start) :
    before (Layout.slice start fits) (ArithmeticFrame.state (n:=n) (nx:=nx) (ny:=ny)) := by
  intro i; have := i.isLt; simp [ArithmeticFrame.state,Layout.slice]; omega

/-- Observe both possible row writes on the same shared store. -/
def commitRows (bs cs : Nat) (stack : 0<bs) (st : State) (f : Frame (FrameSize bs cs)) : Option (Unit × State) :=
  let s := machine bs cs
  let dst := atByte bs cs 3
  (run (ArithmeticFrame.publish s stack dst (atByte bs cs 4)) f).map
    (fun g => ((),snapshot (s.writer stack ArithmeticFrame.low dst) g st))

theorem output_apart (bs cs : Nat) (stack : 0<bs) (v : Layout Width (FrameSize bs cs))
    (after_ : before v ArithmeticFrame.state) (dst : BytePins (FrameSize bs cs)) :
    WriteApart ((machine bs cs).writer stack v dst) :=
  StoreFrame.writer_apart bs cs stack ArithmeticFrame.state v after_ dst

theorem lower_apart (bs cs : Nat) (stack : 0<bs) :
    WriteApart ((machine bs cs).writer stack ArithmeticFrame.low (atByte bs cs 3)) :=
  output_apart bs cs stack _ (outside _ _ _ (by unfold ArithmeticFrame.Args; omega)) _

theorem upper_apart (bs cs : Nat) (stack : 0<bs) :
    WriteApart ((machine bs cs).writer stack ArithmeticFrame.high (atByte bs cs 4)) :=
  output_apart bs cs stack _ (outside _ _ _ (by unfold ArithmeticFrame.Args; omega)) _

theorem commitRows_eq (bs cs : Nat) (stack : 0<bs) (st : State) (f : Frame (FrameSize bs cs))
    (valid : StoreHolds (machine bs cs) f st) :
    commitRows bs cs stack st f =
      ArithmeticFrame.writeResults (number f (atByte bs cs 3)) (number f (atByte bs cs 4))
        (ValueALU.packet (bits (ArithmeticFrame.packet.get f))) st := by
  let s := machine bs cs
  let lo := atByte bs cs 3
  let hi := atByte bs cs 4
  have l : WriteApart (s.writer stack ArithmeticFrame.low lo) := lower_apart ..
  have h : WriteApart (s.writer stack ArithmeticFrame.high hi) := upper_apart ..
  have md : MetadataApart (s.writer stack ArithmeticFrame.high hi) := StoreFrame.writer_metadata ..
  have payload (i : Fin Width) : stable (s.writer stack ArithmeticFrame.high hi) (ArithmeticFrame.low.pin i) :=
    StoreFrame.stable_outside (StoreFrame.store bs cs) ArithmeticFrame.state stack ArithmeticFrame.high hi _ (outside _ _ _ (by unfold ArithmeticFrame.Args; omega) i)
  have address (i : Fin 8) : stable (s.writer stack ArithmeticFrame.high hi) (lo i) := StoreFrame.stable_instruction bs cs stack ArithmeticFrame.state ArithmeticFrame.high hi 3 i
  exact ArithmeticFrame.publish_release s stack lo hi f st l h md (valid.writer _ stack ArithmeticFrame.high hi) payload address

private def finish (bs cs : Nat) (stack : 0<bs) (st : State) (f : Frame (FrameSize bs cs)) : Option (Unit × State) := do
  let t ← pay st (cost ArithmeticFrame.first f) (cost ArithmeticFrame.second f)
  commitRows bs cs stack t f

private theorem finish_eq (bs cs : Nat) (stack : 0<bs) (st : State) (f : Frame (FrameSize bs cs))
    (valid : StoreHolds (machine bs cs) f st) :
    finish bs cs stack st f = (do
      let t ← pay st (cost ArithmeticFrame.first f) (cost ArithmeticFrame.second f)
      ArithmeticFrame.writeResults (number f (atByte bs cs 3)) (number f (atByte bs cs 4))
        (ValueALU.packet (bits (ArithmeticFrame.packet.get f))) t) := by
  unfold finish
  cases hd : pay st (cost ArithmeticFrame.first f) (cost ArithmeticFrame.second f) with
  | none => rfl
  | some t =>
    obtain ⟨rs,bs'⟩ := pay_sameStore _ _ _ _ hd
    exact commitRows_eq bs cs stack t f (preservedStore valid t rs bs')

def runWindow (bs cs : Nat) (short : 8≤bs) (st : State) (a : Args) (ord : Option Nat) (tail : Bytes) : Option (Unit × State) :=
  (run (ArithmeticFrame.body extent extent (args bs cs short)) (initial bs cs st a ord)).bind
    (finish bs cs (by omega) {st with code:=tail})

private theorem transport (x : Option α) (obs : α → β) (k : α → Option γ) (model : β → Option γ)
    (h : ∀ f, x=some f → k f=model (obs f)) : x.bind k = (x.map obs).bind model := by
  cases x with
  | none => rfl
  | some f => exact h f rfl

private def model (a : Args) (st : State) (v : Frame n × Nat × Nat × Option (Bytes × Option Bytes)) := do
  let t ← pay st v.2.1 v.2.2.1
  ArithmeticFrame.writeResults a.dst.toNat a.upper.toNat v.2.2.2 t

private theorem retainedState (p : ArithmeticFrame.Inputs n cells) (s : Frame n) (v)
    (h : some v = ArithmeticFrame.result p s) : v.1=s := by
  unfold ArithmeticFrame.result at h
  cases x : ArithmeticFrame.inputs p s with
  | none => simp [x] at h
  | some pair =>
    rw [x] at h
    exact congrArg Prod.fst (Option.some.inj h)

attribute [local irreducible] selected rowValue ValueALU.reference
set_option maxHeartbeats 1200000 in
theorem runWindow_eq (bs cs : Nat) (short : 8≤bs) (st : State) (a : Args) (ord : Option Nat) (tail : Bytes)
    (fit : StoreFrame.fits bs cs st) (bounded : ∀ o∈ord, o<2^64) (code : st.code=a.sx::a.sy::tail) :
    runWindow bs cs short st a ord tail =
      Opcode.stage (effects ord) a.op a.dst.toNat a.upper.toNat st := by
  let p := args bs cs short
  let s := grid bs cs st a ord
  let init := initial bs cs st a ord
  let t := {st with code:=tail}
  have stores : StoreHolds (StoreFrame.store bs cs) s st := StoreFrame.holds _ _ _ _ _ fit
  have old : StoreHolds (StoreFrame.store bs cs) s t := preservedStore stores t rfl rfl
  have ordinal_ := StoreFrame.ordinal_eq bs cs st a.bytes ord bounded
  have left : Holds p.left s st ord := stores.reader _ short _ _ _ ord ordinal_
  have right : Holds p.right s st ord := stores.reader _ short _ _ _ ord ordinal_
  have cx : number s p.left.selector = a.sx.toNat := number_eq bs cs st a ord 1
  have cy : number s p.right.selector = a.sy.toNat := number_eq bs cs st a ord 2
  rw [window_eq p.left p.right s st ord a.op a.sx a.sy a.dst.toNat a.upper.toNat tail code left right cx cy]
  let observation := ArithmeticFrame.observe (n:=StoreFrame.size bs cs) (nx:=extent) (ny:=extent)
  have success := read_eq bs cs short st a ord
  change (run (ArithmeticFrame.body extent extent p) init).map observation = ArithmeticFrame.result p s at success
  unfold runWindow
  rw [transport _ observation _ (model a t) (by
    intro f done_
    have actual := success
    rw [done_,Option.map_some] at actual
    have retained : ArithmeticFrame.state.get f = s := retainedState p s _ actual
    have saved : StoreHolds (StoreFrame.store bs cs) (ArithmeticFrame.state.get f) t := retained.symm ▸ old
    have live : StoreHolds (machine bs cs) f t := saved.embed _ _
    rw [finish_eq _ _ _ t f live]
    have pin (i : Fin 16) : number f (atByte bs cs i) = (a.bytes i).toNat := by
      rw [atByte,number_lift,retained]; exact number_eq bs cs st a ord i
    rw [pin,pin]; rfl),success]
  have opcode : octet s p.op=a.op := octet_eq bs cs st a ord 0
  have opx : octet s p.left.selector=a.sx := octet_eq bs cs st a ord 1
  have opy : octet s p.right.selector=a.sy := octet_eq bs cs st a ord 2
  unfold ArithmeticFrame.result ArithmeticFrame.inputs afterReads
  cases x : selected p.left s <;> cases y : selected p.right s <;>
    simp only [bind,Option.bind_none,Option.bind_some,pure,ArithmeticFrame.outcome,model,opcode,opx,opy]
  rfl

end RegScript.NanoBase.ArithmeticCall

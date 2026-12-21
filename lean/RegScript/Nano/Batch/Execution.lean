import RegScript.Nano.Batch.Steps

namespace RegScript.NanoBase.WalkBatch
open CandidateProbe ControlBranch ReleaseBatch OperandFrame

private theorem readOrdinal (p : Ports n m bs cs) (f : Frame m) (ord : Nat) (small : ord<256) :
    Register.ordinal.read p f=ord ↔ (visitOrdinal p.scratch).get f=LoopOrdinal.encode ord := by
  constructor
  · intro h
    funext i
    rw [←h];exact (number_bit f _ i).symm
  · intro h
    exact number_of f _ ord small (fun i => congrFun h i)

private theorem resetPart (p : Ports n m bs cs) (fee : Nat → Nat → Body m) (call : Nat → Layout 8 m → Plan m)
    (e : Effects σ) (rel : Frame m → σ → Prop) {available : Nat} (model : Runtime p fee call e rel available) (f : Frame m) (s : σ)
    (count : Nat) (slots : List (Fin 255)) (ord : Nat) (h : rel f s) (slot : Register.ordinal.read p f=ord) :
    rel (zeroAges p count slots f) s ∧ Register.ordinal.read p (zeroAges p count slots f)=ord := by
  induction slots generalizing f with
  | nil => exact ⟨h,slot⟩
  | cons i slots ih =>
    by_cases live : i.val<count
    · let g := (Register.age i).write p 0 f
      have zero : (cursorAge p.scratch i).put f (fun _ => false)=g := by
        unfold g Register.write;congr 1;funext j;exact (Nat.zero_testBit _).symm
      have update : zeroAges p count (i::slots) f=zeroAges p count slots g := by simp [zeroAges,live,zero]
      rw [update]
      apply ih g (model.put (.age i) 0 f s h)
      dsimp only [g];rw [Register.read_write _ _ _ _ _ (Nat.two_pow_pos _)];exact slot
    · have update : zeroAges p count (i::slots) f=zeroAges p count slots f := by simp [zeroAges,live]
      rw [update];exact ih _ h slot

theorem Runtime.reset (p : Ports n m bs cs) (fee : Nat → Nat → Body m) (call : Nat → Layout 8 m → Plan m)
    (e : Effects σ) (rel : Frame m → σ → Prop) {available : Nat} (model : Runtime p fee call e rel available) (f : Frame m) (s : σ)
    (count start ord : Nat) (inside : start<2^32) (h : rel f s) (val : Register.ordinal.read p f=ord) :
    Active p rel ord available count .ready 0 start (resetVisit p count start f) (List.replicate count 0) s := by
  have file := File.reset p count start f inside
  have ⟨reset,kept⟩ := resetPart p fee call e rel model f s count (List.finRange 255) ord h val
  let base := zeroAges p count (List.finRange 255) f
  let g := Register.dest.write p 0 (Register.arity.write p 0 (Register.pc.write p start base))
  have written : resetVisit p count start f=g := by
    unfold resetVisit g Register.write;simp only [Nat.zero_testBit];rfl
  refine ⟨⟨written ▸ model.put .dest 0 _ s (model.put .arity 0 _ s (model.put .pc start base s reset)),file,?_⟩,
    trivial,List.length_replicate ..⟩
  rw [written]
  unfold g
  simp only [Register.read_write .ordinal .dest p 0 _ (by decide),Register.read_write .ordinal .arity p 0 _ (by decide),
    Register.read_write .ordinal .pc p start _ inside]
  exact kept

private theorem narrow {x : Option α} {y : Option β} (h : Option.Rel r x y) (ok : ∀ a b,r a b → q a b) :
    Option.Rel q x y := by cases h with | none => exact .none | some pair => exact .some (ok _ _ pair)

private theorem filter {x : Option α} {y : Option β} (h : Option.Rel r x y) (test : α → Bool) (ok : ∀ a b,r a b → test a=true ∧ q a b) :
    Option.Rel q (x.filter test) y := by
  cases h with
  | none => exact .none
  | @some a b pair => have good := ok a b pair;rw [Option.filter_some,if_pos good.1];exact .some good.2

private theorem debitZero (e : Effects σ) (n : Nat) (s : σ) : debit e n 0 s=e.debit n s := by
  unfold debit;cases e.debit n s <;> rfl

/-- All visits of the real scalar BATCH program, with ordered effects
on one mutable frame, implement the release BATCH execution. -/
theorem Runtime.execute (p : Ports n m bs cs) (fee : Nat → Nat → Body m) (call : Nat → Layout 8 m → Plan m)
    (e : Effects σ) (rel : Frame m → σ → Prop)
    (v : BatchFrame.Fields) (b : Batch) (model : Runtime p fee call e rel b.arities.length) (first : Nat) (code wire : Bytes) (f : Frame m) (s : σ) (held : rel f s)
    (arityStart bankStart start : Nat) (arityAt : arityStart=first+1+v.sizeWidth)
    (bankAt : bankStart=arityStart+b.arities.length+v.countWidth) (payloadAt : start=bankStart+b.banks.length)
    (bankCount : b.banks.length=v.count) (capacity : v.count≤255) (length : wire.length=v.size) (small : start+wire.length<2^32)
    (layout : Payload code b.arities b.banks wire arityStart bankStart start)
    (encoded : ∀ g t,rel g t → UlebSelect.Encoded p.bytes (p.source.get g) code)
    (count : ∀ g t,rel g t → b.visits=(octet g (getByte p first)).toNat+1)
    (decoded : records b.arities b.banks.length wire.length wire=some b.records) :
    Option.Rel rel (eval (replay p fee call first b.arities.length v) f) (ReleaseBatch.execute e b s) := by
  have records_ := parsedRecords _ _ _ _ decoded
  have bound := layout.ids
  apply visits p fee call first b.arities.length v e b rel f s held rfl bankCount count
  · intro g t hit
    have cost := model.charge g t ((b.arities.length+v.count+7)/8) 0 hit (by omega) (by decide)
    rw [debitZero] at cost
    exact narrow cost (fun _ _ x => x.1)
  · intro g t ord hit
    exact model.put .ordinal ord g t hit
  · intro ord fit g t state slot
    have eqCount := count g t state
    have maxOrd : ord<256 := by have := (octet g (getByte p first)).toNat_lt;omega
    have value := (readOrdinal p g ord maxOrd).mpr slot
    have step := model.steps p fee call e rel ord arityStart bankStart start code b.arities b.banks wire layout encoded small
    have src : start=first+1+v.sizeWidth+b.arities.length+v.countWidth+v.count := by omega
    rw [visitBody_eq _ _ _ _ _ _ _ (by omega)]
    simp only [←arityAt,←bankAt,←bankCount,←payloadAt,←length]
    let stages_ := fun j => stage p fee call arityStart b.arities.length bankStart b.banks.length j (start+wire.length)
    have charge := model.charge g t ((4*b.banks.length+7)/8) 0 state (by omega) (by decide)
    rw [debitZero] at charge
    apply LoopOrdinal.bind charge
    intro paid u ok
    have initial := model.reset p fee call e rel paid u b.banks.length start ord (by omega) ok.1 ((ok.2.1 .ordinal).trans value)
    have body := foldVisit p fee call b.arities b.banks wire e ord arityStart bankStart (start+wire.length) small
      (Active p rel ord b.arities.length b.banks.length) step wire 0 [] b.records records_ start .ready (resetVisit p b.banks.length start paid)
      (List.replicate b.banks.length 0) u (by exact ⟨[],rfl⟩) rfl (by exact ⟨fun _ => rfl,fun _ => rfl⟩) initial
    apply filter body
    intro out end_ ⟨as,final⟩
    exact ⟨final.1.2.1.complete p _ out as,final.1.1,(readOrdinal p out ord maxOrd).mp final.1.2.2⟩

end RegScript.NanoBase.WalkBatch

import RegScript.FourHNativeCopy
import RegScript.FourHWire

set_option linter.unusedSimpArgs false
namespace RegScript.FourHNative
open RegScript.FourH (Recent Token Distance)

structure Output where
  buffer : Memory
  pos : Nat
  recent : Recent

private def store (m : Memory) (pos : Nat) (b : UInt8) : Memory :=
  fun i => if i = pos then b else m i

private theorem history_store (m : Memory) (p : Nat) (b : UInt8) :
    history (store m p b) (p+1) = b :: history m p := by
  simp only [history, store, if_pos rfl]
  congr 1
  have eq : ∀ n ≤ p, history (fun i => if i = p then b else m i) n = history m n := by
    intro n; induction n with
    | zero => simp [history]
    | succ n ih => intro hn; simp [history, show n ≠ p by omega, ih (by omega)]
  exact eq p (by omega)

@[simp] theorem history_length (m : Memory) (p : Nat) : (history m p).length = p := by
  induction p <;> simp [history, *]

/-- Append directly into the caller's forward output span and maintain the
three recent distances. Width checks here make the primitive usable with
arbitrary token inputs independently of how their symbols were decoded. -/
def emitNative (cap : Nat) (s : Output) : Token Distance → Option Output
  | .literal b =>
    if s.pos < cap then some {s with buffer := store s.buffer s.pos b, pos := s.pos+1} else none
  | .copy n dist => do
    let (d,r) := FourH.resolve s.recent dist
    if 3 ≤ n ∧ n ≤ 65538 ∧ 0 < d ∧ d ≤ s.pos ∧ s.pos+n ≤ cap then
      return ⟨nativeSchedule.run s.buffer s.pos d n, s.pos+n, r⟩
    else none

private def view (s : Output) := (s.recent, history s.buffer s.pos)

theorem emit_eq (cap : Nat) (s : Output) (t : Token Distance) :
    (emitNative cap s t).map view = (do
      let (plain, r) := FourH.unpack s.recent t
      return (r, ← FourH.emit cap (history s.buffer s.pos) plain)) := by
  cases t with
  | literal b =>
    cases h : decide (s.pos < cap)
    · have := of_decide_eq_false h
      simp [FourH.unpack, FourH.emit, emitNative, this]
    · have := of_decide_eq_true h
      simp [FourH.unpack, FourH.emit, emitNative, this, view, history_store]
  | copy n dist =>
    obtain ⟨d, r, e⟩ : ∃ d r, FourH.resolve s.recent dist = (d,r) :=
      ⟨_, _, rfl⟩
    by_cases ok : 3 ≤ n ∧ n ≤ 65538 ∧ 0 < d ∧ d ≤ s.pos ∧ s.pos+n ≤ cap
    · simp [FourH.unpack, FourH.emit, emitNative, e, ok, view,
            copyMatch_eq _ ok.2.2.1 ok.2.2.2.1]
    · simp [FourH.unpack, FourH.emit, emitNative, e, ok]

/-- Reassociate the wire scanner's tail-recursive token accumulator. -/
private def parseList (lit dist : FourHWire.Code) (left : Nat) :
    FourHWire.Read (List (Token Distance)) := fun c => do
  if left = 0 then
    let (_, c') ← FourHWire.padding c
    return ([], c')
  let (t, c') ← FourHWire.token lit dist c
  if _h : 0 < t.width ∧ t.width ≤ left then
    let (tail, c'') ← parseList lit dist (left-t.width) c'
    return (t :: tail, c'')
  else none
termination_by left
decreasing_by omega

private theorem tokens_eq (lit dist : FourHWire.Code) (left : Nat) (acc : List (Token Distance))
    (c : FourHWire.Cursor) :
    FourHWire.tokens lit dist left acc c =
      (parseList lit dist left c).map (fun (ts,c') => (acc.reverse ++ ts,c')) := by
  rw [FourHWire.tokens, parseList]
  by_cases stop : left = 0
  · simp only [stop, if_pos rfl, bind, StateT.bind, pure, StateT.pure, Option.bind_eq_bind]
    cases h : FourHWire.padding c <;> simp [StateT.bind, StateT.pure, h]
  · simp only [if_neg stop, bind, StateT.bind, Option.bind_eq_bind]
    cases ht : FourHWire.token lit dist c with
    | none => simp [ht]
    | some p =>
      obtain ⟨t,c'⟩ := p
      simp only [bind, Option.bind_some]
      by_cases fits : 0 < t.width ∧ t.width ≤ left
      · simp only [dif_pos fits]
        rw [tokens_eq lit dist (left-t.width) (t::acc) c']
        cases h : parseList lit dist (left-t.width) c' <;> simp [h, List.reverse_cons, List.append_assoc]
      · simp [fits, failure, Alternative.failure, StateT.failure]
termination_by left
decreasing_by omega

/-- Read and execute each token before decoding the next token. Early
distance failures discard the entire output, matching the native ABI. -/
def produce (lit dist : FourHWire.Code) (cap left : Nat) (s : Output) :
    FourHWire.Read (List UInt8) := fun c => do
  if left = 0 then
    let (_, c') ← FourHWire.padding c
    return ((history s.buffer s.pos).reverse, c')
  let (t,c') ← FourHWire.token lit dist c
  if _h : 0 < t.width ∧ t.width ≤ left then
    produce lit dist cap (left-t.width) (← emitNative cap s t) c'
  else none
termination_by left
decreasing_by omega

private theorem native_pos {cap : Nat} {s next : Output} {t : Token Distance}
    (ok : emitNative cap s t = some next) : next.pos = s.pos+t.width := by
  cases t with
  | literal b => simp [emitNative] at ok; obtain ⟨_, rfl⟩ := ok; rfl
  | copy len dist =>
    obtain ⟨d,r,e⟩ : ∃ d r, FourH.resolve s.recent dist = (d,r) := ⟨_, _, rfl⟩
    simp [emitNative, e] at ok
    obtain ⟨_, rfl⟩ := ok; rfl

private theorem produce_eq (lit dist : FourHWire.Code) (cap left : Nat) (s : Output)
    (remaining : s.pos + left = cap) (c : FourHWire.Cursor) :
    produce lit dist cap left s c = (do
      let (ts,c') ← parseList lit dist left c
      return ((← FourH.execute cap s.recent (history s.buffer s.pos) ts).reverse,c')) := by
  rw [produce, parseList]
  by_cases stop : left = 0
  · subst left; simp only [Nat.add_zero] at remaining
    cases h : FourHWire.padding c <;> simp [h, remaining, FourH.execute]
  · simp only [if_neg stop]
    cases ht : FourHWire.token lit dist c with
    | none => simp [ht]
    | some p =>
      obtain ⟨t,c'⟩ := p
      simp only [bind, Option.bind_some]
      by_cases fits : 0 < t.width ∧ t.width ≤ left
      · simp only [dif_pos fits]
        have step := emit_eq cap s t
        cases he : emitNative cap s t with
        | none =>
          simp only [he, Option.map_none] at step
          simp only [Option.bind_none]
          cases ht : parseList lit dist (left-t.width) c' with
          | none => simp
          | some tail =>
            cases hb : FourH.emit cap (history s.buffer s.pos) (FourH.unpack s.recent t).1 <;>
              simp [hb, FourH.execute] at step ⊢
        | some next =>
          simp only [he, Option.map_some, view] at step
          have advances := native_pos he
          rw [Option.bind_some, produce_eq lit dist cap (left-t.width) next (by omega) c']
          cases hl : parseList lit dist (left-t.width) c' with
          | none => simp
          | some tail =>
            cases hv : FourH.emit cap (history s.buffer s.pos) (FourH.unpack s.recent t).1 with
            | none => simp [hv] at step
            | some bytes =>
              simp [hv] at step
              simp [FourH.execute, hv, step]
      · simp [fits]
termination_by left
decreasing_by omega

/-- A forward parser reuses its caller-owned output memory as its entire
match history. Its initial contents are arbitrary. -/
def bufferedDecode (item : ByteArray) (physical : Nat) (m : Memory) : Option (List UInt8) := do
  let cap ← FourHWire.declaredSize item
  if item.size ≤ physical ∧ physical ≤ 4000000 ∧ cap ≤ min 4000000 (16*physical) then
    let ((lit,dist), cursor) ← FourHWire.tables ⟨item,30⟩
    return (← produce lit dist cap cap ⟨m,0,{}⟩ cursor).1
  else none

/-- Universal equality on both rejection and complete decoded bytes. The
wire table and scalar readers are shared at this stage of refinement. -/
theorem bufferedDecode_eq (item : ByteArray) (physical : Nat) (m : Memory) :
    bufferedDecode item physical m = FourHWire.decode item physical := by
  unfold bufferedDecode FourHWire.decode FourHWire.readCommands
  cases h : FourHWire.declaredSize item with
  | none => simp
  | some cap =>
    by_cases admitted : item.size ≤ physical ∧ physical ≤ 4000000 ∧ cap ≤ min 4000000 (16*physical)
    · simp [admitted, StateT.run', StateT.bind, bind]
      cases ht : FourHWire.tables ⟨item,30⟩ with
      | none => simp
      | some q =>
        obtain ⟨⟨lit,dist⟩,c⟩ := q
        simp only [Option.bind_some, Option.map_some, Function.comp_apply]
        rw [produce_eq lit dist cap cap (⟨m,0,{}⟩ : Output) (by simp) c, tokens_eq]
        cases h : parseList lit dist cap c with
        | none => simp
        | some q =>
          obtain ⟨ts,c1⟩ := q
          cases he : FourH.execute cap {} [] ts <;> simp [h, history, he]
    · simp [admitted]
end RegScript.FourHNative

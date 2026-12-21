import RegScript.ZstdPageRead

/-! Execution reads of a scheduled program from the 64 physical slots.
The stream supplies one page at a time in order. A slot retains no right
to read an earlier page once its replacement has arrived. -/
namespace RegScript.Zstd.PageRead

open FourHNative (Memory)
open Physical (address replay read_owned)

structure State where
  frontier : Nat
  resident : Nat → Option Nat
  buffer : Memory

/-- A full page or the short final page is delivered. Bytes outside
its span retain their old contents, even in the same slot. -/
private def put (slot : Nat → Nat) (size : Nat) (bytes : Memory) (p : Nat) (st : State) : State :=
  { frontier := p
    resident := fun s => if slot p = s then some p else st.resident s
    buffer := fun a =>
      if a/2048 = slot p ∧ p*2048 + a%2048 < size then bytes (p*2048+a%2048)
      else st.buffer a }

private def advance (slot : Nat → Nat) (size : Nat) (bytes : Memory) :
    State → Nat → State
  | st, 0 => st
  | st, n+1 => advance slot size bytes (put slot size bytes (st.frontier+1) st) n

/-- Independent description of the state after the decoder emits
all pages up to and including frontier. -/
def stateAt (tape : ByteArray) (size : Nat) (initial bytes : Memory) (frontier : Nat) : State :=
  let slot := pageSlot wordRead tape
  ⟨frontier, fun s => owner slot s (frontier+1),
    replay slot initial bytes (min size ((frontier+1)*2048))⟩

private theorem page (slot : Nat → Nat) (initial bytes : Memory) (p n a : Nat)
    (fits : n ≤ 2048) :
    replay slot initial bytes (p*2048+n) a =
      if a/2048 = slot p ∧ a%2048 < n then bytes (p*2048+a%2048)
      else replay slot initial bytes (p*2048) a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.add_succ, replay]
    dsimp only
    rw [ih (by omega)]
    have location : address slot (p*2048+n) = slot p * 2048 + n := by
      rw [address, show (p*2048+n)/2048 = p by omega]
      omega
    rw [location]
    by_cases here : a = slot p * 2048 + n
    · rw [if_pos here, if_pos ⟨by omega, by omega⟩, show a%2048 = n by omega]
    · rw [if_neg here]
      split <;> split <;> first | rfl | omega

private theorem put_eq (tape : ByteArray) (size : Nat) (initial bytes : Memory) (p : Nat)
    (within : p < (size+2047)/2048) :
    let slot := pageSlot wordRead tape
    let mem := replay slot initial bytes (min size (p*2048))
    put slot size bytes p ⟨p-1, fun s => owner slot s p, mem⟩ =
      stateAt tape size initial bytes p := by
  dsimp only [put, stateAt]
  congr 1
  · funext a
    rw [show min size (p*2048) = p*2048 by omega,
      show min size ((p+1)*2048) = p*2048 + (min 2048 (size-p*2048)) by omega,
      page _ _ _ _ _ _ (by omega)]
    split <;> split <;> first | rfl | omega

def start (tape : ByteArray) (size : Nat) (initial bytes : Memory) : State :=
  put (pageSlot wordRead tape) size bytes 0 ⟨0, fun _ => none, initial⟩

theorem start_eq (tape : ByteArray) (size : Nat) (initial bytes : Memory) (nonempty : 0 < size) :
    start tape size initial bytes =
      stateAt tape size initial bytes 0 := by
  simpa [start, owner, replay] using put_eq tape size initial bytes 0 (by omega)

private theorem advance_eq (tape : ByteArray) (size : Nat) (initial bytes : Memory) (f n : Nat)
    (within : f+n < (size+2047)/2048) :
    advance (pageSlot wordRead tape) size bytes (stateAt tape size initial bytes f) n =
      stateAt tape size initial bytes (f+n) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    have step : put (pageSlot wordRead tape) size bytes (f+1) (stateAt tape size initial bytes f) =
        stateAt tape size initial bytes (f+1) :=
      put_eq tape size initial bytes (f+1) (by omega)
    rw [advance, show (stateAt tape size initial bytes f).frontier = f from rfl, step, ih _ (by omega)]
    rw [show f + 1 + n = f + (n+1) by omega]

/-- Jump forward by receiving every intervening page. For a backward
read no decoding occurs. Check the owner before loading any byte. -/
def fetch (tape : ByteArray) (size : Nat) (bytes : Memory) (st : State) (x : Nat) :
    Option (State × UInt8) :=
  let p := x/2048
  let f := max st.frontier p
  let slot := pageSlot wordRead tape
  if x < size ∧ f < (size+2047)/2048 then
    let next := advance slot size bytes st (f-st.frontier)
    if next.resident (slot p) = some p then some (next, next.buffer (address slot x))
    else none
  else none

theorem fetch_eq (tape : ByteArray) (size : Nat) (initial bytes : Memory) (frontier x : Nat) :
    fetch tape size bytes (stateAt tape size initial bytes frontier) x =
      (touch tape size frontier x).map (fun f => (stateAt tape size initial bytes f, bytes x)) := by
  let p := x/2048
  let f := max frontier p
  let slot := pageSlot wordRead tape
  have seen : p ≤ f := Nat.le_max_right _ _
  have atFront : (stateAt tape size initial bytes frontier).frontier = frontier := rfl
  simp only [fetch, atFront, touch]
  by_cases valid : x < size
  · have inRange : p < (size+2047)/2048 := by unfold p; omega
    have live := expires_iff tape (f := f) inRange
    rw [live_iff_owner _ seen] at live
    by_cases arrived : f < (size+2047)/2048
    · have adv := advance_eq tape size initial bytes frontier (f-frontier)
        (by unfold f; omega)
      rw [Nat.add_sub_of_le (Nat.le_max_left _ _)] at adv
      rw [if_pos ⟨valid, arrived⟩, adv]
      by_cases own : owner slot (slot p) (f+1) = some p
      · have src : x < min size ((f+1)*2048) := by unfold p at seen; omega
        have data : (stateAt tape size initial bytes f).buffer (address slot x) = bytes x :=
          read_owned slot initial bytes src (by omega) own
        rw [if_pos (show (stateAt tape size initial bytes f).resident (slot p) = some p from own),
          data, if_pos ⟨valid, live.mpr ⟨arrived, own⟩⟩]
        rfl
      · rw [if_neg (show (stateAt tape size initial bytes f).resident (slot p) ≠ some p from own),
          if_neg (fun h => own (live.mp h.2).2)]
        rfl
    · rw [if_neg (fun h => arrived h.2), if_neg (fun h => arrived (live.mp h.2).1)]
      rfl
  · rw [if_neg (fun h => valid h.1), if_neg (fun h => valid h.1)]
    rfl

def stream (tape : ByteArray) (size : Nat) (bytes : Memory) :
    State → List Nat → Option (State × List UInt8)
  | st, [] => some (st, [])
  | st, x :: xs => do
    let (next, b) ← fetch tape size bytes st x
    let (last, rest) ← stream tape size bytes next xs
    return (last, b :: rest)

/-- For every order of reads, the physical reader and the BIP check
reject together. On success every fetched byte is the original one. -/
theorem stream_eq (tape : ByteArray) (size : Nat) (initial bytes : Memory)
    (frontier : Nat) (offsets : List Nat) :
    stream tape size bytes (stateAt tape size initial bytes frontier) offsets =
      (check tape size frontier offsets).map
        (fun f => (stateAt tape size initial bytes f, offsets.map bytes)) := by
  induction offsets generalizing frontier with
  | nil => rfl
  | cons x xs ih =>
    have step : check tape size frontier (x::xs) =
        (touch tape size frontier x).bind fun f => check tape size f xs := by
      simp only [check, List.foldlM_cons, Option.bind_eq_bind]
    rw [stream, step, fetch_eq]
    cases touch tape size frontier x with
    | none => rfl
    | some f =>
      simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some, ih]
      cases check tape size f xs <;> rfl

/-- In particular, crossing a page boundary can evict the beginning of
the same field. The reader consumes the earlier bytes before that eviction. -/
theorem stream_span (tape : ByteArray) (size : Nat) (initial bytes : Memory)
    (frontier pos len : Nat) :
    stream tape size bytes (stateAt tape size initial bytes frontier)
      ((List.range len).map (pos + ·)) =
      (span tape size frontier pos len).map
        (fun f => (stateAt tape size initial bytes f, (List.range len).map fun i => bytes (pos+i))) := by
  rw [span_eq, stream_eq, List.map_map]
  rfl

/-- Every successful field read agrees with slicing the authenticated
program, without retaining that entire program in the slot buffer. -/
theorem program_span (tape : ByteArray) (program : List UInt8) (initial : Memory)
    (frontier pos len : Nat) :
    let bytes : Memory := fun i => program[i]?.getD 0
    stream tape program.length bytes (stateAt tape program.length initial bytes frontier)
      ((List.range len).map (pos + ·)) =
      (span tape program.length frontier pos len).map
        (fun f => (stateAt tape program.length initial bytes f, (program.drop pos).take len)) := by
  dsimp only
  rw [stream_span]
  cases used : span tape program.length frontier pos len with
  | none => rfl
  | some f =>
    have ok := (span_ok.mp used).2
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, true_and]
    have bound : len ≤ program.length-pos := by
      by_cases empty : len = 0
      · omega
      have := (ok (len-1) (by omega)).1
      omega
    apply List.ext_getElem (by simp [Nat.min_eq_left bound])
    intro i hi _
    simp only [List.length_map, List.length_range] at hi
    rw [List.getElem_map, List.getElem_range, List.getElem_take, List.getElem_drop]
    simp [List.getElem?_eq_getElem (ok i hi).1]

end RegScript.Zstd.PageRead

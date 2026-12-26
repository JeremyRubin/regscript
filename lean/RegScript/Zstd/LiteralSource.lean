import RegScript.ZstdEntropy

/-! Shared cursor semantics for interleaved literal requests. -/
namespace RegScript.Zstd.LiteralSource

-- The plain pointer advances on a raw copy and stays fixed for a run.
-- Each Huffman stream owns its own reverse bit cursor.
inductive Source where
  | plain (bytes : ByteArray) (offset : Nat)
  | repeated (value : UInt8)
  | coded (lookup : Nat → Option Code) (log : Nat) (input : ByteArray) (left : Nat)

structure Segment where
  source : Source
  available : Nat

def read (s : Source) (out : ByteArray) (n : Nat) : Option (Source × ByteArray) := do
  match s with
  | .plain bytes i => return (.plain bytes (i+n), out ++ bytes.extract i (i+n))
  | .repeated v => return (s, out ++ ByteArray.mk (Array.replicate n v))
  | .coded lookup log input left =>
    guard (log ≤ 11)
    let (left, out) ← grouped lookup log input left out n
    return (.coded lookup log input left, out)

def finished : Source → Bool
  | .coded _ _ _ left => left == 0
  | _ => true

private theorem replicate_add (a b : Nat) (v : UInt8) :
    ByteArray.mk (Array.replicate (a+b) v) =
      ByteArray.mk (Array.replicate a v) ++ ByteArray.mk (Array.replicate b v) := by
  apply ByteArray.ext
  simp

theorem read_append (s : Source) (out : ByteArray) (a b : Nat) :
    read s out (a+b) = (do
      let (s, out) ← read s out a
      read s out b) := by
  cases s with
  | plain bytes i =>
    simp [read, ByteArray.append_assoc, ← Nat.add_assoc,
      ByteArray.extract_append_extract, Nat.min_eq_left, Nat.max_eq_right]
  | repeated v => simp [read, replicate_add, ByteArray.append_assoc]
  | coded lookup log input left =>
    by_cases ok : log ≤ 11
    · simp only [read, guard, if_pos ok, grouped_eq _ _ _ _ _ _ ok,
        scalar_append, bind, pure, Option.bind_some, Option.bind_assoc]
    · simp [read, guard, ok]
      rfl

def remaining (segments : List Segment) := (segments.map Segment.available).sum

/-- Decode all still available symbols and require exact stream ends. -/
def drain (out : ByteArray) : List Segment → Option ByteArray
  | [] => some out
  | s :: ss => do
    let (cursor, out) ← read s.source out s.available
    guard (finished cursor)
    drain out ss

/-- Copy one request, switching cursors at each segment boundary.
Zero-count segments are checked too, including the empty fourth
stream when three full segments already supply all the literals. -/
def copy (out : ByteArray) (n : Nat) : List Segment → Option (ByteArray × List Segment)
  | [] => if n = 0 then some (out, []) else none
  | s :: ss => do
    let count := min n s.available
    let (cursor, out) ← read s.source out count
    if count < s.available then return (out, ⟨cursor, s.available - count⟩ :: ss)
    guard (finished cursor)
    copy out (n - count) ss

theorem copy_remaining {out n ss more rest}
    (ok : copy out n ss = some (more, rest)) : n + remaining rest = remaining ss := by
  induction ss generalizing out n with
  | nil =>
    simp [copy] at ok
    obtain ⟨rfl, _, rfl⟩ := ok
    rfl
  | cons s ss ih =>
    simp only [copy, bind, Option.bind_eq_some_iff] at ok
    rcases ok with ⟨⟨cursor, data⟩, _, h⟩
    split at h
    · simp at h
      obtain ⟨_, rfl⟩ := h
      simp [remaining]
      omega
    · simp [guard, Option.bind_eq_some_iff] at h
      have step := ih h.2
      simp [remaining] at *
      omega

theorem copy_drain (out : ByteArray) (n : Nat) (ss : List Segment)
    (fits : n ≤ remaining ss) :
    (do let (data, rest) ← copy out n ss; drain data rest) = drain out ss := by
  induction ss generalizing out n with
  | nil =>
    simp [remaining] at fits
    simp [copy, drain, fits]
  | cons s ss ih =>
    simp only [remaining, List.map_cons, List.sum_cons] at fits
    by_cases small : n < s.available
    · rw [copy, drain, Nat.min_eq_left (by omega), show s.available = n + (s.available - n) by omega]
      rw [read_append]
      simp only [bind, Option.bind_assoc]
      cases read s.source out n with
      | none => rfl
      | some result =>
        obtain ⟨cur, data⟩ := result
        simp [show n < n + (s.available - n) by omega, drain, Nat.add_sub_cancel_left]
    · rw [copy, drain, Nat.min_eq_right (by omega)]
      simp only [bind, Option.bind_assoc, Nat.lt_irrefl, ↓reduceIte]
      have step := ih (n := n - s.available) (fits := by unfold remaining; omega)
      simp only [bind] at step
      simp only [step]

/-- The caller may split requests at sequence boundaries, at 2 KiB page
boundaries or at both. The final emit copies any trailing literals. -/
def requests (out : ByteArray) (ss : List Segment) : List Nat → Option ByteArray
  | [] => drain out ss
  | n :: ns => do
    let (out, pending) ← copy out n ss
    requests out pending ns

theorem requests_eq (out : ByteArray) (ss : List Segment) (ns : List Nat)
    (fits : ns.sum ≤ remaining ss) : requests out ss ns = drain out ss := by
  induction ns generalizing out ss with
  | nil => rfl
  | cons n ns ih =>
    rw [List.sum_cons] at fits
    rw [requests, ← copy_drain out n ss (by omega)]
    cases step : copy out n ss with
    | none => rfl
    | some pair =>
      obtain ⟨data, rest⟩ := pair
      exact ih data rest (by have := copy_remaining step; omega)


def stream (tree : Huffman) (input : ByteArray) (left n : Nat) : Segment :=
  ⟨.coded (prepareTable tree.runs) tree.log input left, n⟩

end RegScript.Zstd.LiteralSource

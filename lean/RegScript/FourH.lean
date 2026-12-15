import RegScript.LZ4Block

/-! The output stage of Julian Moik's 4h format, after Huffman decoding.
LZ4 and 4h share the byte-at-a-time semantics for an overlapping backward
copy. Their token encodings, distance tables and wire headers differ. -/
namespace RegScript.FourH

open LZ4Block (Bytes copyMatch copyMatch_length)

structure Recent where
  first : Nat := 1
  second : Nat := 2
  third : Nat := 3
deriving DecidableEq, Repr

inductive Distance where
  | new (offset : Nat)
  | first | second | third
deriving DecidableEq, Repr

/-- A new distance is always inserted, even when the table contains it. -/
def resolve (r : Recent) : Distance → Nat × Recent
  | .new d => (d, ⟨d, r.first, r.second⟩)
  | .first => (r.first, r)
  | .second => (r.second, ⟨r.second, r.first, r.third⟩)
  | .third => (r.third, ⟨r.third, r.first, r.second⟩)

def select (r : Recent) (d : Nat) :=
  if d = r.first then Distance.first else if d = r.second then .second
  else if d = r.third then .third else .new d

theorem select_resolves (r : Recent) (d : Nat) : (resolve r (select r d)).1 = d := by
  unfold select
  by_cases a : d = r.first
  · rw [if_pos a]; exact a.symm
  rw [if_neg a]
  by_cases b : d = r.second
  · rw [if_pos b]; exact b.symm
  rw [if_neg b]
  by_cases c : d = r.third
  · rw [if_pos c]; exact c.symm
  rw [if_neg c]; rfl

inductive Token (δ : Type) where
  | literal (byte : UInt8)
  | copy (length : Nat) (offset : δ)
deriving Repr

def Token.width : Token δ → Nat
  | .literal _ => 1
  | .copy length _ => length

/-- A literal or a legal copy updates the newest-first output history. -/
def emit (cap : Nat) (out : Bytes) : Token Nat → Option Bytes
  | .literal byte => if out.length < cap then some (byte :: out) else none
  | .copy len d =>
    if 3 ≤ len ∧ len ≤ 65538 ∧ 0 < d ∧ d ≤ out.length ∧ out.length + len ≤ cap
    then copyMatch d len out else none

theorem emit_bounds {cap : Nat} {out next : Bytes} {tok : Token Nat}
    (ok : emit cap out tok = some next) :
    next.length = out.length + tok.width ∧ out.length < next.length ∧ next.length ≤ cap := by
  cases tok with
  | literal b =>
    simp [emit] at ok
    obtain ⟨_, rfl⟩ := ok
    simp [Token.width]; omega
  | copy n d =>
    simp only [emit] at ok
    split at ok
    · have := copyMatch_length ok
      simp [Token.width]; omega
    · cases ok

def unpack (r : Recent) : Token Distance → Token Nat × Recent
  | .literal b => (.literal b, r)
  | .copy n code => let (d, r') := resolve r code; (.copy n d, r')

def pack (r : Recent) : List (Token Nat) → List (Token Distance)
  | [] => []
  | .literal b :: tail => .literal b :: pack r tail
  | .copy n d :: tail =>
    let code := select r d
    .copy n code :: pack (resolve r code).2 tail

def execute (cap : Nat) (r : Recent) (out : Bytes) : List (Token Distance) → Option Bytes
  | [] => if out.length = cap then some out else none
  | t :: tail => do
    let (plain, next) := unpack r t
    execute cap next (← emit cap out plain) tail

def expand (cap : Nat) (out : Bytes) : List (Token Nat) → Option Bytes
  | [] => if out.length = cap then some out else none
  | t :: tail => do expand cap (← emit cap out t) tail

/-- Encoding references using the recent-distance table preserves the whole
output (and rejection) for every sequence of literal and copy commands. -/
theorem recent_roundtrip (cap : Nat) (r : Recent) (out : Bytes) (tokens : List (Token Nat)) :
    execute cap r out (pack r tokens) = expand cap out tokens := by
  induction tokens generalizing r out with
  | nil => rfl
  | cons t tail ih =>
    cases t with
    | literal b =>
      simp only [pack, execute, unpack, expand]
      cases emit cap out (.literal b) <;> simp [ih]
    | copy n d =>
      simp only [pack, execute, unpack, expand, select_resolves]
      cases emit cap out (.copy n d) <;> simp [ih]

/-- Successful output has the declared length, and processing the token
stream took at most one literal/copy command per output byte. -/
theorem execution_bound {cap : Nat} {r : Recent} {out next : Bytes}
    {ts : List (Token Distance)} (ok : execute cap r out ts = some next) :
    next.length = cap ∧ out.length + ts.length ≤ next.length := by
  induction ts generalizing r out with
  | nil =>
    simp [execute] at ok
    obtain ⟨eq, rfl⟩ := ok
    simp [eq]
  | cons t tail ih =>
    simp only [execute] at ok
    cases e : emit cap out (unpack r t).1 with
    | none => simp [e] at ok
    | some s =>
      simp [e] at ok
      have ⟨size, bound⟩ := ih ok
      have growth := (emit_bounds e).2.1
      simp only [List.length_cons]; omega

end RegScript.FourH

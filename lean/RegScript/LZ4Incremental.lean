import RegScript.LZ4Block

namespace RegScript.LZ4Block.Incremental

inductive Phase where
  | token (first : Bool)
  | literals (pending total matchCode : Nat) (first : Bool)
  | match (pending distance : Nat)
  | done

/-- The unread input and the remaining sequence and output allowances.
History is newest first. Ring placement is handled by a separate relation. -/
structure State where
  source : Bytes
  room : Nat
  history : Bytes
  fuel : Nat
  phase : Phase

def start (wire : Bytes) (size fuel : Nat) : State :=
  ⟨wire, size, [], fuel, .token true⟩

private def finishMatch (s : State) (pending distance : Nat) : Option Bytes := do
  let expanded ← copyMatch distance pending s.history
  decodeLoop s.fuel s.source (s.room - pending) expanded false

private def finishLiterals (s : State) (total code : Nat) (first : Bool) : Option Bytes := do
  match ← closeLiterals s.source s.room s.history.length total code first with
  | .done => some s.history
  | .match rest distance count => finishMatch {s with source := rest} count distance

/-- The reference result remaining at any reachable suspension point. -/
def finish (s : State) : Option Bytes :=
  match s.phase with
  | .token first => decodeLoop s.fuel s.source s.room s.history first
  | .done => some s.history
  | .match pending distance => finishMatch s pending distance
  | .literals pending total code first =>
    finishLiterals {s with
      source := s.source.drop pending
      room := s.room - pending
      history := (s.source.take pending).reverse ++ s.history} total code first

/-- One parser action or bounded copy. Calls reaching the end of their
output span may suspend between any two actions. -/
def advance (space : Nat) (s : State) : Option State := do
  match s.phase with
  | .done => some s
  | .token first =>
    match s.fuel with
    | 0 => none
    | fuel + 1 =>
      let lits ← openLiterals s.source s.room
      some {s with
        source := lits.source
        fuel := fuel
        phase := .literals lits.count lits.count lits.matchCode first}
  | .literals 0 total code first =>
    match ← closeLiterals s.source s.room s.history.length total code first with
    | .done => some {s with phase := .done}
    | .match rest distance count =>
      some {s with source := rest, phase := .match count distance}
  | .literals (pending + 1) total code first =>
    let n := min space (pending + 1)
    some {s with
      source := s.source.drop n
      room := s.room - n
      history := (s.source.take n).reverse ++ s.history
      phase := .literals (pending + 1 - n) total code first}
  | .match 0 _ => some {s with phase := .token false}
  | .match (pending + 1) distance =>
    let n := min space (pending + 1)
    let history ← copyMatch distance n s.history
    some {s with
      room := s.room - n
      history := history
      phase := .match (pending + 1 - n) distance}

private theorem splitLiteral (wire : Bytes) (n pending : Nat) (fits : n ≤ pending) :
    (wire.drop n).drop (pending - n) = wire.drop pending ∧
    ((wire.drop n).take (pending - n)).reverse ++ (wire.take n).reverse =
      (wire.take pending).reverse := by
  have commute : n + (pending - n) = pending := by omega
  constructor
  · rw [List.drop_drop, commute]
  · rw [← List.reverse_append, ← List.take_add, commute]

/-- A parser action, a partial copy, and even an immediate rejection
preserve the reference result. The copy size is arbitrary. -/
theorem advance_eq (space : Nat) (s : State) :
    (advance space s).bind finish = finish s := by
  cases s with
  | mk source room history fuel phase =>
    cases phase with
    | done => rfl
    | token first =>
      cases fuel with
      | zero => rfl
      | succ fuel =>
        simp only [advance, finish, decodeLoop_token]
        cases openLiterals source room <;> rfl
    | literals pending total code first =>
      cases pending with
      | zero =>
        simp only [advance, finish, finishLiterals, List.drop_zero, Nat.sub_zero,
          List.take_zero, List.reverse_nil, List.nil_append]
        cases closeLiterals source room history.length total code first with
        | none => rfl
        | some tail => cases tail <;> rfl
      | succ pending =>
        let n := min space (pending + 1)
        have fits : n ≤ pending + 1 := Nat.min_le_right _ _
        have pieces := splitLiteral source n (pending + 1) fits
        have remaining : room - n - (pending + 1 - n) = room - (pending + 1) := by omega
        change finishLiterals
          ⟨(source.drop n).drop (pending + 1 - n), room - n - (pending + 1 - n),
            ((source.drop n).take (pending + 1 - n)).reverse ++
              ((source.take n).reverse ++ history), fuel,
            .literals (pending + 1 - n) total code first⟩ total code first = _
        rw [← List.append_assoc, pieces.1, pieces.2, remaining]
        rfl
    | «match» pending distance =>
      cases pending with
      | zero => simp [advance, finish, finishMatch, copyMatch]
      | succ pending =>
        let n := min space (pending + 1)
        have fits : n ≤ pending + 1 := Nat.min_le_right _ _
        have remaining : room - n - (pending + 1 - n) = room - (pending + 1) := by omega
        have splitCopy := copyMatch_add distance n (pending + 1 - n) history
        have add : n + (pending + 1 - n) = pending + 1 := by omega
        rw [add] at splitCopy
        simp only [advance, finish, finishMatch]
        change ((copyMatch distance n history).bind _).bind finish =
          (copyMatch distance (pending + 1) history).bind _
        rw [splitCopy]
        dsimp [n] at remaining
        cases copyMatch distance n history <;> simp [finish, finishMatch, remaining, n]

theorem start_eq (wire : Bytes) (size fuel : Nat) (fits : size ≤ 4000000) :
    (finish (start wire size fuel)).map List.reverse = decode wire size fuel := by
  simp [start, finish, decode, fits]

/-- A complete run may choose a new copy bound at each action. -/
inductive Returns : State → Option Bytes → Prop where
  | done (s : State) (finished : s.phase = .done) : Returns s (some s.history)
  | reject {s : State} (space : Nat) (failed : advance space s = none) : Returns s none
  | more {s t : State} {output : Option Bytes} (space : Nat)
      (next : advance space s = some t) (rest : Returns t output) : Returns s output

theorem Returns.eq_finish {s : State} {output : Option Bytes} (run : Returns s output) :
    output = finish s := by
  induction run with
  | done s finished => simp [finish, finished]
  | @reject s space failed => simpa [failed] using advance_eq space s
  | @more s _ _ space next _ ih =>
    rw [ih]
    simpa [next] using advance_eq space s

theorem Returns.eq_decode {wire : Bytes} {size fuel : Nat} {out : Option Bytes}
    (bounded : size ≤ 4000000) (run : Returns (start wire size fuel) out) :
    out.map List.reverse = decode wire size fuel := by
  rw [run.eq_finish]
  exact start_eq wire size fuel bounded

end RegScript.LZ4Block.Incremental

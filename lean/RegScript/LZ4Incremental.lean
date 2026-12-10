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

/-- All pending reads and writes fit, and a match reads initialized history.
A literal's total length survives suspensions for the final-tail check. -/
def State.Valid (size : Nat) (s : State) : Prop :=
  s.history.length + s.room = size ∧
    match s.phase with
    | .token _ => True
    | .literals n total code _ =>
      n ≤ s.room ∧ n ≤ s.source.length ∧ n ≤ total ∧ total ≤ size ∧ code ≤ 15
    | .match n distance =>
      n ≤ s.room ∧ 0 < distance ∧ distance ≤ 16384 ∧ distance ≤ s.history.length
    | .done => s.room = 0

theorem start_valid (source : Bytes) (size fuel : Nat) : (start source size fuel).Valid size := by
  simp [start, State.Valid]

private theorem close_done {source : Bytes} {room produced total code : Nat}
    {first : Bool} (ok : closeLiterals source room produced total code first = some .done) :
    room = 0 := by
  cases source with
  | nil =>
    simp [closeLiterals] at ok
    exact ok.1
  | cons lo rest =>
    cases rest with
    | nil => simp [closeLiterals] at ok
    | cons hi rest =>
      simp only [closeLiterals] at ok
      split at ok <;> try contradiction
      generalize readLength code 4 (room - 5) rest = parsed at ok
      cases parsed <;> simp [Option.bind] at ok

theorem advance_valid {s t : State} {space size : Nat} (valid : s.Valid size)
    (ok : advance space s = some t) : t.Valid size := by
  obtain ⟨source, room, history, fuel, phase⟩ := s
  cases phase with
  | done =>
    cases ok
    exact valid
  | token first =>
    dsimp [State.Valid] at valid
    cases fuel with
    | zero => contradiction
    | succ fuel =>
      cases read : openLiterals source room with
      | none => simp [advance, read, Option.bind] at ok
      | some lits =>
        obtain ⟨inRoom, inSource, code⟩ := openLiterals_bounds read
        simp [advance, read, Option.bind] at ok
        subst t
        exact ⟨valid.1, inRoom, inSource, Nat.le_refl _, by have := valid.1; omega, code⟩
  | literals pending total code first =>
    dsimp [State.Valid] at valid
    obtain ⟨sizeEq, inRoom, inSource, leTotal, totalBound, codeBound⟩ := valid
    cases pending with
    | zero =>
      cases endOf : closeLiterals source room history.length total code first with
      | none => simp [advance, endOf, Option.bind] at ok
      | some endPhase =>
        cases endPhase with
        | done =>
          simp [advance, endOf, Option.bind] at ok
          subst t
          exact ⟨sizeEq, close_done endOf⟩
        | «match» suffix distance count =>
          simp [advance, endOf, Option.bind] at ok
          subst t
          exact ⟨sizeEq, closeLiterals_match_bounds endOf⟩
    | succ pending =>
      cases ok
      let n := min space (pending + 1)
      have np : n ≤ pending + 1 := Nat.min_le_right _ _
      change ((source.take n).reverse ++ history).length + (room - n) = size ∧ _
      constructor
      · simp [Nat.min_eq_left (show n ≤ source.length by omega)]
        omega
      · change pending + 1 - n ≤ room - n ∧
          pending + 1 - n ≤ (source.drop n).length ∧
          pending + 1 - n ≤ total ∧ total ≤ size ∧ code ≤ 15
        simp only [List.length_drop]
        exact ⟨by omega, by omega, by omega, totalBound, codeBound⟩
  | «match» pending distance =>
    dsimp [State.Valid] at valid
    obtain ⟨sizeEq, inRoom, distancePos, window, initialized⟩ := valid
    cases pending with
    | zero =>
      cases ok
      exact ⟨sizeEq, trivial⟩
    | succ pending =>
      let n := min space (pending + 1)
      have np : n ≤ pending + 1 := Nat.min_le_right _ _
      cases copied : copyMatch distance n history with
      | none => simp [advance, ← show n = min space (pending + 1) from rfl, copied, Option.bind] at ok
      | some expanded =>
        have grown := copyMatch_length copied
        simp [advance, ← show n = min space (pending + 1) from rfl, copied, Option.bind] at ok
        subst t
        change expanded.length + (room - n) = size ∧
          pending + 1 - n ≤ room - n ∧ 0 < distance ∧ distance ≤ 16384 ∧ distance ≤ expanded.length
        exact ⟨by omega, by omega, distancePos, window, by omega⟩

private def Phase.rank : Phase → Nat
  | .literals .. => 2
  | .match .. => 1
  | _ => 0

def State.rank (s : State) : Nat :=
  3 * (s.fuel + s.room) + s.phase.rank

/-- Parsing a token spends a sequence, copying spends output room, and
closing a copy with zero pending bytes advances the phase. -/
theorem advance_decreases {s t : State} {space size : Nat} (valid : s.Valid size)
    (active : s.phase ≠ .done) (positive : 0 < space) (ok : advance space s = some t) :
    t.rank < s.rank := by
  obtain ⟨source, room, history, fuel, phase⟩ := s
  cases phase with
  | done => exact False.elim (active rfl)
  | token first =>
    cases fuel with
    | zero => contradiction
    | succ fuel =>
      cases read : openLiterals source room with
      | none => simp [advance, read, Option.bind] at ok
      | some lits =>
        simp [advance, read, Option.bind] at ok
        subst t
        simp [State.rank, Phase.rank]
        omega
  | literals pending total code first =>
    dsimp [State.Valid] at valid
    cases pending with
    | zero =>
      cases endOf : closeLiterals source room history.length total code first with
      | none => simp [advance, endOf, Option.bind] at ok
      | some endPhase =>
        cases endPhase <;> simp [advance, endOf, Option.bind] at ok <;> subst t <;>
          simp [State.rank, Phase.rank]
    | succ pending =>
      cases ok
      have n : 0 < min space (pending + 1) := by omega
      simp [State.rank, Phase.rank]
      have := valid.2.1
      omega
  | «match» pending distance =>
    dsimp [State.Valid] at valid
    cases pending with
    | zero =>
      cases ok
      simp [State.rank, Phase.rank]
    | succ pending =>
      have n : 0 < min space (pending + 1) := by omega
      cases copied : copyMatch distance (min space (pending + 1)) history with
      | none => simp [advance, copied, Option.bind] at ok
      | some expanded =>
        simp [advance, copied, Option.bind] at ok
        subst t
        simp [State.rank, Phase.rank]
        have := valid.2.1
        omega

theorem returns (chooseSpace : State → Nat) (positive : ∀ s, 0 < chooseSpace s)
    (s : State) {size : Nat} (valid : s.Valid size) :
    Returns s (finish s) := by
  by_cases done : s.phase = .done
  · have eq : finish s = some s.history := by simp [finish, done]
    rw [eq]
    exact .done s done
  · cases next : advance (chooseSpace s) s with
    | none =>
      have eq := advance_eq (chooseSpace s) s
      rw [next] at eq
      exact eq ▸ .reject _ next
    | some t =>
      have smaller := advance_decreases valid done (positive s) next
      have rest := returns chooseSpace positive t (advance_valid valid next)
      have eq : finish t = finish s := by simpa [next] using advance_eq (chooseSpace s) s
      exact eq ▸ .more _ next rest
termination_by s.rank

end RegScript.LZ4Block.Incremental

import RegScript.Nano.Base
import RegScript.ReleaseControl

namespace RegScript.NanoBase.ControlProgram
open VM ReleaseControl

/-- The decoder supplies code and static ordinals. Services supply scalar
bodies for instructions and the output pin of a canonical IF read. -/
structure Services (n : Nat) where
  enter : Body n
  debit : Nat → Body n
  atom : List Nat → Nat → Nat → Atom → Body n
  condition : List Nat → UInt8 → Body n
  chosen : Fin n

/-- Specialize the loop body at each public ordinal. Values read from
witnesses and registers influence branches at execution time. -/
def sequence (pieces : α → Body n) : List α → Body n
  | [] => .skip
  | a::as => .seq (pieces a) (sequence pieces as)

mutual
  def instruction (s : Services n) (ords : List Nat) (ifs : Nat) (i : Instr) : Body n :=
    .seq s.enter <| match i with
      | .atom pc a => s.atom ords ifs pc a
      | .branch c yes no => .seq (s.condition ords c)
          (.branch s.chosen (block s ords (ifs+1) yes) (block s ords (ifs+1) no))
      | .loop last bytes body =>
        if bytes = 0 then .reject else
          .seq (s.debit ((bytes+7)/8))
            (sequence (fun i => block s (i::ords) ifs body) (List.range (last.toNat+1)))
  def block (s : Services n) (ords : List Nat) (ifs : Nat) : List Instr → Body n
    | [] => .skip
    | i::is => .seq (instruction s ords ifs i) (block s ords ifs is)
end

private def asBoolean : Bytes × σ → Option (Bool × σ)
  | ([],s) => some (false,s)
  | ([1],s) => some (true,s)
  | _ => none

structure Refines (s : Services n) (read : Frame n → σ) (e : Effects σ) (call : Invoke σ) : Prop where
  enter : ∀ f, (run s.enter f).map read = (e.debit 1 (read f)).map e.dispatch
  debit : ∀ ticks f, (run (s.debit ticks) f).map read = e.debit ticks (read f)
  atom : ∀ ords ifs pc op f,
    (run (s.atom ords ifs pc op) f).map read = runAtom e call ords ifs pc (read f) op
  condition : ∀ ords c f, (run (s.condition ords c) f).map (fun t => (t s.chosen,read t)) =
    (e.source ords c (read f)).bind asBoolean

private theorem map_bind (read : α → β) (x : Option α) (f : α → Option α) (g : β → Option β)
    (h : ∀ a, (f a).map read = g (read a)) :
    (x.bind f).map read = (x.map read).bind g := by cases x <;> simp [h]

private theorem sequence_eq (pieces : α → Body n) (op : σ → α → Option σ)
    (read : Frame n → σ) (h : ∀ i f, (run (pieces i) f).map read = op (read f) i)
    (xs : List α) (f : Frame n) :
    (run (sequence pieces xs) f).map read = xs.foldlM op (read f) := by
  induction xs generalizing f with
  | nil => rfl
  | cons i is ih =>
    rw [sequence, run, map_bind _ _ _ (fun v => is.foldlM op v) ih, h, List.foldlM_cons]
    rfl

private theorem branch_eq (s : Services n) (read : Frame n → σ) (e : Effects σ) (call : Invoke σ)
    (h : Refines s read e call) (ords : List Nat) (c : UInt8) (f : Frame n)
    (y z : Body n) (yes no : σ → Option σ)
    (hy : ∀ t, (run y t).map read = yes (read t)) (hz : ∀ t, (run z t).map read = no (read t)) :
    (run (.seq (s.condition ords c) (.branch s.chosen y z)) f).map read =
      (e.source ords c (read f)).bind (fun (v,t) => match v with
        | [] => no t | [1] => yes t | _ => none) := by
  have next (v : Bytes × σ) :
      (asBoolean v).bind (fun (b,t) => if b then yes t else no t) =
        (match v.1 with | [] => no v.2 | [1] => yes v.2 | _ => none) := by
    rcases v with ⟨v,t⟩
    cases v with
    | nil => rfl
    | cons x xs =>
      cases xs with
      | nil => by_cases one : x = 1 <;> simp [asBoolean, one]
      | cons => by_cases one : x = 1 <;> simp [asBoolean, one]
  rw [run]
  have step : ∀ out : Frame n, (run (.branch s.chosen y z) out).map read =
      if out s.chosen then yes (read out) else no (read out) := by
    intro out
    cases hh : out s.chosen <;> simp [run, hh, hy, hz]
  have src := h.condition ords c f
  have both := congrArg (fun a : Option (Bool × σ) => a.bind (fun (b,t) => if b then yes t else no t)) src
  rw [Option.bind_assoc] at both
  simp only [next] at both
  cases src : e.source ords c (read f) with
  | none =>
    cases rr : run (s.condition ords c) f <;> first | solve | simp | simpa [rr, step, src] using both
  | some v =>
    obtain ⟨vs,t⟩ := v
    cases vs with
    | nil =>
      cases rr : run (s.condition ords c) f <;> first | solve | simp | simpa [rr, step, src] using both
    | cons x xs =>
      cases xs <;> by_cases one : x = 1 <;>
        cases rr : run (s.condition ords c) f <;> first | solve | simp [*] | simpa [rr, step, src, one] using both

mutual
  theorem instruction_eq (s : Services n) (read : Frame n → σ) (e : Effects σ) (call : Invoke σ)
      (h : Refines s read e call) (ords : List Nat) (ifs : Nat) (i : Instr) (f : Frame n) :
      (run (instruction s ords ifs i) f).map read = execInstr e call ords ifs (read f) i := by
    cases i <;> rw [instruction, run, execInstr]
    all_goals
      have charged := h.enter f
      cases hd : e.debit 1 (read f) <;> cases hf : run s.enter f <;>
        simp only [hd, hf, Option.map_none, Option.map_some, Option.some.injEq,
          reduceCtorEq] at charged
      all_goals try contradiction
      all_goals try rfl
      simp only [bind, Option.bind_some]
      rw [← charged]
    case atom.some.some pc a f' t => exact h.atom .. 
    case branch.some.some c ys ns f' t =>
      have branch := branch_eq s read e call h ords c t (block s ords (ifs+1) ys) (block s ords (ifs+1) ns)
        (fun st => execList e call ords (ifs+1) st ys) (fun st => execList e call ords (ifs+1) st ns)
        (block_eq s read e call h ords (ifs+1) ys) (block_eq s read e call h ords (ifs+1) ns)
      refine branch.trans ?_
      cases hx : e.source ords c (read t) with
      | none => rfl
      | some v =>
        obtain ⟨vs,st⟩ := v
        cases vs with
        | nil => rfl
        | cons x xs => cases xs <;> by_cases one : x = 1 <;> simp [one]
    case loop.some.some last bytes body f' t =>
      by_cases zero : bytes = 0
      · subst bytes; rfl
      · simp only [zero, ↓reduceIte, run, guard, show 0 < bytes by omega, pure, Option.bind_some]
        rw [map_bind _ _ _ (fun st => (List.range (last.toNat+1)).foldlM
          (fun st ord => execList e call (ord::ords) ifs st body) st)
          (sequence_eq (fun i => block s (i::ords) ifs body)
            (fun st ord => execList e call (ord::ords) ifs st body) read
            (fun i => block_eq s read e call h (i::ords) ifs body) _), h.debit]
  theorem block_eq (s : Services n) (read : Frame n → σ) (e : Effects σ) (call : Invoke σ)
      (h : Refines s read e call) (ords : List Nat) (ifs : Nat) (code : List Instr) (f : Frame n) :
      (run (block s ords ifs code) f).map read = execList e call ords ifs (read f) code := by
    cases code with
    | nil => rfl
    | cons i is =>
      rw [block, run, map_bind _ _ _ (fun st => execList e call ords ifs st is) (block_eq s read e call h ords ifs is),
        instruction_eq s read e call h, execList]
      rfl
end

end RegScript.NanoBase.ControlProgram

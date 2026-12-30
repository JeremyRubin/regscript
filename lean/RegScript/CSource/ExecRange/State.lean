import RegScript.CSource.ExecRange.Step

namespace RegScript.CSource.ExecRange
open Driver ReleaseExecHeader

abbrev Machine (σ : Type) := Step.State σ
abbrev Transition (σ : Type) := Machine σ → Option (Status × Machine σ)

/-- The callee while-loop checks its baseline before entering rs_walk_step. -/
def guarded (floor : Nat) (step : Transition σ) (s : Machine σ) :=
  if floor < s.depth.toNat ∨ s.pos < s.limit then step s else none

/-- A physical fragment stops at the next header chosen by its enclosing
range driver. INVALID discards the callee's partial payload. -/
inductive Runs (step : Transition σ) : Machine σ → Option (Machine σ) → Prop where
  | done (s) : Runs step s (some s)
  | invalid {s t} : step s = some (.invalid,t) → Runs step s none
  | more {s t out} : step s = some (.more,t) → Runs step t out → Runs step s out

theorem Runs.append {step : Transition σ} {a b out} (first : Runs step a (some b))
    (rest : Runs step b out) : Runs step a out := by
  generalize eq : some b = mid at first
  induction first with
  | done => cases eq; exact rest
  | invalid => cases eq
  | more move tail ih => exact .more move (ih eq)

/-- Ranges keep the caller's limit, active machine ordinal and every scratch
cell below the entry depth. Slots used by the range itself may change. -/
structure Kept (a b : Machine σ) : Prop where
  limit : b.limit = a.limit
  depth : b.depth = a.depth
  loops : b.loops = a.loops
  inLoop : b.inLoop = a.inLoop
  ordinal : b.ordinal = a.ordinal
  slots : ScratchPrefix a b

theorem Kept.refl (a : Machine σ) : Kept a a :=
  ⟨rfl,rfl,rfl,rfl,rfl,fun _ _ => rfl,fun _ _ => rfl⟩

theorem Kept.trans {a b c : Machine σ} (ab : Kept a b) (bc : Kept b c) : Kept a c :=
  ⟨bc.limit.trans ab.limit, bc.depth.trans ab.depth, bc.loops.trans ab.loops,
   bc.inLoop.trans ab.inLoop, bc.ordinal.trans ab.ordinal,
   fun i h => (bc.slots.1 i (by rwa [ab.depth])).trans (ab.slots.1 i h),
   fun i h => (bc.slots.2 i (by rwa [ab.loops])).trans (ab.slots.2 i h)⟩

/-- The cursor where this fragment returns is explicit. For an entire
range it is the entry limit. For one instruction it is the next header. -/
def Result (step : Transition σ) (a : Machine σ) (endPC : Nat) : Option σ → Prop
  | none => Runs step a none
  | some u => ∃ b, Runs step a (some b) ∧ b.pos.toNat = endPC ∧ Kept a b ∧ b.payload = u

theorem Result.bind {step : Transition σ} {a : Machine σ} {mid last : Nat}
    {first : Option σ} {f : σ → Option σ} (p : Result step a mid first)
    (rest : ∀ u b, first = some u → b.pos.toNat = mid → Kept a b → b.payload = u →
      Result step b last (f u)) : Result step a last (first.bind f) := by
  cases first with
  | none => exact p
  | some u =>
    obtain ⟨b, path, pos, saved, val⟩ := p
    have next := rest u b rfl pos saved val
    cases out : f u with
    | none => rw [out] at next; simpa [Result, out] using path.append next
    | some v =>
      rw [out] at next
      obtain ⟨c, moved, lastPC, kept, payload⟩ := next
      simp only [Option.bind_some, out]
      exact ⟨c, path.append moved, lastPC, saved.trans kept, payload⟩

/-- Only the current live slots are consulted. In a definition the caller
supplies logical outer ordinals and no lower scratch cell needs initialization. -/
structure At (outer ords : List Nat) (ifs pos limit : Nat) (c : Machine σ) : Prop where
  pc : c.pos.toNat = pos
  endPC : c.limit.toNat = limit
  repeatDepth : c.loops.toNat = ords.length
  depth : c.depth.toNat = ifs + ords.length
  active : activeOrds outer c = some ords
  inLoop : c.inLoop = !ords.isEmpty
  ordinal : c.ordinal = (ords.headD 0).toUInt8

theorem At.next {outer ords : List Nat} {ifs pos limit nextPC : Nat} {a b : Machine σ}
    (at_ : At outer ords ifs pos limit a) (same : Kept a b) (pc : b.pos.toNat = nextPC) :
    At outer ords ifs nextPC limit b :=
  ⟨pc, same.limit ▸ at_.endPC, same.loops ▸ at_.repeatDepth, same.depth ▸ at_.depth,
   (activeOrds_agree outer same.loops.symm same.slots).trans at_.active,
   same.inLoop.trans at_.inLoop, same.ordinal.trans at_.ordinal⟩

end RegScript.CSource.ExecRange

import RegScript.Nano.Directory.Read

namespace RegScript.NanoBase.DirectoryCode

/-- Shared-frame instructions preserve the caller's input invariants.
Scratch outside the state view can contain data from any preceding call. -/
structure Op (valid : Frame n → Prop) (view : Frame n → σ) where
  body : Body n
  effect : σ → Option σ
  correct : ∀ f, valid f → Option.Rel (fun g s => valid g ∧ view g = s) (run body f) (effect (view f))

def skip (valid : Frame n → Prop) (view : Frame n → σ) : Op valid view where
  body := .skip
  effect := some
  correct _ ok := .some ⟨ok,rfl⟩

def seq (a b : Op valid view) : Op valid view where
  body := .seq a.body b.body
  effect s := (a.effect s).bind b.effect
  correct f ok := by
    rw [run]
    have left := a.correct f ok
    cases mid : run a.body f <;> cases e : a.effect (view f) <;> rw [mid,e] at left
    · exact .none
    · cases left
    · cases left
    · obtain ⟨v,eq⟩ := Option.rel_some_some.mp left
      rw [Option.bind_some,Option.bind_some,←eq]
      exact b.correct _ v

/-- Dispatch over a bounded structural count. Field values and body
lengths themselves remain words in persistent registers. -/
def dispatch (valid : Frame n → Prop) (view : Frame n → σ) (bound : Nat) (ports : List (Fin n)) (value : σ → Nat)
    (encoded : ∀ f, address ports 0 f = value (view f)) (choose : Nat → Op valid view) : Op valid view where
  body := Compile.selectRows bound (fun i => (choose i).body) ports 0
  effect s := if value s < bound then (choose (value s)).effect s else none
  correct f ok := by
    rw [Compile.selectRows_eq,encoded]
    split
    · exact (choose _).correct f ok
    · exact .none

def stages (valid : Frame n → Prop) (view : Frame n → σ) (build : Nat → Op valid view) (i : Nat) : Nat → Op valid view
  | 0 => skip valid view
  | k+1 => seq (build i) (stages valid view build (i+1) k)

theorem stages_eq (valid : Frame n → Prop) (view : Frame n → σ) (build : Nat → Op valid view) (i k : Nat) (s : σ) :
    (stages valid view build i k).effect s =
      (List.range' i k).foldlM (fun st j => (build j).effect st) s := by
  induction k generalizing i s with
  | zero => rfl
  | succ k ih =>
    rw [stages, List.range'_succ, List.foldlM_cons]
    change ((build i).effect s).bind _ = ((build i).effect s).bind _
    cases (build i).effect s with
    | none => rfl
    | some st => exact ih (i+1) st

end RegScript.NanoBase.DirectoryCode

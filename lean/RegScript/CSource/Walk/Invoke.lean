import RegScript.CSource.Walk.RoutineCode
import RegScript.CSource.Walk.Start
import RegScript.CSource.ExecRange.State

namespace RegScript.CSource.RoutineCall
open ExecRange (Machine Transition)

/-- The caller's active ordinals remain in the machine. The local
scratch below the saved depth need never be read. -/
def start (wire : Bytes) (scratch : Driver.Scratch) (outer : List Nat) (ifs : Nat) (s : σ) :
    Machine σ :=
  let depth := (ifs+outer.length).toUInt32
  let loops := outer.length.toUInt32
  {Walk.start wire scratch s with
    depth := selected.depth depth loops
    loops := selected.loops depth loops
    inLoop := !outer.isEmpty
    ordinal := (outer.headD 0).toUInt8}

theorem start_eq (wire : Bytes) (scratch : Driver.Scratch) (outer : List Nat) (ifs : Nat) (s : σ) :
    start wire scratch outer ifs s =
      {Walk.start wire scratch s with
        depth := (ifs+outer.length).toUInt32
        loops := outer.length.toUInt32
        inLoop := !outer.isEmpty
        ordinal := (outer.headD 0).toUInt8} := by
  unfold start
  simp only [selected_eq,(stores _ _).1,(stores _ _).2]

def pending (floor : Nat) (s : Machine σ) : Bool :=
  selected.loop.pending floor s.depth.toNat s.pos s.limit

/-- A return discards local scratch. Both success and rejection require
a defined execution of each step selected by the imported while loop. -/
inductive Runs (floor : Nat) (step : Transition σ) : Machine σ → Option σ → Prop where
  | done {s} : pending floor s = false → Runs floor step s (some s.payload)
  | fail {s t tag} : pending floor s = true → step s = some (tag,t) →
      selected.loop.reject tag = true → Runs floor step s none
  | more {s t tag out} : pending floor s = true → step s = some (tag,t) →
      selected.loop.reject tag = false → Runs floor step t out → Runs floor step s out

theorem unique {floor : Nat} {step : Transition σ} {s a b}
    (first : Runs floor step s a) (second : Runs floor step s b) : a = b := by
  induction first generalizing b with
  | done stop => cases second <;> grind
  | fail more f rejected => cases second <;> grind
  | more more f ok _ ih =>
    cases second with
    | done => grind
    | fail => grind
    | more _ g _ tail =>
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (f.symm.trans g))
      exact ih tail

end RegScript.CSource.RoutineCall

import RegScript.CSource.Physical.Source

namespace RegScript.CSource.Physical
open VM ReleaseWords ResidentRegisters

variable {ctx : Invocation}

def readBind {f : ReleaseMachine.Op α} {g : α → ReleaseMachine.Op β}
    (a : Action ctx f) (preserves : Preserves a.run)
    (next : ∀ x, {k : Action ctx (g x) // Preserves k.run}) :
    {k : Action ctx (f >>= g) // Preserves k.run} :=
  ⟨bindAction a (fun x => (next x).val),preserves_bind preserves fun x => (next x).property⟩

theorem bind_same {f : ReleaseMachine.Op α} {a b : α → ReleaseMachine.Op β}
    (h : ∀ x, a x = b x) : (f >>= a) = (f >>= b) := by rw [funext h]

theorem Machine.retained {m t : Machine ctx} {x : ValueInput}
    (live : m.live x) (cells : t.cells = m.cells) (slots : t.table.slots = m.table.slots) :
    t.live x ∧ t.value x = m.value x := by
  have same : t.value x = m.value x := by
    unfold Machine.value
    rw [cells,show t.table.arena = m.table.arena from congrArg Prod.fst slots]
  refine ⟨?_,same⟩
  unfold Machine.live
  rw [cells,same]
  exact ValueInput.names.retain live slots

/-- Return a fresh result if one was computed. A missing replacement
means the C writer receives the saved span, including its address. -/
private def finish (m : Machine ctx) (dst : Nat) (x : ValueInput) (live : m.live x)
    (result : Option Bytes) : Option (Unit × Machine ctx) :=
  match result with
  | none => m.forward dst x live
  | some v => (write dst v).run m

private theorem finish_eq (m : Machine ctx) (dst : Nat) (x : ValueInput) (live : m.live x)
    (result : Option Bytes) :
    finish m dst x live result = (write dst (result.getD (m.value x))).run m := by
  cases result with
  | none => exact m.forward_eq dst x live
  | some v => rfl

private def afterRead {f : ReleaseMachine.Op (Option Bytes)} (a : Action ctx f)
    (keep : Preserves a.run) (m : Machine ctx) (dst : Nat) (x : ValueInput) (live : m.live x) :=
  match h : a.run m with
  | none => none
  | some (v,t) =>
    have held := keep m v t h
    finish t dst x (Machine.retained live held.1 held.2).1 v

private theorem afterRead_eq {f : ReleaseMachine.Op (Option Bytes)} (a : Action ctx f)
    (keep : Preserves a.run) (m : Machine ctx) (dst : Nat) (x : ValueInput) (live : m.live x) :
    afterRead a keep m dst x live =
      (a.run m).bind (fun (v,t) => (write dst (v.getD (m.value x))).run t) := by
  unfold afterRead
  split
  · rename_i miss
    rw [miss]; rfl
  · rename_i v t hit
    obtain ⟨cells,slots⟩ := keep m v t hit
    rw [finish_eq,(Machine.retained live cells slots).2,hit]
    rfl

def Source.writeResult {f : ReleaseMachine.Op Bytes} {g : Bytes → ReleaseMachine.Op (Option Bytes)}
    (input : Source ctx f) (run : ∀ v, Action ctx (g v)) (keep : ∀ v, Preserves (run v).run) (dst : Nat) :
    Action ctx (do
      let v ← f
      let result ← g v
      ReleaseMachine.write dst (result.getD v)) where
  run m := match h : input.run m with
    | none => none
    | some (x,t) =>
      afterRead (run (t.value x)) (keep _) t dst x (input.live m x t h)
  correct m := by
    change _ = (f (view m)).bind fun (v,s) =>
      (g v s).bind fun (result,z) => ReleaseMachine.write dst (result.getD v) z
    rw [←input.correct m]
    dsimp only
    split
    · rename_i miss
      rw [miss]; rfl
    · rename_i x t got
      conv => rhs; rw [got]
      rw [afterRead_eq]
      exact (bindAction (run (t.value x)) fun v => write dst (v.getD (t.value x))).correct t

end RegScript.CSource.Physical

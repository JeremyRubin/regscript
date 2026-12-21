import RegScript.CSource.Physical.Effects
import RegScript.CSource.Physical.Receive

namespace RegScript.CSource.Physical
open VM DeclaredBanks ResidentRegisters

variable {ctx : Invocation}

private abbrev Result := Option (CellWrite.Span × Table)

private def Ready (m : Machine ctx) (out : Result) : Prop :=
  ∀ v t, out = some (v,t) → t.valid ∧ t.fits ctx.bankBytes ∧
    v.len ≤ 520 ∧ v.valid (m.cells.shared ctx.backing ctx.bankBytes t.arena)

/-- The saved span refers to the bytes remaining after the bank
operation. The register changes only after the debit succeeds. -/
private def deliver (r : Register) (cost : Nat → Nat) (m : Machine ctx)
    (out : Result) (ready : Ready m out) : Option (Unit × Machine ctx) :=
  match out with
  | none => none
  | some (v,t) => do
    have good := ready v t rfl
    let paid ← m.balance.pay (cost v.len)
    let file := m.cells.withBanks ctx.backing ctx.bankBytes t.arena
    let written := file.receive providers r v good.2.2.2 good.2.2.1
    return ((),{m with table := t,valid := good.1,fits := good.2.1,balance := paid,cells := written})

private def values (m : Machine ctx) (out : Result) :=
  out.map fun (v,t) => (v.bytes (m.cells.shared ctx.backing ctx.bankBytes t.arena),t)

private def project (m : Machine ctx) (out : Result) :=
  DeclaredBanks.observe (view m)
    (install ⟨m.table,m.balance.work.remaining.toNat⟩ (values m out))

private theorem delivered (r : Register) (cost : Nat → Nat) (m : Machine ctx)
    (out : Result) (ready : Ready m out) :
    (deliver r cost m out ready).map (fun (u,z) => (u,view z)) =
      (do let (v,s) ← project m out
          let (_,s) ← ReleaseMachine.debit (cost v.length) s
          ReleaseMachine.write r.val v s) := by
  cases out with
  | none => rfl
  | some pair =>
    obtain ⟨v,t⟩ := pair
    obtain ⟨valid,fits,short,ok⟩ := ready v t rfl
    let next := {m with table := t,valid,fits}
    let file := m.cells.withBanks ctx.backing ctx.bankBytes t.arena
    have length : (v.bytes file.memory).length = v.len := by
      change v.valid file.memory at ok
      cases ptr : v.data <;> simp [CellWrite.Span.valid,CellWrite.Span.bytes,CellWrite.readBytes,ptr] at ok ⊢
      exact ok.symm
    have charge := (debit (ctx := ctx) (cost v.len)).correct next
    simp only [debit] at charge
    have same : project m (some (v,t)) = some (v.bytes file.memory,view next) := rfl
    rw [same]
    simp only [bind,Option.bind_some,length,deliver]
    rw [← charge]
    cases pay : m.balance.pay (cost v.len) with
    | none => rfl
    | some paid =>
      let s := view {next with balance := paid}
      have regs : s.registers = file.view := (withBanks_view m.cells ctx.backing ctx.bankBytes t.arena).symm
      have write := (file.put_source providers r v ok short s regs).2
      rw [MemoryServices.write_eq] at write
      simp only [Option.bind_some,pure,Option.map_some]
      rw [← file.receive_eq providers r v ok short] at write
      exact write.symm

private def readSpan (m : Machine ctx) (id age : Nat) : Result :=
  (m.cells.peekSpan ctx.backing ctx.bankBytes m.table id age).map (·,m.table)

private theorem read_ready (m : Machine ctx) (id age : Nat) : Ready m (readSpan m id age) := by
  intro v t hit
  obtain ⟨span,found,eq⟩ := Option.map_eq_some_iff.mp hit
  cases eq
  exact ⟨m.valid,m.fits,m.cells.peekSpan_valid ctx.backing m.valid m.fits m.bound found⟩

private theorem read_project (m : Machine ctx) (id age : Nat) :
    project m (readSpan m id age) = ReleaseMachine.peek id age (view m) := by
  let q : Storage := ⟨m.table,m.balance.work.remaining.toNat⟩
  refine Eq.trans ?_ (peek_sim q (view m) id age m.valid)
  unfold Storage.peek
  change _ = DeclaredBanks.observe (view m) ((m.table.peek id age).map (·,q))
  rw [← m.cells.peek_eq ctx.backing m.valid m.fits m.bound]
  unfold File.peek project values readSpan
  cases m.cells.peekSpan ctx.backing ctx.bankBytes m.table id age <;> rfl

def readRegister (r : Register) (id age : Nat) :
    Action ctx (do let v ← ReleaseMachine.readBank id age; ReleaseMachine.write r.val v) where
  run m := deliver r units m (readSpan m id age) (read_ready m id age)
  correct := by
    intro m
    rw [delivered,read_project]
    simp only [ReleaseMachine.readBank,bind_assoc,pure_bind]
    rfl

private def popSpan (m : Machine ctx) (id : Nat) (front : Bool) : Result :=
  m.cells.popSpan ctx.backing ctx.bankBytes m.table id front

private theorem pop_values (m : Machine ctx) (id : Nat) (front : Bool) :
    values m (popSpan m id front) = m.table.pop id front :=
  m.cells.pop_eq ctx.backing m.valid m.fits m.bound id front

private theorem pop_ready (m : Machine ctx) (id : Nat) (front : Bool) : Ready m (popSpan m id front) := by
  intro v t hit
  have result := pop_values m id front
  rw [values,hit,Option.map_some] at result
  exact ⟨table_pop_valid _ _ _ m.valid result.symm,update_fits m.fits result.symm,
    m.cells.popSpan_valid ctx.backing m.valid m.fits m.bound hit⟩

private theorem pop_project (m : Machine ctx) (id : Nat) (front : Bool) :
    project m (popSpan m id front) = ReleaseMachine.pop id front (view m) := by
  rw [project,pop_values]
  exact pop_sim ⟨m.table,m.balance.work.remaining.toNat⟩ (view m) id front m.valid

def popRegister (r : Register) (unit id : Nat) (front : Bool) :
    Action ctx (do
      let v ← ReleaseMachine.pop id front
      ReleaseMachine.debit (RestrictedC.unitsProgram.eval v.length unit)
      ReleaseMachine.write r.val v) where
  run m := deliver r (fun n => RestrictedC.unitsProgram.eval n unit) m (popSpan m id front)
    (pop_ready m id front)
  correct := by
    intro m
    rw [delivered,pop_project]
    rfl

end RegScript.CSource.Physical

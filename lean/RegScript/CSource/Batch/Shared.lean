import RegScript.CSource.Physical.Shared
import RegScript.CSource.Batch.Replay

namespace RegScript.CSource.BatchCursor
open ReleaseBatch Physical
open BankMemmove (Memory)

variable {ctx : Invocation} (s : Machine ctx) (e : Effects (Machine ctx)) (o : Order)

private def overlay (z : Memory × Machine ctx) := ((s.memory z.1).byte,z.2)

private theorem load_overlay (banks : Bytes) (fits : banks.length ≤ ctx.backing.slots)
    (dest : Nat) (m : Memory) (t : Machine ctx) (a : Arg) :
    (load e o ctx.backing.origin banks dest m t a).map (overlay s) =
      load e o ctx.backing.origin banks dest (s.memory m).byte t a := by
  cases a with
  | literal v => simp [load,overlay,pure,Function.comp_def]
  | fromBank slot n =>
    cases sel : banks[slot]? with
    | none => simp [load,sel]
    | some id =>
      have live := Nat.lt_of_lt_of_le (List.getElem_of_getElem? sel).1 fits
      simp [load,sel,s.get o m live,s.put o m live,overlay,pure,Function.comp_def]

private theorem arguments_overlay (banks wire : Bytes) (fits : banks.length ≤ ctx.backing.slots)
    (n dest : Nat) (r : Reader) (m : Memory) (t : Machine ctx) :
    (arguments (load e o ctx.backing.origin banks) banks.length wire n dest r m t).map (Projection.pair (overlay s)) =
      arguments (load e o ctx.backing.origin banks) banks.length wire n dest r (s.memory m).byte t := by
  induction n generalizing dest r m t with
  | zero => rfl
  | succ n ih =>
    rw [arguments,arguments]
    cases BatchRead.argument banks.length wire r with
    | none => rfl
    | some a =>
      simp only [bind,Option.bind_some]
      apply Projection.bindMap _ _ (load_overlay s e o banks fits dest m t a.1)
      intro pair
      exact ih _ _ _ _

private theorem visit_overlay (arities banks wire : Bytes) (fits : banks.length ≤ ctx.backing.slots)
    (ord fuel : Nat) (r : Reader) (m : Memory) (t : Machine ctx) :
    (visit e (load e o ctx.backing.origin banks) arities banks.length wire ord fuel r m t).map (overlay s) =
      visit e (load e o ctx.backing.origin banks) arities banks.length wire ord fuel r (s.memory m).byte t := by
  induction fuel generalizing r m t with
  | zero => rw [visit,visit] <;> first | (split <;> rfl) | simp
  | succ fuel ih =>
    rw [visit,visit]
    split
    · rfl
    cases Reader.word? wire r with
    | none => rfl
    | some pair =>
      obtain ⟨id,next⟩ := pair
      simp only [bind,Option.bind_some]
      cases arities[id]? with
      | none => rfl
      | some arity =>
        cases e.debit 1 t with
        | none => rfl
        | some paid =>
          simp only [Option.bind_some]
          apply Projection.bindMap _ _ (arguments_overlay s e o banks wire fits arity.toNat 0 next m (e.dispatch paid))
          intro args
          obtain ⟨tail,n,u⟩ := args
          simp only [Projection.pair,overlay]
          cases e.call id ord u with
          | none => rfl
          | some v => exact ih _ _ _

/-- The cursor operations commute with supplying the noncursor bytes
from any machine for the same invocation. -/
theorem replay_overlay (arities banks wire : Bytes) (fits : banks.length ≤ ctx.backing.slots)
    (visits : Nat) (m : Memory) (t : Machine ctx) :
    (replay e (load e o ctx.backing.origin banks) ctx.backing.origin arities banks.length wire visits m t).map
        (fun z => ((s.memory z.1).byte,z.2)) =
      replay e (load e o ctx.backing.origin banks) ctx.backing.origin arities banks.length wire visits
        (s.memory m).byte t := by
  unfold replay
  cases e.debit ((arities.length+banks.length+7)/8) t with
  | none => rfl
  | some paid =>
    apply Projection.fold (overlay s)
    intro pair ord
    obtain ⟨n,u⟩ := pair
    simp only [overlay]
    cases e.debit ((4*banks.length+7)/8) u with
    | none => rfl
    | some v =>
      rw [s.reset n fits]
      exact visit_overlay s e o arities banks wire fits ord _ _ _ v

/-- Run with the original combined block or just its cursor image.
Both give exactly the same final machine and combined byte memory,
even when calls have changed registers and banks between visits. -/
theorem replay_shared (arities banks wire : Bytes) (fits : banks.length ≤ ctx.backing.slots)
    (visits : Nat) (m : Memory) :
    let finish := fun z : Memory × Machine ctx => ((z.2.memory z.1).byte,z.2)
    (replay e (load e o ctx.backing.origin banks) ctx.backing.origin arities banks.length wire visits
      (s.memory m).byte s).map finish =
      (replay e (load e o ctx.backing.origin banks) ctx.backing.origin arities banks.length wire visits m s).map finish := by
  rw [← replay_overlay s e o arities banks wire fits]
  cases replay e (load e o ctx.backing.origin banks) ctx.backing.origin arities banks.length wire visits m s with
  | none => rfl
  | some pair =>
    obtain ⟨mem,u⟩ := pair
    simp only [Option.map_some,s.refresh u mem]

end RegScript.CSource.BatchCursor

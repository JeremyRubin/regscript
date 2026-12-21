import RegScript.RV.Emit.Advance
import RegScript.RV.Emit.Host
import RegScript.RV.Emit.Loop
import RegScript.RV.Match.Dispatch

namespace RegScript.RVEmitLiterals
open RV64
open RVCopyLiterals (Host)
open RVPagedMatch (Delivery Visit snapshot)

set_option maxRecDepth 16384

/-- A literal page callback may clobber caller-saved registers. Its
memory argument is the state at the call, including the new position. -/
abbrev Visitor := Registers → RAM → Registers

structure Valid (host : Host) (visit : Visitor) (ret visitor : Nat) : Prop where
  hostOk : host.Valid ret
  distinct : visitor ≠ 0 → visitor ≠ ret ∧ visitor ≠ 0x12000 ∧ visitor ≠ 0x12004
  target : visitor ≠ 0 → ReturnAddress code.length visitor
  safe : ∀ args m, Restores args (visit args m)

def prepend (pages : List Delivery) (result : Registers × RAM × List Delivery) :=
  (result.1, result.2.1, pages ++ result.2.2)

/-- Charge one transfer for every external call and for the final
return. Resume at the actual link register with a fresh instruction
budget. Unknown targets, faults and exhausted budgets fail. -/
def service (host : Host) (visit : Visitor) (ret visitor fuel : Nat) :
    Nat → Trace × RAM → Option (Registers × RAM × List Delivery)
  | calls+1, (.tail target args, m) =>
    if target = ret then some (args, m, [])
    else if target = 0x12000 ∨ target = 0x12004 then
      service host visit ret visitor fuel calls (serve host fuel (.tail target args, m))
    else if target = visitor ∧ visitor ≠ 0 then
      (service host visit ret visitor fuel calls (resume visit fuel args m)).map
        (prepend [snapshot args m])
    else none
  | _, _ => none

/-- The delivered span starts at the page containing the old cursor,
including any bytes emitted by earlier pieces. -/
def deliveries (visitor size ctx pos n current : Nat) (m : RAM) : List Delivery :=
  if Visit visitor (pos+n) size then
    let first := pos/2048*2048
    [⟨ctx, first, (List.range (pos+n-first)).map (fun i => m (current+i))⟩]
  else []

variable {host : Host} {visit : Visitor} {ret visitor : Nat}

/-- A block operation consumes one transfer. The existing host model
checks the actual addresses and lengths before resuming. -/
theorem service_memory {a : Registers} {m : RAM} {target : Nat}
    (fuel calls : Nat) (valid : Valid host visit ret visitor)
    (memory : target = 0x12000 ∨ target = 0x12004) :
    service host visit ret visitor fuel (calls+1) (.tail target a, m) =
      service host visit ret visitor fuel calls (serve host fuel (.tail target a, m)) := by
  have external : target ≠ ret := by
    rcases memory with rfl | rfl
    · exact Ne.symm valid.hostOk.copy
    · exact Ne.symm valid.hostOk.set
  rw [service, if_neg external, if_pos memory]

private theorem service_visit {a : Registers} {m : RAM}
    (fuel calls : Nat) (valid : Valid host visit ret visitor)
    (enabled : visitor ≠ 0) (link : a 1 = address 39) :
    service host visit ret visitor fuel (calls+1) (.tail visitor a, m) =
      (service host visit ret visitor fuel calls
        ((execute rv code fuel 39 (visit a m)).drive m)).map (prepend [snapshot a m]) := by
  obtain ⟨caller, copy, fill⟩ := valid.distinct enabled
  rw [service, if_neg caller, if_neg (fun h => h.elim copy fill), if_pos ⟨rfl, enabled⟩,
    resume_at fuel _ link (by decide)]

/-- A piece always advances the output position. If the page is due,
record its bytes before resuming execution and overwriting the slot. -/
theorem drive_advance {r s : Registers} {m : RAM}
    {sp out lit remaining pos n size current ctx runFuel calls : Nat}
    (resumeFuel : Nat) (loop : Loop r sp out lit remaining s) (piece : s 20 = n)
    (valid : Valid host visit ret visitor)
    (record : out+176 ≤ 2^64) (within : pos+n ≤ size) (cap : size ≤ 4000000)
    (cursor : readLE m 4 (out+8) = pos) (ptr : readLE m 8 (out+160) = visitor)
    (stored : visitor ≠ 0 → readLE m 4 (out+12) = size)
    (buffer : readLE m 8 (out+152) = current) (context : readLE m 8 (out+168) = ctx)
    (enough : 18 ≤ runFuel) (positive : 1 ≤ calls) :
    let next := storeLE m 4 (out+8) (pos+n)
    ∃ t k j, min resumeFuel (runFuel-18) ≤ k ∧ calls-1 ≤ j ∧
      Loop r sp out lit remaining t ∧ t 20 = n ∧
      service host visit ret visitor resumeFuel calls ((execute rv code runFuel 206 s).drive m) =
        (service host visit ret visitor resumeFuel j ((execute rv code k 39 t).drive next)).map
          (prepend (deliveries visitor size ctx pos n current next)) := by
  intro next
  by_cases due : Visit visitor (pos+n) size
  · obtain ⟨a, run, link, arg, first, page, span, keep⟩ :=
      drive_visit (runFuel-18) record within cap loop.output piece cursor ptr stored due
        (valid.target due.1) buffer context
    rw [show runFuel-18+18 = runFuel by omega] at run
    have saved : Loop r sp out lit remaining a := by
      apply loop.host
      intro i other stable
      exact keep i (by simp [volatile] at stable; omega) other
    have restored := valid.safe a next
    refine ⟨visit a next, resumeFuel, calls-1, by omega, Nat.le_refl _, saved.host restored,
      (restored 20 (by decide) rfl).trans ((keep 20 (by decide) (by decide)).trans piece), ?_⟩
    have bytes : deliveries visitor size ctx pos n current next = [snapshot a next] := by
      rw [deliveries, if_pos due, snapshot, arg, first, page, span]
    rw [run, bytes]
    have step := service_visit (a := a) (m := next) resumeFuel (calls-1) valid due.1 link
    rw [show calls-1+1 = calls by omega] at step
    exact step
  · obtain ⟨k, t, ge, keep, run⟩ :=
      drive_skip (runFuel-10) record within cap loop.output piece cursor ptr stored due
    rw [show runFuel-10+10 = runFuel by omega] at run
    have saved : Loop r sp out lit remaining t := by
      apply loop.host
      intro i _ stable
      exact keep i (by simp [volatile] at stable; omega)
    refine ⟨t, k, calls, by omega, by omega, saved, (keep 20 (by decide)).trans piece, ?_⟩
    rw [run, deliveries, if_neg due, show prepend [] = id by rfl, Option.map_id]
    rfl

end RegScript.RVEmitLiterals

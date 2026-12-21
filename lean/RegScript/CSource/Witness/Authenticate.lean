import RegScript.CSource.Witness.Tests
import RegScript.PooledEntry

namespace RegScript.CSource.Witness

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

namespace Check

open PooledEntry

def isDeclared (c : Buffer) : Bool := c.head? == some 0xdb

private theorem combine (x y z : Bool) (r : Result) :
    (if !x then some Result.rejected else if !y then some .rejected
      else if !z then some .rejected else some r) =
      some (if x && y && z then r else .rejected) := by
  cases x <;> cases y <;> cases z <;> rfl

private theorem control_eq (s : Locals) (auth : Authenticate) (bound : s.physical ≤ maxWitness) :
    checkControl plan auth s =
      some (if validControl s.control &&
        withinBudget s.code.length s.physical (isDeclared s.control) s.ticks &&
        auth s.code s.control s.annex
        then .accepted (isDeclared s.control) s.code s.control s.annex plan.rest
        else .rejected) := by
  rw [checkControl, control]
  obtain ⟨count,p,c,a,n,t,d⟩ := s
  cases c with
  | nil => rfl
  | cons b tail =>
    have flag := declared ⟨count,p,[],a,n,t,d⟩ auth b tail
    dsimp only at flag
    have funds := balance ⟨count,p,b::tail,a,n,t,d⟩ auth (b == 0xdb) bound
    dsimp only at funds
    simp only [flag, funds, callback, bind, Option.bind_some, pure, isDeclared, List.head?_cons,
      Option.some_beq_some]
    exact combine _ _ _ _

def arrange (e : Input) : List Buffer :=
  [e.stream,e.decoded,e.control] ++ e.annex.toList

private theorem code (e : Input) : item (arrange e) plan.code = some e.decoded := by rfl
private theorem control_item (e : Input) : item (arrange e) plan.control = some e.control := by rfl

def allowed (auth : Authenticate) (e : Input) (physical : Nat) (ticks : Option UInt32) :=
  e.annex.all validAnnex && validControl e.control &&
    withinBudget e.decoded.length physical (isDeclared e.control) ticks &&
    auth e.decoded e.control e.annex

/-- Cover both the declared and legacy selections and preserve the
remaining C statements. The size bound comes from the preceding loop. -/
theorem run_eq (auth : Authenticate) (e : Input) (physical : Nat) (ticks : Option UInt32)
    (bound : physical ≤ maxWitness) :
    run program.rest auth (arrange e) physical ticks =
      some (if allowed auth e physical ticks then
        .accepted (isDeclared e.control) e.decoded e.control e.annex plan.rest
        else .rejected) := by
  rw [run, show read program.rest = some plan from (Option.some_get decoded).symm]
  dsimp only [bind, Option.bind_some]
  rw [check, code, control_item]
  simp only [bind, Option.bind_some, has_annex]
  obtain ⟨stream,p,k,c,a⟩ := e
  cases a with
  | none =>
    change checkControl plan auth ⟨3,p,c,none,physical,ticks,none⟩ = _
    rw [control_eq _ _ bound]
    rfl
  | some a =>
    have arg : item (arrange ⟨stream,p,k,c,some a⟩) plan.annex = some a := by rfl
    have count : (arrange ⟨stream,p,k,c,some a⟩).length = 4 := by rfl
    have checked := annex ⟨4,p,c,none,physical,ticks,none⟩ auth a
    dsimp only at checked
    simp only [count, beq_self_eq_true, if_true, arg, Option.bind_some, checked]
    cases tag : validAnnex a
    · simp [allowed, tag]
    simp only [Bool.not_true, Bool.false_eq_true, if_false]
    rw [control_eq _ _ bound]
    simp [allowed, tag]

end Check

end RegScript.CSource.Witness

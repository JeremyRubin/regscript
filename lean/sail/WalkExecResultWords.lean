import Link.Calls
import WalkExecCallerBytes

/-! Relate the five RsResult words to a release run from deque entry.
  The caller may already have spent some work. Its three activity
  counters accumulate the increments of a fresh release run. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Preflight

open CSource.Charge

variable {domain : Nat → Prop} {v caller : Registers} {s : Cpu} {m a z : RAM}
  {text : List Nat} {site pc owner workspace width size : Nat} {work : Work}
  {st : ReleaseMachine.State} {answer : Option ReleaseMachine.State}

def addCounter (m : RAM) (ptr n : Nat) :=
  ((readLE m 4 ptr).toUInt32+n.toUInt32).toNat

structure ResultWords (v : Registers) (m : RAM) (work : Work)
    (st : ReleaseMachine.State) (a : RAM) : Prop where
  spent : readLE a 4 (v 10+16) =
    (work.spent+(work.remaining.toNat-st.remaining).toUInt32).toNat
  remaining : readLE a 4 (v 10+20) = st.remaining
  dispatched : readLE a 4 (v 10+24) = addCounter m (v 10+24) st.dispatched
  hashCalls : readLE a 4 (v 10+28) = addCounter m (v 10+28) st.hashCalls
  hashBlocks : readLE a 4 (v 10+32) = addCounter m (v 10+32) st.hashBlocks

theorem ResultWords.keep (words : ResultWords v m work st a)
    (same : ∀ k, v 10+16 ≤ k → k < v 10+36 → z k = a k) : ResultWords v m work st z := by
  have read (n : Nat) (lo : 16 ≤ n) (hi : n ≤ 32) :
      readLE z 4 (v 10+n) = readLE a 4 (v 10+n) :=
    read_same _ _ (fun k x y => same k (by omega) (by omega))
  exact ⟨(read 16 (by decide) (by decide)).trans words.spent,
    (read 20 (by decide) (by decide)).trans words.remaining,
    (read 24 (by decide) (by decide)).trans words.dispatched,
    (read 28 (by decide) (by decide)).trans words.hashCalls,
    (read 32 (by decide) (by decide)).trans words.hashBlocks⟩

/-- No receipt is promised on failure. Both outcomes use the same free call. -/
def ResultAtFree (text : List Nat) (domain : Nat → Prop) (s : Cpu) (v caller : Registers)
    (pc site owner workspace width size : Nat) (m : RAM) (work : Work) (answer : Option ReleaseMachine.State) :=
  ∃ a, ThroughFree text domain s v caller pc a site owner answer.isSome ∧
    CallerBytes v workspace width owner size m a ∧
    ∀ st, answer = some st → ResultWords v m work st a

/-- Every return from free preserving the spills and RsResult yields both
    the Boolean return value and the successful result in caller memory. -/
theorem ResultAtFree.resume
    (done : ResultAtFree text domain s v caller pc site owner workspace width size m work answer) :
    ∃ fuel w a, Link.AtPC text domain s fuel 49159 w a ∧ w 10 = owner ∧ w 1 = address (site+266) ∧
      CallerBytes v workspace width owner size m a ∧
      ∀ back t z, Ready back t (ptr (site+266)) → Covers back z domain → Restores w t →
        (∀ k, v 2+20544 ≤ k → k < v 2+22576 → z k = a k) →
        (∀ k, v 10+16 ≤ k → k < v 10+36 → z k = a k) →
        CallerResult text domain back caller pc z answer.isSome ∧
          ∀ st, answer = some st → ResultWords v m work st z := by
  obtain ⟨a, ⟨fuel, w, hit, arg, link, resume⟩, kept, words⟩ := done
  exact ⟨fuel, w, a, hit, arg, link, kept, fun back t z ready ram abi spills same =>
    ⟨resume back t z ready ram abi spills, fun st eq => (words st eq).keep same⟩⟩

def ResultPaths (svc : Option Link.Services) (text : List Nat) (domain : Nat → Prop)
    (s : Cpu) (v caller : Registers)
    (pc : Nat) (a : RAM) (site workspace slots width : Nat)
    (dir : ReleaseControl.Directory) (safe : Nat → Prop)
    (m : RAM) (work : Work) (answer : Option ReleaseMachine.State) :=
  AfterStorage text domain s caller pc a site workspace slots width dir safe
    (fun back _ owner _ => Link.ThroughFills text domain (Link.ThroughCalls text domain svc
      (fun state => ResultAtFree text domain state v caller pc site owner workspace width
        (storageBytes dir) m work answer)) back)

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch

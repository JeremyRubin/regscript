import RegScript.CSource.Physical.Lowering
import RegScript.CSource.Physical.Result

namespace RegScript.CSource.Physical
open VM
open ReleaseMachine (Host)

variable {ctx : Invocation}

private theorem stream_preserves (n : Nat) : Preserves (takeStream (ctx := ctx) n).run := by
  intro m x t hit
  obtain ⟨_,_,eq⟩ := Option.map_eq_some_iff.mp hit
  cases eq
  exact ⟨rfl,rfl⟩

/-- A stream node is immutable. Any other selector supplies the
original register or bank span, exactly as in rs_source. -/
private def pathNode (ord : Option Nat) (sel : UInt8) (size : Nat) :
    Source ctx (if sel = HashPath.rules.input.marker then ReleaseMachine.takeStream size
                else ReleaseMachine.source ord sel) := by
  split
  · refine ⟨fun m => ((takeStream size).run m).map (fun (v,t) => (.buffer v,t)),?_,?_,?_⟩
    · intro m x t hit
      obtain ⟨⟨v,u⟩,read,eq⟩ := Option.map_eq_some_iff.mp hit
      cases eq
      exact stream_preserves _ m v _ read
    · intro m x t hit
      obtain ⟨⟨v,u⟩,_,eq⟩ := Option.map_eq_some_iff.mp hit
      cases eq
      rfl
    · intro m
      rw [←(takeStream (ctx := ctx) size).correct m]
      cases (takeStream size).run m <;> rfl
  · exact select ord sel

private def pathResult (host : Host) (pre : Bytes) (index width size depth leaf : Nat) (node : Bytes) :
    ReleaseMachine.Op (Option Bytes) := do
  guard (node.length = size)
  let siblings ← ReleaseMachine.takeStream (depth*size)
  let parent := HashPath.parentBytes pre.length width size
  guard (parent ≤ HashPath.rules.input.capacity)
  ReleaseMachine.debit (Price.path .word64 parent depth leaf)
  let start ← if leaf = 0 then pure node else do
    let parts := [pre,bigEndian 0 width,bigEndian index width,node]
    liftM (HashExec.digestN host.context (parts.take HashPath.rules.leafCount) size)
  let root ← liftM (ReleaseHashRounds.path true host.context pre width size index depth start siblings)
  ReleaseMachine.hashCount (Price.pathCalls depth leaf) (Price.logical .word64 parent size depth leaf)
  return if depth = 0 ∧ leaf = 0 then none else some root

attribute [local irreducible] Price.path Price.logical

private def runPath (host : Host) (pre : Bytes) (index width size depth leaf : Nat) (node : Bytes) :
    {k : Action ctx (pathResult host pre index width size depth leaf node) // Preserves k.run} := by
  unfold pathResult
  apply readBind (guardAction _) (preserves_guard _); intro _
  apply readBind (takeStream _) (stream_preserves _); intro siblings
  apply readBind (guardAction _) (preserves_guard _); intro _
  apply readBind (debit _) (preserves_debit _); intro _
  by_cases flag : leaf = 0
  case' pos => rw [if_pos flag,pure_bind]
  case' neg =>
    rw [if_neg flag]
    apply readBind (liftAction _) (preserves_lift _); intro result
  all_goals
    apply readBind (liftAction _) (preserves_lift _); intro root
    apply readBind (hashCount _ _)
    · intro m a t hit
      cases hit
      exact ⟨rfl,rfl⟩
    · intro _
      exact ⟨pureAction _,preserves_pure _⟩

/-- The digest loop returns its input unchanged for a bare node.
Preserve the original span on that branch, including when its
payload aliases the destination register. -/
theorem path_result (host : Host) (pre : Bytes) (index width size depth leaf dst : Nat)
    (node : Bytes) :
    (do
      guard (node.length = size)
      let siblings ← ReleaseMachine.takeStream (depth*size)
      let parent := HashPath.parentBytes pre.length width size
      guard (parent ≤ HashPath.rules.input.capacity)
      ReleaseMachine.debit (Price.path .word64 parent depth leaf)
      let start ← if leaf = 0 then pure node else do
        let parts := [pre,bigEndian 0 width,bigEndian index width,node]
        liftM (HashExec.digestN host.context (parts.take HashPath.rules.leafCount) size)
      let root ← liftM (ReleaseHashRounds.path true host.context pre width size index depth start siblings)
      ReleaseMachine.hashCount (Price.pathCalls depth leaf) (Price.logical .word64 parent size depth leaf)
      ReleaseMachine.write dst root) = (do
      let result ← pathResult host pre index width size depth leaf node
      ReleaseMachine.write dst (result.getD node)) := by
  simp only [pathResult,bind_assoc,pure_bind]
  by_cases raw : depth = 0 ∧ leaf = 0
  · obtain ⟨rfl,rfl⟩ := raw
    simp only [↓reduceIte,and_self]
    apply bind_same; intro _
    apply bind_same; intro siblings
    apply bind_same; intro _
    apply bind_same; intro _
    unfold ReleaseHashRounds.path guard
    split <;> rfl
  · simp only [raw,↓reduceIte]
    by_cases flag : leaf = 0 <;> simp only [flag,↓reduceIte,bind_assoc,pure_bind] <;> rfl

def path (host : Host) (ord : Option Nat) (dst : Nat) :
    Action ctx (ReleaseMachine.path true (Price.path .word64) host ord dst) := by
  unfold ReleaseMachine.path ReleaseMachine.withIndex
  normalizeOpcode
  apply bindAction (operand ord); intro pre
  apply bindAction (operand ord); intro start
  apply bindAction (liftAction _); intro index
  apply bindAction codeByte; intro mode
  apply bindAction codeByte; intro packed
  apply bindAction codeByte; intro sel
  apply bindAction (guardAction _); intro _
  let width := HashPath.width packed
  let size := HashPath.nodeBytes packed
  let depth := HashPath.depth mode
  let leaf := HashPath.hasLeaf mode
  let run := runPath (ctx := ctx) host pre index width size depth leaf
  simp only [path_result]
  have step := (pathNode ord sel size).writeResult (fun v => (run v).val) (fun v => (run v).property) dst
  split <;> rename_i h <;> simp only [h,↓reduceIte] at step <;> exact step

end RegScript.CSource.Physical

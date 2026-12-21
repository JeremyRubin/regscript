import RegScript.CSource.Hash.PathLoop
import RegScript.CSource.Charge.Path
import RegScript.CSource.Memory.OperandSize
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
  let siblings ← ReleaseMachine.takeStream (PathPrice.siblingBytes depth size)
  let price := PathPrice.meter pre.length width size depth leaf
  guard (price.bytes ≤ HashPath.rules.input.capacity)
  ReleaseMachine.debit price.work
  let result ← liftM (PathLoop.execute host.context pre siblings node width size index depth leaf)
  ReleaseMachine.hashCount (Price.pathCalls depth leaf) 0
  ReleaseMachine.hashCount 0 price.blocks
  return result

attribute [local irreducible] Price.path Price.logical

private def runPath (host : Host) (pre : Bytes) (index width size depth leaf : Nat) (node : Bytes) :
    {k : Action ctx (pathResult host pre index width size depth leaf node) // Preserves k.run} := by
  unfold pathResult
  apply readBind (guardAction _) (preserves_guard _); intro _
  apply readBind (takeStream _) (stream_preserves _); intro siblings
  apply readBind (guardAction _) (preserves_guard _); intro _
  apply readBind (debit _) (preserves_debit _); intro _
  apply readBind (liftAction _) (preserves_lift _); intro result
  apply readBind (hashCount _ _) (hash_preserves _ _); intro _
  apply readBind (hashCount _ _) (hash_preserves _ _); intro _
  exact ⟨pureAction result,preserves_pure _⟩

private theorem bind_siblings {n : Nat} {a b : Bytes → ReleaseMachine.Op Unit}
    (same : ∀ bs, bs.length = n → a bs = b bs) :
    (ReleaseMachine.takeStream n >>= a) = (ReleaseMachine.takeStream n >>= b) := by
  funext m
  simp only [ReleaseMachine.takeStream,Wire.span,bind,StateT.bind]
  split
  · rename_i fit
    simp only [Option.bind_some,pure,same _ fit]
  · rfl

/-- The digest loop returns its input unchanged for a bare node.
Preserve the original span on that branch, including when its
payload aliases the destination register. -/
theorem path_result (host : Host) (pre : Bytes) (index : Nat) (packed mode : UInt8) (dst : Nat)
    (room : pre.length ≤ 520) (valid : HashPath.fits packed index) (node : Bytes) :
    let width := HashPath.width packed
    let size := HashPath.nodeBytes packed
    let depth := HashPath.depth mode
    let leaf := HashPath.hasLeaf mode
    (do
      guard (node.length = size)
      let siblings ← ReleaseMachine.takeStream (depth*size)
      let parent := HashPath.parentBytes pre.length width size
      guard (parent ≤ HashPath.rules.input.capacity)
      ReleaseMachine.debit (Price.path .word64 parent depth leaf)
      let start ← if leaf = 0 then pure node else do
        liftM (ReleaseHashRounds.leaf host.context pre width size index node)
      let root ← liftM (ReleaseHashRounds.path true host.context pre width size index depth start siblings)
      ReleaseMachine.hashCount (Price.pathCalls depth leaf) (Price.logical .word64 parent size depth leaf)
      ReleaseMachine.write dst root) = (do
      let result ← pathResult host pre index width size depth leaf node
      ReleaseMachine.write dst (result.getD node)) := by
  simp only [pathResult,PathPrice.siblingBytes_eq,PathPrice.meter_eq _ _ _ room,bind_assoc,pure_bind]
  apply bind_same; intro _
  apply bind_siblings; intro siblings bulk
  apply bind_same; intro _
  apply bind_same; intro _
  have w := HashPath.width_bounds packed
  have small : HashPath.nodeBytes packed ≤ 32 := by rw [HashPath.size_eq]; omega
  have limit : HashPath.depth mode ≤ 127 := by rw [HashPath.depth_eq]; omega
  have fits : index < 256^HashPath.width packed := by
    rw [HashPath.width_eq]
    exact (HashPath.fits_iff _ _).mp valid
  rw [PathLoop.execute_eq _ _ _ _ _ _ _ _ _ w.1 w.2.1 small fits limit bulk]
  unfold PathLoop.reference
  generalize HashPath.depth mode = depth
  generalize HashPath.hasLeaf mode = leaf
  generalize HashPath.width packed = width
  generalize HashPath.nodeBytes packed = size
  by_cases raw : depth = 0 ∧ leaf = 0
  · obtain ⟨rfl,rfl⟩ := raw
    simp only [↓reduceIte,and_self]
    unfold ReleaseHashRounds.path guard
    split <;> rfl
  · simp only [raw,↓reduceIte]
    by_cases flag : leaf = 0
    · simp only [flag,↓reduceIte,Option.bind_eq_bind,Option.bind_some]
      cases ReleaseHashRounds.path true host.context pre width size index depth node siblings <;> rfl
    · simp only [flag,↓reduceIte]
      cases ReleaseHashRounds.leaf host.context pre width size index node with
      | none => rfl
      | some start =>
        rw [show (liftM (some start) : ReleaseMachine.Op Bytes) = pure start from rfl,pure_bind]
        simp only [Option.bind_eq_bind,Option.bind_some]
        cases ReleaseHashRounds.path true host.context pre width size index depth start siblings <;> rfl

/-- Carry the size bound from this operand read to the price
calculation, before any subsequent guard can fail. -/
private def withPrefix (ord : Option Nat) {k : Bytes → ReleaseMachine.Op Unit}
    (next : ∀ pre, pre.length ≤ 520 → Action ctx (k pre)) :
    Action ctx (ReleaseWords.operand (ReleaseMachine.effects ord) >>= k) where
  run m := match hit : (operand ord).run m with
    | none => none
    | some (pre,t) => (next pre (operand_size hit)).run t
  correct := by
    intro m
    change _ = (ReleaseWords.operand (ReleaseMachine.effects ord) (view m)).bind _
    rw [← (operand (ctx := ctx) ord).correct m]
    dsimp only
    split
    · rename_i miss
      rw [miss]; rfl
    · rename_i pre t hit
      conv => rhs; rw [hit]
      exact (next pre (operand_size hit)).correct t

def path (host : Host) (ord : Option Nat) (dst : Nat) :
    Action ctx (ReleaseMachine.path true (Price.path .word64) host ord dst) := by
  unfold ReleaseMachine.path ReleaseMachine.withIndex
  normalizeOpcode
  apply withPrefix ord; intro pre room
  apply bindAction (operand ord); intro start
  apply bindAction (liftAction _); intro index
  apply bindAction codeByte; intro mode
  apply bindAction codeByte; intro packed
  apply bindAction codeByte; intro sel
  by_cases valid : HashPath.fits packed index
  case neg =>
    rw [show (guard (HashPath.fits packed index) : ReleaseMachine.Op Unit) = failure from if_neg valid]
    exact failAction
  rw [show (guard (HashPath.fits packed index) : ReleaseMachine.Op Unit) = pure () from if_pos valid,pure_bind]
  let width := HashPath.width packed
  let size := HashPath.nodeBytes packed
  let depth := HashPath.depth mode
  let leaf := HashPath.hasLeaf mode
  let run := runPath (ctx := ctx) host pre index width size depth leaf
  simp only [path_result host pre index packed mode dst room valid]
  have step := (pathNode ord sel size).writeResult (fun v => (run v).val) (fun v => (run v).property) dst
  split <;> rename_i h <;> simp only [h,↓reduceIte] at step <;> exact step

end RegScript.CSource.Physical

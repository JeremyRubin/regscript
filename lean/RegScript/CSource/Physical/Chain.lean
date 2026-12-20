import RegScript.CSource.Physical.Lowering
import RegScript.CSource.Physical.Result

namespace RegScript.CSource.Physical
open VM
open ReleaseMachine (Host)

/-- The zero-round branch in chain returns the state span immediately
after debit. Only a successful digest replaces it and updates counters. -/
private def chainResult (host : Host) (ord : Option Nat) (state : Bytes) :
    ReleaseMachine.Op (Option Bytes) := do
  let start ← ReleaseWords.operand (ReleaseMachine.effects ord)
  let stop := (← ReleaseMachine.codeByte).toNat
  let packed := (← ReleaseMachine.codeByte).toNat
  let first ← liftM ((HashExec.readInteger start).map UInt64.toNat)
  let parts ← ReleaseMachine.segments ord
  let pre := HashVector.totalLength parts
  let width := HashChain.counterWidth packed
  let size := HashChain.nodeSize packed
  guard (parts.length ≤ HashChain.rules.parts ∧ pre + width + size ≤ HashChain.rules.capacity ∧
         state.length = size ∧ first ≤ stop)
  let rounds := stop - first
  ReleaseMachine.debit (Price.chain .word64 pre parts.length width size rounds)
  if rounds = 0 then return none
  let result ← liftM (ReleaseHashRounds.chain true host.context parts width size first stop state)
  ReleaseMachine.hashCount rounds (Price.chainBlocks .word64 rounds (pre + width + size))
  return some result

attribute [local irreducible] Price.chain Price.chainBlocks

private def readBind {f : ReleaseMachine.Op α} {g : α → ReleaseMachine.Op β}
    (a : Action ctx f) (preserves : Preserves a.run)
    (next : ∀ x, {k : Action ctx (g x) // Preserves k.run}) :
    {k : Action ctx (f >>= g) // Preserves k.run} :=
  ⟨bindAction a (fun x => (next x).val),preserves_bind preserves fun x => (next x).property⟩

private def runChain (host : Host) (ord : Option Nat) (state : Bytes) :
    {k : Action ctx (chainResult host ord state) // Preserves k.run} := by
  unfold chainResult
  apply readBind (operand ord) (operandInput ord).preserves_load; intro start
  apply readBind codeByte preserves_byte; intro stop
  apply readBind codeByte preserves_byte; intro packed
  apply readBind (liftAction _) (preserves_lift _); intro first
  apply readBind (segments ord) (preserves_segments ord); intro parts
  apply readBind (guardAction _) (preserves_guard _); intro _
  apply readBind (debit _) (preserves_debit _); intro _
  by_cases zero : stop.toNat - first = 0
  · rw [if_pos zero]
    exact ⟨pureAction none,preserves_pure _⟩
  · rw [if_neg zero]
    apply readBind (liftAction _) (preserves_lift _); intro result
    apply readBind (hashCount _ _)
    · intro m a t hit
      cases hit
      exact ⟨rfl,rfl⟩
    · intro _
      exact ⟨pureAction (some result),preserves_pure _⟩

private theorem bind_same {f : ReleaseMachine.Op α} {a b : α → ReleaseMachine.Op β}
    (h : ∀ x, a x = b x) : (f >>= a) = (f >>= b) := by rw [funext h]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem chain_result (host : Host) (ord : Option Nat) (dst : Nat) :
    ReleaseMachine.chain true (Price.chain .word64) host ord dst = (do
      let state ← ReleaseWords.operand (ReleaseMachine.effects ord)
      let result ← chainResult host ord state
      ReleaseMachine.write dst (result.getD state)) := by
  simp only [ReleaseMachine.chain,ReleaseMachine.readValue,ReleaseMachine.withIndex,
    ReleaseEffects.operand_eq,ReleaseEffects.choose_eq,ReleaseEffects.segments_eq,
    ReleaseMachine.effects,chainResult,↓reduceIte,bind_assoc]
  apply bind_same; intro state
  apply bind_same; intro start
  apply bind_same; intro stop
  apply bind_same; intro packed
  apply bind_same; intro first
  apply bind_same; intro parts
  unfold guard
  split
  · rename_i ok
    apply bind_same; intro _
    apply bind_same; intro _
    split
    · rename_i zero
      have room := ok.2.1
      rw [HashChain.layout] at room
      have unchanged : ReleaseHashRounds.chain true host.context parts
          (HashChain.counterWidth packed.toNat) (HashChain.nodeSize packed.toNat)
          first stop.toNat state = some state := by
        have w := packed.toNat_lt
        have endBound := stop.toNat_lt
        have beginBound := ok.2.2.2
        unfold ReleaseHashRounds.chain
        rw [zero]
        simp only [HashChain.counter_eq,guard,↓reduceIte]
        split
        · rfl
        · omega
      rw [unchanged, zero,Price.chainBlocks_eq _ _ _ (by decide) room,Nat.zero_mul]
      rfl
    · simp only [bind_assoc,pure_bind]
      rfl
  · rfl

def chain (host : Host) (ord : Option Nat) (dst : Nat) :
    Action ctx (ReleaseMachine.chain true (Price.chain .word64) host ord dst) := by
  rw [chain_result]
  exact (operandInput ord).writeResult (fun v => (runChain host ord v).val)
    (fun v => (runChain host ord v).property) dst

end RegScript.CSource.Physical

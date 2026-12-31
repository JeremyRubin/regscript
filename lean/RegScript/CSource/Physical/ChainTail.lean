import RegScript.CSource.Hash.ChainCall
import RegScript.CSource.Physical.Lowering
import RegScript.CSource.Physical.Measured
import RegScript.CSource.Physical.Result

namespace RegScript.CSource.Physical.ChainTail
open VM
open ReleaseMachine (Host)

/-- The zero-round branch in chain returns the state span immediately
after debit. Only a successful digest replaces it and updates counters. -/
def result (host : Host) (callback : Option ChainCall.Provider) (ord : Option Nat)
    (state : Bytes) (first : Nat) (stop packed : UInt8) :
    ReleaseMachine.Op (Option Bytes) := do
  let (parts,pre) ← measuredSegments ord
  let width := HashChain.counterWidth packed.toNat
  let size := HashChain.nodeSize packed.toNat
  guard (parts.length ≤ HashChain.rules.parts ∧ pre + width + size ≤ HashChain.rules.capacity ∧
         state.length = size ∧ first ≤ stop.toNat)
  let rounds := ChainCall.rounds first stop width
  ReleaseMachine.debit (Price.chain .word64 pre parts.length width size rounds)
  if rounds = 0 then return none
  let result ← liftM (ChainCall.invoke host.context callback parts state first stop width)
  ReleaseMachine.hashCount rounds 0
  ReleaseMachine.hashCount 0 (Price.chainBlocks .word64 rounds (pre + width + size))
  return some result

attribute [local irreducible] Price.chain Price.chainBlocks

def run (host : Host) (callback : Option ChainCall.Provider) (ord : Option Nat)
    (state : Bytes) (first : Nat) (stop packed : UInt8) :
    {k : Action ctx (result host callback ord state first stop packed) // Preserves k.run} := by
  unfold result
  apply readBind (measured ord) (preserves_measured ord); rintro ⟨parts,pre⟩
  apply readBind (guardAction _) (preserves_guard _); intro _
  apply readBind (debit _) (preserves_debit _); intro _
  by_cases zero : ChainCall.rounds first stop (HashChain.counterWidth packed.toNat) = 0
  · rw [if_pos zero]
    exact ⟨pureAction none,preserves_pure _⟩
  · rw [if_neg zero]
    apply readBind (liftAction _) (preserves_lift _); intro result
    apply readBind (hashCount _ _) (hash_preserves _ _); intro _
    apply readBind (hashCount _ _) (hash_preserves _ _); intro _
    exact ⟨pureAction (some result),preserves_pure _⟩

private theorem call_eq (ctx : Context) (callback : Option ChainCall.Provider)
    (agrees : ChainCall.Agrees ctx callback) (parts : List Bytes) (packed stop : UInt8)
    (first : Nat) (state : Bytes) (room : parts.length ≤ HashChain.rules.parts)
    (capacity : HashVector.totalLength parts + HashChain.counterWidth packed.toNat +
      HashChain.nodeSize packed.toNat ≤ HashChain.rules.capacity)
    (size : state.length = HashChain.nodeSize packed.toNat) (positive : first < stop.toNat) :
    ChainCall.invoke ctx callback parts state first stop (HashChain.counterWidth packed.toNat) =
      ReleaseHashRounds.chain true ctx parts (HashChain.counterWidth packed.toNat)
        (HashChain.nodeSize packed.toNat) first stop.toNat state := by
  have fits := (HashChain.scratch packed room).2.2
  have w := packed.toNat_lt
  have lo : 1 ≤ HashChain.counterWidth packed.toNat := by rw [HashChain.counter_eq]; omega
  have hi : HashChain.counterWidth packed.toNat ≤ 8 := by rw [HashChain.counter_eq]; omega
  rw [HashChain.layout] at room
  rw [HashChain.layout,HashVector.total_eq] at capacity
  rw [ChainCall.invoke_eq _ _ agrees _ _ _ _ _ room (by rw [size]; exact capacity)
    (by rw [size]; exact fits.1) (by rw [size]; exact fits.2) lo hi positive,size]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem result_eq (host : Host) (callback : Option ChainCall.Provider)
    (agrees : ChainCall.Agrees host.context callback) (ord : Option Nat) (dst : Nat)
    (state : Bytes) (first : Nat) (stop packed : UInt8) :
    (do
      let parts ← ReleaseMachine.segments ord
      let pre := HashVector.totalLength parts
      let width := HashChain.counterWidth packed.toNat
      let size := HashChain.nodeSize packed.toNat
      guard (parts.length ≤ HashChain.rules.parts ∧ pre + width + size ≤ HashChain.rules.capacity ∧
        state.length = size ∧ first ≤ stop.toNat)
      let rounds := stop.toNat - first
      ReleaseMachine.debit (Price.chain .word64 pre parts.length width size rounds)
      let digest ← liftM (ReleaseHashRounds.chain true host.context parts width size first stop.toNat state)
      ReleaseMachine.hashCount rounds (Price.chainBlocks .word64 rounds (pre + width + size))
      ReleaseMachine.write dst digest) = (do
      let out ← result host callback ord state first stop packed
      ReleaseMachine.write dst (out.getD state)) := by
  simp only [result,measuredSegments,measureParts,bind_assoc,pure_bind]
  apply bind_same; intro parts
  unfold guard
  split
  · rename_i ok
    rw [ChainCall.rounds_eq _ _ _ ok.2.2.2]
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
    · rename_i nonzero
      rw [call_eq _ _ agrees _ _ _ _ _ ok.1 ok.2.1 ok.2.2.1 (by omega)]
      simp only [bind_assoc,pure_bind]
      rfl
  · rfl

end RegScript.CSource.Physical.ChainTail

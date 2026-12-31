import RegScript.CSource.Physical.ChainTail

namespace RegScript.CSource.Physical
open VM
open ReleaseMachine (Host)

private def chainResult (host : Host) (callback : Option ChainCall.Provider) (ord : Option Nat)
    (state : Bytes) : ReleaseMachine.Op (Option Bytes) := do
  let start ← ReleaseWords.operand (ReleaseMachine.effects ord)
  let stop ← ReleaseMachine.codeByte
  let packed ← ReleaseMachine.codeByte
  let first ← liftM ((WordLoop.index start).map UInt64.toNat)
  ChainTail.result host callback ord state first stop packed

private def runChain (host : Host) (callback : Option ChainCall.Provider) (ord : Option Nat)
    (state : Bytes) :
    {k : Action ctx (chainResult host callback ord state) // Preserves k.run} := by
  unfold chainResult
  apply readBind (operand ord) (operandInput ord).preserves_load; intro start
  apply readBind codeByte preserves_byte; intro stop
  apply readBind codeByte preserves_byte; intro packed
  apply readBind (liftAction _) (preserves_lift _); intro first
  exact ChainTail.run host callback ord state first stop packed

attribute [local irreducible] Price.chain Price.chainBlocks

theorem chain_result (host : Host) (callback : Option ChainCall.Provider)
    (agrees : ChainCall.Agrees host.context callback) (ord : Option Nat) (dst : Nat) :
    ReleaseMachine.chain true (Price.chain .word64) host ord dst = (do
      let state ← ReleaseWords.operand (ReleaseMachine.effects ord)
      let result ← chainResult host callback ord state
      ReleaseMachine.write dst (result.getD state)) := by
  simp only [ReleaseMachine.chain,ReleaseMachine.readValue,ReleaseMachine.withIndex,
    ReleaseEffects.operand_eq,ReleaseEffects.choose_eq,ReleaseEffects.segments_eq,
    ReleaseMachine.effects,chainResult,↓reduceIte,bind_assoc]
  apply bind_same; intro state
  apply bind_same; intro start
  apply bind_same; intro stop
  apply bind_same; intro packed
  apply bind_same; intro first
  exact ChainTail.result_eq host callback agrees ord dst state first stop packed

def chain (host : Host) (callback : Option ChainCall.Provider)
    (agrees : ChainCall.Agrees host.context callback) (ord : Option Nat) (dst : Nat) :
    Action ctx (ReleaseMachine.chain true (Price.chain .word64) host ord dst) := by
  rw [chain_result _ _ agrees]
  exact (operandInput ord).writeResult (fun v => (runChain host callback ord v).val)
    (fun v => (runChain host callback ord v).property) dst

end RegScript.CSource.Physical

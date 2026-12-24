import RegScript.Nano.Batch.Payload
import RegScript.Nano.Storage.StoreEmbedding

set_option maxRecDepth 8192
namespace RegScript.NanoBase.WalkBatch
open ControlBranch OperandFrame CandidateProbe

/-- A successful BATCH lookup identifies the physical row whose contents
are copied after the length-dependent debit. -/
structure BankCell (bs cs : Nat) where
  bank : Fin bs
  age : Fin cs

def BankCell.row (c : BankCell bs cs) (p : Ports n m bs cs) :=
  p.state.inside ((StoreFrame.bank c.bank cs).slots c.age)

def cellAt (p : Ports n m bs cs) (f : Frame m) (id : Nat) (age : Int) : Option (BankCell bs cs) :=
  if 0≤age ∧ age≤(min (cs-1) (2^32-1) : Nat) then
    if a : age.toNat<cs then
      if b : id<bs then
        let c : BankCell bs cs := ⟨⟨id,b⟩,⟨age.toNat,a⟩⟩
        if f (p.state.pin (StoreFrame.bank c.bank cs).present) && f ((c.row p).pin live) &&
            decide (TapeInvocation.readWord f (rowSize (c.row p).pin)≤520) then some c else none
      else none
    else none
  else none

end RegScript.NanoBase.WalkBatch

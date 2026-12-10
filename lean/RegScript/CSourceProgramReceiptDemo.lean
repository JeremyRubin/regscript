import RegScript.CSourceProgramReceipt

namespace RegScript.CSource.ProgramReceipt.Demo
open VM Native Host

/-- READ r0,1. Four iterations take the true IF arm, move r0 to the alt
stack, pop onto the main stack, TAKE into r1, and save the site in r2.
The skipped arm occupies one signing slot per iteration. The final two
comparisons require the last saved slot to be 23 and the copied byte to be x. -/
def program : Bytes :=
  [0x00,1, 0x50,4,22, 0xb0,0x14,0x11,12,5,
   0xb0,0x19,0, 0xbf,0x1a, 0xb1,0x18,0x20, 0xb0,0x1b,0xfe,2,
   0xc0,0xff,2,0x6e,0x6f,
   0xc2,0xff,4,0,0,0,23, 0xc1,0xff,1,0x78]

def witness (matched : Bool) : List Bytes :=
  Host.leafWitness program [if matched then 0x78 else 0x79] [] none

def receipt (matched : Bool) : Receipt :=
  if matched then ⟨true,61,771⟩ else ⟨false,0,0⟩

private theorem eval (ctx : Context) (matched : Bool) :
    evalLeaf ctx program [if matched then 0x78 else 0x79] 832 =
      if matched then some (.normal 771) else none := by
  cases matched <;> cbv

private theorem root0 (leaf : Bytes) : Host.merkleRoot Hash.sha256 [] leaf = leaf := rfl

theorem transaction (tx : Host.Tx) (idx : UInt32) (input : Host.Input)
    (present : tx.inputs[idx.toNat]? = some input)
    (commitment : input.spent.script = [0x52,0x20] ++ Host.leafHash Hash.sha256 program)
    (matched : Bool) :
    Receipt.ofLeaf (workBudget (Host.witnessSize (witness matched))) (Host.checkInput tx idx (witness matched)) =
      receipt matched := by
  let stream : Bytes := [if matched then 0x78 else 0x79]
  have auth := commitment.trans (congrArg ([0x52,0x20] ++ ·) (root0 _).symm)
  have h := Host.checkInput_eq_leaf tx idx input program stream [] none present (by decide) auth
  have cap : Host.witnessSize (witness matched) ≤ 4000000 := by cases matched <;> decide
  have work : workBudget (Host.witnessSize (witness matched)) = 832 := by cases matched <;> rfl
  change Host.checkInput tx idx (witness matched) =
    (if Host.witnessSize (witness matched) ≤ 4000000 then evalLeaf _ program stream
      (workBudget (Host.witnessSize (witness matched))) else none) at h
  rw [if_pos cap, work, eval _ matched] at h
  rw [h, work]
  cases matched <;> rfl

/-- The public source-linked verifier returns the same two concrete receipts
as the handwritten rs_verify regression on either supported word size. -/
theorem verify (r : MixedReceipt.Resources σ) (scratch : Verify.Scratch) (bits : Nat)
    (abi : bits = 32 ∨ bits = 64) (resident : Dest.Resident r.layout r.memory)
    (tx : Host.Tx) (idx : UInt32) (input : Host.Input)
    (present : tx.inputs[idx.toNat]? = some input)
    (commitment : input.spent.script = [0x52,0x20] ++ Host.leafHash Hash.sha256 program)
    (matched : Bool) : verifyInput r scratch bits tx idx (witness matched) = receipt matched := by
  rw [verifier_eq r scratch bits abi resident]
  exact transaction tx idx input present commitment matched

end RegScript.CSource.ProgramReceipt.Demo

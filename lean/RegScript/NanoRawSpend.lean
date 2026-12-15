import RegScript.NanoPresentedExecution
import RegScript.NanoSpentScript

namespace RegScript.NanoBase.RawSpend
open OperandFrame

/-- The arena allows at most 520000 one-byte slots in any declared bank. -/
abbrev cells := 520000

theorem capacity_bound (used code cap : Nat) (b : ReleaseDirectory.Bank)
    (ok : ReleaseDirectory.place used code cap = some b) : cap ≤ cells := by
  by_cases declared : 0 < code ∧ code ≤ 1040 ∧ 0 < cap
  · let width := if code ≤ 520 then code else code-520
    let stride := if code ≤ 520 then width else width+2
    have nonzero : 1 ≤ stride := by dsimp [stride,width]; split <;> omega
    have fits : used + cap*stride ≤ 520000 := by
      by_cases fit : used+cap*stride≤520000
      · exact fit
      · simp [ReleaseDirectory.place, declared, guard, failure, fit, stride, width] at ok
    have room := Nat.mul_le_mul_left cap nonzero
    simp only [Nat.mul_one] at room
    unfold cells
    omega
  · simp [ReleaseDirectory.place, declared, guard, failure] at ok

abbrev storage (t : TransactionFields.Shape) (work : Nat) := TransactionFields.total t*8+work
abbrev Machine (t : TransactionFields.Shape) (p : PresentedFrame.Shape) (work : Nat) :=
  PresentedExecution.Machine p cells (storage t work)

def transaction (t : TransactionFields.Shape) (p : PresentedFrame.Shape) (work : Nat) :=
  (PresentedExecution.extension p cells (storage t work)).inside (Product.left (TransactionFields.total t*8) work)

def state (t : TransactionFields.Shape) (p : PresentedFrame.Shape) (work : Nat) :=
  (PresentedExecution.extension p cells (storage t work)).inside (Product.right (TransactionFields.total t*8) work)

def witness (t : TransactionFields.Shape) (p : PresentedFrame.Shape) (work : Nat) :=
  (PresentedWalk.scanned p 64 cells (PresentedExecution.workspace (storage t work))).inside (PresentedScan.authenticated p)

def script (t : TransactionFields.Shape) (p : PresentedFrame.Shape) (work : Nat) :=
  (witness t p work).inside (TransactionFields.spent p)

def load (t : TransactionFields.Shape) (p : PresentedFrame.Shape) (work : Nat) : Body (Machine t p work) :=
  TransactionFields.loadSpent t (transaction t p work) (script t p work)

/-- No caller provides the spent script, directory, digest, or decoded program. -/
def input (tx : Host.Tx) (idx : UInt32) (stream item control : Bytes) (annex : Option Bytes)
    (ticks : UInt32) (work : Nat) :=
  let t := TransactionFields.shape tx
  let p := PresentedFrame.forWidth 34 stream item control annex
  let a := PresentedFrame.inputWith 34 (fun _ => false) stream item control annex
  (transaction t p work).put (PresentedExecution.fromFrame p a ticks cells (storage t work))
    (TransactionFields.encode tx idx)

private theorem separate (t : TransactionFields.Shape) (p : PresentedFrame.Shape) (work : Nat) :
    before (transaction t p work) (script t p work) := by
  let w := PresentedExecution.workspace (storage t work)
  let sc := PresentedWalk.scanned p 64 cells w
  let ext := PresentedWalk.extension p 64 cells w
  have free := PresentedWalk.scanned_extension p 64 cells w
  have a : before sc (PresentedExecution.extension p cells (storage t work)) :=
    outside_embedding ext _ sc free
  have b : before sc (transaction t p work) := outside_embedding _ _ sc a
  have c : before (transaction t p work) (witness t p work) :=
    outside_embedding sc _ _ (before_symm _ _ b)
  exact outside_embedding _ _ _ c

theorem load_eq (tx : Host.Tx) (idx : UInt32) (stream item control : Bytes) (annex : Option Bytes)
    (ticks : UInt32) (work : Nat) :
    let t := TransactionFields.shape tx
    let p := PresentedFrame.forWidth 34 stream item control annex
    let f := input tx idx stream item control annex ticks work
    run (load t p work) f = do
      let i ← tx.inputs[idx.toNat]?
      guard (i.spent.script.length=34)
      return (script t p work).put f (TransactionFields.scriptBits i.spent.script 34) := by
  exact TransactionFields.loadSpent_eq _ _ _ _ _
    (Layout.get_put ..) (separate _ _ _)

/-- Selection, persistent-state initialization, execution and receipt
publication all use a single bounded caller frame. -/
def assemble (t : TransactionFields.Shape) (p : PresentedFrame.Shape) (work : Nat)
    (init : Body (Machine t p work)) (arms : TapeWalk.Handlers (Machine t p work)) :=
  let program := (load t p work).seq (init.seq (PresentedExecution.execute p cells (storage t work) arms))
  FinalReceipt.close program (PresentedExecution.receipt p cells (storage t work))

end RegScript.NanoBase.RawSpend

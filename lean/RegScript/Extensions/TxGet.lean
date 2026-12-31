import RegScript.Transaction

/-! Indexed transaction field reads. The transaction and
spent outputs have already passed the host's structural checks. -/
namespace RegScript.Extensions.TxGet

/-- Supplied by the host after script-path authentication. The leaf
and siblings come from the same selected witness, in leaf-to-root order. -/
structure AuthenticatedPath where
  leaf : Vector UInt8 32
  siblings : List Bytes
  width : ∀ h ∈ siblings, h.length = 32
  depth : siblings.length ≤ 128

structure Context where
  tx : Host.Tx
  current : Fin tx.inputs.length
  hasAnnex : Bool
  paths : Fin tx.inputs.length → Option AuthenticatedPath

def Context.path (ctx : Context) (i : Nat) : Option AuthenticatedPath :=
  if h : i < ctx.tx.inputs.length then ctx.paths ⟨i,h⟩ else none

/-- The index is the unsigned value of the scalar operand. The scope
of the selector determines whether that operand is present. -/
inductive Field where
  | version | lockTime | inputCount | outputCount | inputIndex | hasAnnex
  | inputLeafHash (i : Nat)
  | inputPrevout (i : Nat) | inputSequence (i : Nat)
  | inputAmount (i : Nat) | inputScript (i : Nat)
  | outputAmount (i : Nat) | outputScript (i : Nat)
  | spendingTotal | txFee

/-- Specification of the host's cached totals. Every spent output counts,
including inputs verified under other script rules. -/
def spendingTotal (tx : Host.Tx) : Nat :=
  (tx.inputs.map fun i => i.spent.amount.toNat).sum

def outputTotal (tx : Host.Tx) : Nat :=
  (tx.outputs.map fun o => o.amount.toNat).sum

def select (ctx : Context) : Field → Option Bytes
  | .version => some (Host.le 4 ctx.tx.version.toNat)
  | .lockTime => some (Host.le 4 ctx.tx.lockTime.toNat)
  | .inputCount => some (Host.le 4 ctx.tx.inputs.length)
  | .outputCount => some (Host.le 4 ctx.tx.outputs.length)
  | .inputIndex => some (Host.le 4 ctx.current.val)
  | .hasAnnex => some [if ctx.hasAnnex then 1 else 0]
  | .inputLeafHash i => (ctx.path i).map fun path => path.leaf.toArray.toList
  | .inputPrevout i => (ctx.tx.inputs[i]?).map Host.Input.prevout
  | .inputSequence i => (ctx.tx.inputs[i]?).map fun x => Host.le 4 x.sequence.toNat
  | .inputAmount i => (ctx.tx.inputs[i]?).map fun x => Host.le 8 x.spent.amount.toNat
  | .inputScript i => (ctx.tx.inputs[i]?).map fun x => x.spent.script
  | .outputAmount i => (ctx.tx.outputs[i]?).map fun x => Host.le 8 x.amount.toNat
  | .outputScript i => (ctx.tx.outputs[i]?).map Host.Output.script
  | .spendingTotal =>
    let spent := spendingTotal ctx.tx
    if spent < 2^64 then some (Host.le 8 spent) else none
  | .txFee =>
    let spent := spendingTotal ctx.tx
    let paid := outputTotal ctx.tx
    if paid ≤ spent ∧ spent < 2^64 then some (Host.le 8 (spent - paid)) else none

/-- The receipt includes the dispatch tick. A host can check the
length on a borrowed span and debit the input before copying. -/
def read (ctx : Context) (field : Field) : Option (Bytes × Nat) := do
  let value ← select ctx field
  guard (value.length ≤ 520)
  return (value, 1 + VM.units value.length)

theorem read_iff (ctx : Context) (field : Field) (value : Bytes) (ticks : Nat) :
    read ctx field = some (value, ticks) ↔
      select ctx field = some value ∧ value.length ≤ 520 ∧
        ticks = 1 + VM.units value.length := by
  cases h : select ctx field with
  | none => simp [read, h]
  | some bs =>
    by_cases small : bs.length ≤ 520
    · simp [read, h, guard, small, eq_comm]
      rintro rfl
      simp [small]
    · simp [read, h, guard, small, failure]
      rintro rfl
      exact fun ok _ => small ok

/-- A funded transaction with representable amounts exposes both
words at the ordinary eight-byte price. -/
theorem totals_eq (ctx : Context) (fits : spendingTotal ctx.tx < 2^64)
    (funded : outputTotal ctx.tx ≤ spendingTotal ctx.tx) :
    read ctx .spendingTotal = some (Host.le 8 (spendingTotal ctx.tx), 2) ∧
    read ctx .txFee = some (Host.le 8 (spendingTotal ctx.tx - outputTotal ctx.tx), 2) := by
  simp [read_iff, select, fits, funded, Host.le, VM.units]

theorem oversized_output (ctx : Context) (i : Nat) (out : Host.Output)
    (atIndex : ctx.tx.outputs[i]? = some out) (large : 520 < out.script.length) :
    read ctx (.outputScript i) = none := by
  simp [read, select, atIndex, guard, Nat.not_le.mpr large, failure]

theorem missing_input (ctx : Context) (i : Nat) (outside : ctx.tx.inputs.length ≤ i) :
    read ctx (.inputLeafHash i) = none ∧ read ctx (.inputPrevout i) = none ∧ read ctx (.inputSequence i) = none ∧
    read ctx (.inputAmount i) = none ∧ read ctx (.inputScript i) = none := by
  simp [read, select, Context.path, Nat.not_lt.mpr outside]

theorem missing_output (ctx : Context) (i : Nat) (outside : ctx.tx.outputs.length ≤ i) :
    read ctx (.outputAmount i) = none ∧ read ctx (.outputScript i) = none := by
  simp [read, select, List.getElem?_eq_none outside]

private def exampleTx : Context :=
  ⟨⟨2, 0, [⟨Vector.replicate 32 0, 7, ⟨1000, [0x51]⟩, 0xfffffffd⟩],
    [⟨258, [0x51, 0x00]⟩, ⟨300, List.replicate 520 1⟩, ⟨400, List.replicate 521 2⟩]⟩,
    ⟨0, by decide⟩, false, fun _ => none⟩

#guard read exampleTx (.inputLeafHash 0) == none
#guard read exampleTx .inputCount == some ([1,0,0,0], 2)
#guard read exampleTx .spendingTotal == some ([0xe8,3,0,0,0,0,0,0], 2)
#guard read exampleTx .txFee == some ([42,0,0,0,0,0,0,0], 2)
#guard read exampleTx .hasAnnex == some ([0], 2)
#guard read exampleTx (.inputAmount 0) == some ([0xe8,3,0,0,0,0,0,0], 2)
#guard read exampleTx (.inputScript 0) == some ([0x51], 2)
#guard read exampleTx (.inputPrevout 1) == none
#guard read exampleTx (.outputAmount 0) == some ([2,1,0,0,0,0,0,0], 2)
#guard read exampleTx (.outputScript 0) == some ([0x51,0], 2)
#guard read exampleTx (.outputScript 1) == some (List.replicate 520 1, 66)
#guard read exampleTx (.outputScript 2) == none
#guard read exampleTx (.outputAmount 2) == some ([0x90,1,0,0,0,0,0,0], 2)
#guard read exampleTx (.outputAmount 3) == none

end RegScript.Extensions.TxGet

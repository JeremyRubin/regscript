import RegScript.Nano.Mounted.Call
import RegScript.Nano.Mounted.Values

set_option maxRecDepth 8192
namespace RegScript.NanoBase.MountedTrace
open PresentedExecution OperandFrame
private abbrev cs := RawSpend.cells

/-- Storage disjointness for any caller-supplied ordinal slot. -/
structure BorrowedRegions (i : Input s extra) : Prop where
  meter : BorrowedSafe i
  condition : ConditionSafe i
  store : ∀ slot,i.borrowed=some slot → before slot (MountedSeed.store s extra)
  arithmetic : ∀ slot,i.borrowed=some slot → before slot (PresentedWalk.arithmetic s 64 cs (workspace extra))
  rows : ∀ slot,i.borrowed=some slot → before slot (MountedSeed.store s extra) ∧ before slot (PresentedWalk.rowWork s 64 cs (workspace extra))
  payload : ∀ slot,i.borrowed=some slot → before slot (MountedSeed.store s extra) ∧
    before slot (PresentedExecution.ports s cs extra).scratch ∧ before slot (ports s extra).streamPosition
  transaction : ∀ slot,i.borrowed=some slot → before slot (PresentedWalk.extension s 64 cs (workspace extra)) ∧
    before slot (MountedSeed.store s extra) ∧ before slot (PresentedWalk.meter s 64 cs (workspace extra))

theorem BorrowedRegions.main (i : Input s extra) (main : i.borrowed=none) : BorrowedRegions i := by
  constructor <;> intro slot use <;> rw [main] at use <;> contradiction

end RegScript.NanoBase.MountedTrace

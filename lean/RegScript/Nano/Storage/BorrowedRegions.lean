import RegScript.Nano.Mounted.BatchCall

set_option maxRecDepth 8192
namespace RegScript.NanoBase.MountedTrace
open PresentedExecution OperandFrame WalkBatch
private abbrev cs := RawSpend.cells

/-- Every instruction may use its own shared workspace while a routine
borrows the BATCH caller's visit ordinal. -/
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

private theorem within (p : WalkBatch.Ports n m bs cs) (l : Layout k m) (h : before p.scratch l) : before (visitOrdinal p.scratch) l := by
  let data := Product.left (56+255*32) (64+(33+BatchAge.width))
  let byte : Layout 8 (56+255*32) := Layout.slice 48 (by decide)
  exact fun j => h (data.pin (byte.pin j))

private theorem subregion (parent : Layout a m) (part : Layout b a) (slot : Layout k m) (h : before slot parent) :
    before slot (parent.inside part) := outside_embedding parent part slot h

theorem BorrowedRegions.visit (i : Input s extra) : BorrowedRegions (visitInput i) := by
  let p := batchPorts s extra
  let w := workspace extra
  let slot := visitOrdinal p.scratch
  have bank := visitStore s 64 cs w
  have billing := visitMeter s 64 cs w
  have ext := within p _ (extensionFree s 64 cs w)
  have work := within p _ (rowWorkFree s 64 cs w)
  have math := within p _ (arithmeticFree s 64 cs w)
  have stream := visitField s 64 cs w 96 64 (by decide)
  have data : before slot (PresentedExecution.ports s cs extra).scratch := by
    apply subregion;apply subregion;apply subregion;apply subregion;apply subregion
    exact ext
  constructor <;> intro cell eq <;> cases eq
  · exact billing
  · exact visitCondition s 64 cs w
  · exact bank
  · exact math
  · exact ⟨bank,work⟩
  · exact ⟨bank,data,stream⟩
  · exact ⟨ext,bank,billing.2⟩

end RegScript.NanoBase.MountedTrace

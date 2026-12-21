import RegScript.Nano.Batch.Delta
import RegScript.Nano.Mounted.Call

namespace RegScript.NanoBase.WalkBatch
open OperandFrame

private abbrev dataWidth := 32+4+4+8+8+255*32
private abbrev mathWidth := 64+(33+BatchAge.width)

private theorem sides (a b : Nat) : before (Product.left a b) (Product.right a b) := by
  intro i;simp [Product.left,Product.right,Layout.slice,show ¬a≤i.val by omega]

private theorem halves (p : Layout (a+b) m) : before (p.inside (Product.left a b)) (p.inside (Product.right a b)) :=
  embedding_before p _ _ (sides a b)

structure DeltaSpace (p : Ports n m bs cs) (id : Fin 255) : Prop where
  saved : before (cursorAge p.scratch id) ((deltaInput p.scratch).inside (Product.left 32 32))
  lower : before p.source ((deltaInput p.scratch).inside (Product.left 32 32))
  upper : before p.source ((deltaInput p.scratch).inside (Product.right 32 32))
  work : before (deltaInput p.scratch) (ageWork p.scratch)
  result : before (ageWork p.scratch) (ageResult p.scratch)

theorem deltaSpace (p : Ports n m bs cs) (id : Fin 255) (apart : before p.source p.scratch) : DeltaSpace p id := by
  let data := p.scratch.inside (Product.left dataWidth mathWidth)
  let math := p.scratch.inside (Product.right dataWidth mathWidth)
  let rest := math.inside (Product.right 64 (33+BatchAge.width))
  have dataMath : before data math := halves p.scratch
  have away := outside_embedding p.scratch (Product.right dataWidth mathWidth) p.source apart
  have input : before p.source (deltaInput p.scratch) := outside_embedding math _ _ away
  have old : before (cursorAge p.scratch id) math := fun i => dataMath ((Layout.slice (56+id.val*32) (by have := id.isLt;dsimp [dataWidth];omega) : Layout 32 dataWidth).pin i)
  have oldInput : before (cursorAge p.scratch id) (deltaInput p.scratch) := outside_embedding math _ _ old
  exact ⟨outside_embedding _ _ _ oldInput,outside_embedding _ _ _ input,outside_embedding _ _ _ input,
    outside_embedding rest _ _ (halves math),before_symm _ _ (halves rest)⟩

theorem mountedOutside (s : PresentedFrame.Shape) (bs cs extra : Nat) :
    let p := PresentedWalk.batchPorts s bs cs extra
    before p.source p.scratch := by
  dsimp only
  apply outside_embedding
  apply outside_embedding
  apply outside_embedding
  apply outside_embedding
  exact sides _ _

end RegScript.NanoBase.WalkBatch

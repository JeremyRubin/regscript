import RegScript.Nano.Segments.GatherFold
import RegScript.Nano.Stack.PluralBank
import RegScript.Nano.Transaction.Trace

set_option maxRecDepth 8192
namespace RegScript.NanoBase.MountedTrace
open OperandFrame PresentedExecution TapeRefinement WalkHashOps WalkSegments

theorem bulkSegments (i : Input s extra) (regions : BorrowedRegions i) (refs os) (o pc len : Nat) :
    BulkSegments i refs os o pc len := by
  let w := hashArea s extra
  let state := MountedSeed.store s extra
  let buf := (data w).inside buffer
  let region := (Product.left Data WalkSha.width).inside buffer
  have aligned : w.inside region=buf := (Layout.inside_assoc ..).symm
  intro f st v pre n cap next held pos prefix_ installed positive fits limit room
  have stage := pluralBank i regions refs os f st held pos region pre cap n v installed positive fits limit room next
  dsimp only at stage ⊢
  rw [show (hashArea s extra).inside region=buf from aligned] at stage
  specialize stage ((prefix_encoded w f pre).mp prefix_)
  by_cases good : (pre++(v.values.drop (v.values.length-n)).flatten).length≤cap
  · rw [if_pos good] at stage ⊢
    obtain ⟨g,ran,assembled,out,h,keep⟩ := stage
    have old (a : Layout OperandFrame.Width Data) (clear : before buffer a) : ((data w).inside a).get g=((data w).inside a).get f := by
      funext j
      apply keep
      · exact embedding_before (data w) a buffer (before_symm _ _ clear) j
      · have exterior : state.localPin (((data w).inside a).pin j)=none :=
          before_symm _ _ (outside_embedding _ a _ (outside_embedding w _ state (hashStore s extra))) j
        refine ⟨fun _ => ?_,?_,fun _ => ?_⟩ <;>change (state.localPin _).bind _=none <;>rw [exterior] <;>rfl
    exact ⟨g,ran,out,h,(prefix_encoded w g _).mpr assembled,old node bufferNode,old indexRow bufferIndex⟩
  · rw [if_neg good] at stage ⊢
    exact stage

end RegScript.NanoBase.MountedTrace

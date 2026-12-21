import RegScript.Nano.Segments.VectorSource
import RegScript.Nano.Segments.GatherScalar
import RegScript.Nano.Mounted.Row

set_option maxRecDepth 8192
namespace RegScript.NanoBase.MountedTrace
open ControlBranch OperandFrame WalkHashOps PresentedExecution

private abbrev cs := RawSpend.cells

theorem publishHash (i : Input s extra) (regions : BorrowedRegions i) (refs os) (f : Frame (M s extra)) (st : ReleaseMachine.State)
    (held : holds i refs os f st) (empty : st.code=[]) (dst fuel calls blocks : Nat) (room : fuel<2^32) (digest : Bytes)
    (fits : digest.length≤520) (job : Plan (M s extra))
    (rounds : ∀ mid,MeterViews.Stable s 64 cs (workspace extra) f mid →
      ∃ g,eval job mid=eval (WalkValue.write (MountedSeed.store s extra) ((data (hashArea s extra)).inside node) (by decide) dst) g ∧
        valueOf ((data (hashArea s extra)).inside node) g=digest ∧ ∀ j,(hashArea s extra).localPin j=none → g j=mid j) :
    Option.Rel (holds i refs os) (eval ((hashCharge s extra fuel calls blocks).seq job) f) (finishHash dst digest fuel calls blocks st) := by
  have charge := hashCharge_eq i regions.meter refs os f st held fuel calls blocks room
  rw [eval,finishHash]
  generalize started : eval (hashCharge s extra fuel calls blocks) f=out at charge ⊢
  by_cases budget : fuel≤st.remaining
  · rw [if_pos budget] at charge ⊢
    cases out with
    | none => cases charge
    | some mid =>
      obtain ⟨old,fixed⟩ := Option.rel_some_some.mp charge
      rw [Option.bind_some,finishPaid dst digest (hashPaid st fuel calls blocks) (show (hashPaid st fuel calls blocks).code=[] from empty)]
      obtain ⟨g,ran,value,keep⟩ := rounds mid fixed
      rw [ran]
      let w := hashArea s extra
      have apart := before_symm _ _ (outside_embedding (data w) node _ (outside_embedding w _ _ (hashStore s extra)))
      exact writeRow i refs os g (hashPaid st fuel calls blocks) _ apart (hashState i regions refs os mid g _ old keep)
        dst digest value fits regions.store
  · rw [if_neg budget] at charge ⊢
    cases out <;>cases charge
    exact .none

end RegScript.NanoBase.MountedTrace

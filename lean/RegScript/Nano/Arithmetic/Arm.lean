import RegScript.Nano.Mounted.Arithmetic
import RegScript.Nano.Presented.Walk

set_option maxRecDepth 16384

namespace RegScript.NanoBase.WalkArithmetic
open ArithmeticCall CandidateProbe OperandFrame ReleaseMachine

def selectors (a : Args) (tail : Bytes) := a.sx::a.sy::tail

def operands (a : Args) (tail : Bytes) :=
  if a.op=32 then a.upper::selectors a tail else selectors a tail

theorem mountedRelease (src : Layout n m) (wire : UlebSelect.BytePins n)
    (block : Layout (MeteredCall.Size bs cs false) m) (short : 8≤bs)
    (h k : UInt8) (pc len : Nat) (f : Frame m) (st : State) (ord : Option Nat) (tail : Bytes)
    (away : before src ((machine block).inside (StoreFrame.argumentLayout bs cs)))
    (ready : Ready bs cs ((machine block).get f) st ord) (bound : st.remaining<2^32)
    (supported : handles k.toNat) (width : len=if k=32 then 5 else 4)
    (code : st.code=operands (decoded wire h k pc (src.get f)) tail) :
    (run (body src wire block short h k pc len) f).map
      (fun g => MeteredCall.observe false bs cs (by omega) {st with code:=tail} (block.get g)) =
      ReleaseWords.arithmetic (effects ord) k (h.toNat%16) st := by
  let a := decoded wire h k pc (src.get f)
  let t := {st with code:=selectors a tail}
  have plain : k ≠ 32 := by rintro rfl; contradiction
  have same : t = st := by
    have c : st.code = selectors a tail := by simpa [operands,a,decoded,plain] using code
    unfold t
    rw [←c]
  rw [← Opcode.arithmetic_eq _ k _ supported]
  have r : Ready bs cs ((machine block).get f) t ord :=
    ⟨preservedStore ready.store t rfl rfl,ready.counters,ready.ordinal⟩
  rw [mounted src wire block short h k pc len f t ord tail away r bound rfl]
  have mod16 : h.toNat%16%256=h.toNat%16 := Nat.mod_eq_of_lt (by omega)
  simp only [admitted,plain,if_false] at width ⊢
  simp [decoded,plain,width,mod16,debit,same]

end RegScript.NanoBase.WalkArithmetic

namespace RegScript.NanoBase.PresentedWalk
open WalkArithmetic OperandFrame ReleaseMachine

/-- Specialize the live arithmetic transition to the policy arm that
the authenticated walker actually selects at this program offset. -/
theorem policyArithmetic (s : PresentedFrame.Shape) (bs cs extra : Nat) (short : 8≤bs)
    (ops : TapeWalk.Handlers (size s bs cs extra)) (h k : UInt8) (supported : handles k.toNat)
    (pc len : Nat) (f : Frame (size s bs cs extra)) (st : State) (ord : Option Nat) (tail : Bytes)
    (ready : Ready bs cs ((store s bs cs extra).get f) st ord) (bound : st.remaining<2^32)
    (width : len=if k=32 then 5 else 4)
    (code : st.code=operands (decoded (wire s) h k pc ((scanned s bs cs extra).get f)) tail) :
    (ControlBranch.eval ((arms s bs cs extra short ops).policy h k pc len) f).map
      (fun g => MeteredCall.observe false bs cs (by omega) {st with code:=tail} ((arithmetic s bs cs extra).get g)) =
      ReleaseWords.arithmetic (effects ord) k (h.toNat%16) st := by
  simp only [arms,supported,if_true,ControlBranch.eval]
  apply mountedRelease _ _ _ short h k pc len f st ord tail _ ready bound supported width code
  intro i
  change (((store s bs cs extra).localPin ((scanned s bs cs extra).pin i)).bind _)=none
  rw [scanned_store s bs cs extra i];rfl

end RegScript.NanoBase.PresentedWalk

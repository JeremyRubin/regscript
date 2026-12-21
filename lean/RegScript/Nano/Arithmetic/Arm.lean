import RegScript.Nano.Mounted.Arithmetic
import RegScript.Nano.Presented.Walk

set_option maxRecDepth 16384

namespace RegScript.NanoBase.WalkArithmetic
open ArithmeticCall CandidateProbe OperandFrame ReleaseMachine

def selectors (a : Args) (tail : Bytes) := a.sx::a.sy::tail

def operands (a : Args) (tail : Bytes) :=
  if a.op=32 then a.upper::selectors a tail else selectors a tail

private theorem upperByte (f : Frame n) (pins : BytePins n) :
    (∀ j : Fin 8,4≤j.val → f (pins j)=false) ↔ octet f pins < 16 := by
  let v := (octet f pins).toBitVec
  change _ ↔ v.toNat<2^4
  rw [BitVec.toNat_lt_iff_getLsbD_eq_false 4 (by decide)]
  constructor
  · intro h j
    by_cases ok : 4+j<8
    · exact (octet_at f pins ⟨4+j,ok⟩).trans (h _ (by change 4≤4+j;omega))
    · exact BitVec.getLsbD_of_ge v _ (by omega)
  · intro h j lower
    rw [←octet_at f pins j]
    exact (show 4+(j.val-4)=j.val by omega) ▸ h (j.val-4)

private theorem release (a : Args) (dst : Nat) (ord : Option Nat) (st : State) (tail : Bytes)
    (code : st.code=operands a tail) (high : a.op≠32 → a.upper=0) :
    ReleaseWords.arithmetic (effects ord) a.op dst st =
      if a.op=32 ∧ ¬a.upper<16 then none else
      (debit (decide (a.op=32)).toNat {st with code:=selectors a tail}).bind
        (fun q => Opcode.stage (effects ord) a.op dst a.upper.toNat q.2) := by
  rw [←Opcode.arithmetic_eq]
  by_cases mul : a.op=32
  · have input : codeByte st=some (a.upper,{st with code:=selectors a tail}) := by
      simp [codeByte,code,operands,mul]
    simp only [Opcode.arithmetic,mul,if_true,decide_true,Bool.toNat_true,true_and]
    change (codeByte st).bind (fun q => ((guard (q.1<16) : ReleaseMachine.Op Unit) q.2).bind
      (fun u => (debit 1 u.2).bind fun z => Opcode.stage (effects ord) 32 dst q.1.toNat z.2))=_
    rw [input,Option.bind_some]
    by_cases ok : a.upper<16
    · simp only [guard,ok,if_true,not_true_eq_false,if_false];rfl
    · simp only [guard,ok,if_false,not_false_eq_true,if_true];rfl
  · have zero := high mul
    have c : st.code=selectors a tail := by simpa [operands,mul] using code
    have same : {st with code:=selectors a tail}=st := by rw [←c]
    simp only [Opcode.arithmetic,mul,if_false,false_and,decide_false,Bool.toNat_false,zero,same]
    simp [debit]

/-- An admitted frame at the release arithmetic arm, before the handler
has consumed MUL's optional high destination or either selector. -/
theorem mountedRelease (src : Layout n m) (wire : UlebSelect.BytePins n)
    (block : Layout (MeteredCall.Size bs cs false) m) (short : 8≤bs)
    (h k : UInt8) (pc len : Nat) (f : Frame m) (st : State) (ord : Option Nat) (tail : Bytes)
    (away : before src ((machine block).inside (StoreFrame.argumentLayout bs cs)))
    (ready : Ready bs cs ((machine block).get f) st ord) (bound : st.remaining<2^32)
    (width : len=if k=32 then 5 else 4)
    (code : st.code=operands (decoded wire h k pc (src.get f)) tail) :
    (run (body src wire block short h k pc len) f).map
      (fun g => MeteredCall.observe false bs cs (by omega) {st with code:=tail} (block.get g)) =
      ReleaseWords.arithmetic (effects ord) k (h.toNat%16) st := by
  let a := decoded wire h k pc (src.get f)
  let t := {st with code:=selectors a tail}
  have high : a.op≠32 → a.upper=0 := by intro no;change k≠32 at no;simp [a,decoded,no]
  have right := release a a.dst.toNat ord st tail code high
  have dest : a.dst.toNat=h.toNat%16 := UInt8.toNat_ofNat_of_lt' (by have := h.toNat_lt;change h.toNat%16<256;omega)
  rw [dest,show a.op=k from rfl] at right
  rw [right]
  have r : Ready bs cs ((machine block).get f) t ord :=
    ⟨preservedStore ready.store t rfl rfl,ready.counters,ready.ordinal⟩
  rw [mounted src wire block short h k pc len f t ord tail away r bound rfl]
  have mod16 : h.toNat%16%256=h.toNat%16 := Nat.mod_eq_of_lt (by omega)
  by_cases mul : k=32
  · simp only [admitted,mul,if_true] at width ⊢
    rw [width];simp only [true_and,upperByte]
    by_cases good : octet (src.get f) (wire (pc+2))<16 <;> simp [a,decoded,mul,t,mod16,good]
  · simp only [admitted,mul,if_false] at width ⊢
    simp [a,decoded,mul,width,t,mod16]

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
  apply mountedRelease _ _ _ short h k pc len f st ord tail _ ready bound width code
  intro i
  change (((store s bs cs extra).localPin ((scanned s bs cs extra).pin i)).bind _)=none
  rw [scanned_store s bs cs extra i];rfl

end RegScript.NanoBase.PresentedWalk

import RegScript.NanoAtomBytes
import RegScript.NanoFramedValues

namespace RegScript.NanoBase.TapeBytes
open ReleaseControl VM

private theorem fixedLength (n : Nat) (wire args rest : Bytes) (yes : Wire.fixed n wire=some (.op args rest)) : args.length=n := by
  by_cases has : (wire.take n).length=n
  · simp [Wire.fixed,Wire.span,has] at yes
    obtain ⟨rfl,rfl⟩ := yes
    exact has
  · simp only [List.length_take] at has
    simp [Wire.fixed,Wire.span,has] at yes

private def operandCount (k : UInt8) :=
  if k=32 then 4 else if k.toNat ∈ [2,4,5,6,7,8,9,37,38,39] then 3 else 2

private theorem nums (k : UInt8) (ok : WalkArithmetic.handles k.toNat) : k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=32 := by
  rcases ok with h|h|h|h|h
  · exact .inl (UInt8.toNat_inj.mp h)
  · exact .inr (.inl (UInt8.toNat_inj.mp h))
  · exact .inr (.inr (.inl (UInt8.toNat_inj.mp h)))
  · exact .inr (.inr (.inr (.inl (UInt8.toNat_inj.mp h))))
  · exact .inr (.inr (.inr (.inr (UInt8.toNat_inj.mp h))))

private theorem classified (h k : UInt8) (input : Bytes)
    (known : (∃ op : OrdinaryRow.Op,k=OrdinaryRow.opcode op) ∨ WalkArithmetic.handles k.toNat) :
    ReleaseControl.policy h k input=
      if h != 176 && k==19 then some .success else Wire.fixed (operandCount k) (k::input) := by
  have value (op : OrdinaryRow.Op) : ReleaseControl.policy h (OrdinaryRow.opcode op) input=
      if h != 176 && OrdinaryRow.opcode op==19 then some .success else Wire.fixed (operandCount (OrdinaryRow.opcode op)) (OrdinaryRow.opcode op::input) := by
    cases op with
    | bytes kind => cases kind <;> simp [ReleaseControl.policy,Wire.policyFrame,OrdinaryRow.opcode,CPolicyBytes.Kind.code,operandCount] <;> rfl
    | logic kind => cases kind <;> simp [ReleaseControl.policy,Wire.policyFrame,OrdinaryRow.opcode,operandCount] <;> rfl
    | _ => by_cases eq : h=176 <;> simp [ReleaseControl.policy,Wire.policyFrame,OrdinaryRow.opcode,operandCount,eq] <;> rfl
  rcases known with ⟨op,rfl⟩|a
  · exact value op
  · rcases nums k a with rfl|rfl|rfl|rfl|rfl <;>
      simp [ReleaseControl.policy,Wire.policyFrame,operandCount] <;> rfl

private theorem classify (d : Directory) (mode : Bool) (depth : Nat) (h k : UInt8) (rest : Bytes)
    (hdr : h.toNat/16=11) (known : k.toNat<62 ∧ k≠12 ∧ k≠13 ∧ k≠15 ∧ k≠27) :
    frame d mode depth h (k::rest)=(ReleaseControl.policy h k rest).map Frame.ordinary := by
  obtain ⟨small,a,b,c,e⟩ := known
  have na : k.toNat≠12 := fun yes => a (UInt8.toNat_inj.mp yes)
  have nb : k.toNat≠13 := fun yes => b (UInt8.toNat_inj.mp yes)
  have nc : k.toNat≠15 := fun yes => c (UInt8.toNat_inj.mp yes)
  have ne : k.toNat≠27 := fun yes => e (UInt8.toNat_inj.mp yes)
  simp [frame,hdr,na,nb,nc,ne,show k.toNat≠62 by omega,show k.toNat≠63 by omega,show ¬64≤k.toNat by omega]
  cases ReleaseControl.policy h k rest <;> rfl

private theorem policySize (d : Directory) (mode : Bool) (wire : Bytes) (pc len depth w : Nat) (h k : UInt8)
    (args : Bytes) (header : h.toNat/16=11)
    (kind : (∃ op : OrdinaryRow.Op,k=OrdinaryRow.opcode op) ∨ WalkArithmetic.handles k.toNat)
    (hit : ProgramTokens.source d mode wire pc len depth=.atom w (.ordinary h (k::args))) :
    w=1+operandCount k := by
  have good : k.toNat<62 ∧ k≠12 ∧ k≠13 ∧ k≠15 ∧ k≠27 := by
    rcases kind with ⟨op,rfl⟩|num
    · cases op with
      | bytes b => cases b <;> decide
      | logic b => cases b <;> decide
      | _ => decide
    · rcases nums k num with rfl|rfl|rfl|rfl|rfl <;> decide
  obtain ⟨width,rest,split_⟩ := ordinaryPrefix d mode wire pc len depth w h (k::args) hit
  have read : CompiledScan.read d mode depth h (k::(args++rest))=
      (ReleaseControl.policy h k (args++rest)).map Frame.ordinary := by
    rw [CompiledScan.read_eq,Scanner.frame_eq,classify d mode depth h k _ header good]
  simp only [ProgramTokens.source,split_,List.cons_append,read,classified h k (args++rest) kind] at hit
  split at hit
  · contradiction
  · cases v : Wire.fixed (operandCount k) (k::(args++rest)) with
    | none => simp [v,ProgramTokens.token] at hit
    | some result =>
      cases result <;> simp only [v,Option.map_some,ProgramTokens.token,reduceCtorEq] at hit
      rename_i words tail
      obtain ⟨size_,_⟩ := ProgramTokens.Token.atom.inj hit
      rw [←size_,fixedLength _ _ _ _ v]

theorem ordinarySize (d : Directory) (mode : Bool) (wire : Bytes) (pc len depth w : Nat) (h : UInt8)
    (op : OrdinaryRow.Op) (args : Bytes) (header : h.toNat/16=11)
    (hit : ProgramTokens.source d mode wire pc len depth=.atom w (.ordinary h (OrdinaryRow.opcode op::args))) :
    w=if OrdinaryRow.binary op then 4 else 3 := by
  rw [policySize d mode wire pc len depth w h _ args header (.inl ⟨op,rfl⟩) hit]
  cases op with
  | bytes b => cases b <;> rfl
  | logic b => cases b <;> rfl
  | _ => rfl

theorem numericSize (d : Directory) (mode : Bool) (wire : Bytes) (pc len depth w : Nat) (h k : UInt8)
    (args : Bytes) (header : h.toNat/16=11) (num : WalkArithmetic.handles k.toNat)
    (hit : ProgramTokens.source d mode wire pc len depth=.atom w (.ordinary h (k::args))) : w=if k=32 then 5 else 4 := by
  rw [policySize d mode wire pc len depth w h k args header (.inr num) hit]
  rcases nums k num with rfl|rfl|rfl|rfl|rfl <;> rfl

end RegScript.NanoBase.TapeBytes

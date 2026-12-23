import RegScript.ReleasePartitions
import RegScript.Nano.Control.DefinitionLocation
import RegScript.Nano.Admission.ScannedPolicy

set_option maxRecDepth 8192
namespace RegScript.NanoBase.ScannedOperands
open AtomPath ProgramTokens ReleaseControl Wire.CPolicyFrame

/-- Ordinary forms retain their operand bytes. Special forms retain the
bounds and active directory that the scanner used when decoding them. -/
inductive Admitted (d : Directory) (mode : Bool) : Atom → Prop where
  | core (h args) (form : Core h args) : Admitted d mode (.ordinary h args)
  | effect (h k args) (kind : ReleaseEffectFields.kind h=some k)
      (shape : (k≠35 ∧ args.length=1) ∨ (k=35 ∧ Policy k args)) :
      Admitted d mode (.ordinary h args)
  | policy (h k args) (group : h.toNat/16=11) (form : Policy k args)
      (allowed : policyMarker k.toNat=false ∧ ¬(64≤k.toNat ∧ k.toNat≤166))
      (dst : (42≤k.toNat ∧ k.toNat≤46) ∨ h=176 ∨ requiresZero k=false) :
      Admitted d mode (.ordinary h (k::args))
  | call (id : Nat) (main : mode=false) (target : id<d.routines.length) : Admitted d mode (.call id)
  | batch (b : ReleaseBatch.Batch) (main : mode=false) (wire rest : Bytes)
      (records : ReleaseBatch.read d.routines.length d.banks.length (520000-d.bankBytes) wire=some (b,rest)) :
      Admitted d mode (.batch b)
  | bank (dst kind id : Nat) (age : Option (UInt8 × Nat)) (wire rest : Bytes)
      (kindRange : 64≤kind ∧ kind≤166) (encoded : bankFrame dst kind wire=some (.special (.bank dst kind id age) rest)) :
      Admitted d mode (.bank dst kind id age)

private theorem fromOrdinary (d : Directory) (mode : Bool) (depth : Nat) (h : UInt8) (input args rest : Bytes)
    (hit : frame d mode depth h input=some (.ordinary (.op args rest))) : Admitted d mode (.ordinary h args) := by
  unfold frame at hit
  by_cases call : h=92 <;> simp only [call,if_true,if_false] at hit
  · cases input <;> simp [Option.bind_eq_some_iff] at hit
  by_cases batch : h=93 <;> simp only [batch,if_true,if_false] at hit
  · simp [Option.bind_eq_some_iff] at hit
  by_cases cond : h=83 <;> simp only [cond,if_true,if_false] at hit
  · cases input <;> simp [ReleaseControl.branch,Option.bind_eq_some_iff] at hit
  by_cases group : h.toNat/16=11
  · cases input with
    | nil => simp [group] at hit
    | cons k input =>
      simp only [group,bne_self_eq_false,Bool.false_eq_true,if_false,show ¬(11:Nat)=1 by decide,show ¬(11:Nat)=2 by decide,show ¬(11:Nat)=3 by decide,
        show ¬(11:Nat)=5 by decide,show ¬(11:Nat)=9 by decide,show ¬(11:Nat)=10 by decide,show ¬(11:Nat)=12 by decide,false_and] at hit
      split at hit
      · cases hit
      rename_i live
      split at hit
      · exact False.elim (bankFrame_ne_ordinary _ _ _ _ hit)
      rename_i bank
      simp only [bind,Option.bind_eq_some_iff] at hit
      obtain ⟨shape,raw,out⟩ := hit
      cases Option.some.inj out
      obtain ⟨a,rfl,form,dst⟩ := policyOperands h k input args rest raw
      exact .policy h k a group form ⟨by simpa using live,by simpa using bank⟩ dst
  · by_cases effect : h.toNat/16=5 ∧ h≠80
    · have family := effect.1
      simp [family,effect.2,Option.bind_eq_some_iff] at hit
      obtain ⟨k,kind,shape⟩ := effectOperands h input args rest hit
      exact .effect h k args kind shape
    rw [if_neg effect] at hit
    apply Admitted.core
    apply core h input args rest group
    by_cases hash : h.toNat/16=1 <;> by_cases constant : h.toNat/16=2 <;>
      by_cases digits : h.toNat/16=9 <;> by_cases reduction : h.toNat/16=10 <;> by_cases equal : h.toNat/16=12 <;> by_cases slice : h.toNat/16=3 <;>
      simpa [hash,constant,digits,reduction,equal,slice,group,Option.bind_eq_some_iff] using hit

/-- Every instruction that the physical scanner can expose has one of
the exact decode forms. Malformed frames and early success markers
produce a different scan result and cannot appear among these atoms. -/
theorem tokenShape (d : Directory) (mode : Bool) (wire : Bytes) (pc len depth w : Nat) (a : Atom)
    (read : source d mode wire pc len depth=.atom w a) : Admitted d mode a := by
  cases a with
  | ordinary h args =>
    obtain ⟨_,input,rest,_,hit⟩ := TapeBytes.ordinaryFrame _ _ _ _ _ _ _ _ _ read
    exact fromOrdinary d mode depth h input args rest hit
  | call id =>
    have main := TapeBytes.invokeMode d mode wire pc len depth w (.call id) (.inl ⟨id,rfl⟩) read
    subst mode;exact .call id rfl (TapeBytes.callPrefix d wire pc len depth w id read).1
  | batch b =>
    have main := TapeBytes.invokeMode d mode wire pc len depth w (.batch b) (.inr ⟨b,rfl⟩) read
    subst mode
    obtain ⟨data,rest,_,decoded,_⟩ := TapeBytes.batchPrefix d wire pc len depth w b read
    exact .batch b rfl data rest decoded
  | bank dst k id age =>
    obtain ⟨_,_,data,rest,_,_,_,_,lo,hi,encoded,_⟩ := TapeBytes.bankPrefix d wire pc len depth w dst k id age read
    exact .bank dst k id age data rest ⟨lo,hi⟩ encoded

theorem scanned (d : Directory) (mode : Bool) (wire : Bytes) (xs : List Instr) (parsed : ReleaseControl.scan d mode wire=.code xs)
    (pc op os) (path : At pc op os xs) : Admitted d mode op :=
  scanAtoms d mode wire xs parsed _ (tokenShape d mode wire) pc op os path

theorem routine (d : Directory) (wire : Bytes) (r : Routine) (parsed : ReleaseControl.routine d wire=some r)
    (pc op os) (path : At pc op os r.code) : Admitted d true op :=
  routineAtoms d wire r parsed _ (tokenShape d true wire) pc op os path

end RegScript.NanoBase.ScannedOperands

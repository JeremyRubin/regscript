import RegScript.Nano.Control.DefinitionLocation
import RegScript.Nano.Admission.ScannedPolicy

set_option maxRecDepth 8192
namespace RegScript.NanoBase.ScannedOperands
open AtomPath ProgramTokens ReleaseControl Wire.CPolicyFrame

/-- Ordinary forms retain their operand bytes. Special forms retain the
bounds and active directory that the scanner used when decoding them. -/
inductive Admitted (d : Directory) (mode : Bool) : Atom → Prop where
  | core (h args) (form : Core h args) : Admitted d mode (.ordinary h args)
  | policy (h k args) (group : h.toNat/16=11) (form : Policy k args)
      (allowed : k≠12 ∧ k≠13 ∧ k≠15 ∧ k≠62 ∧ k≠63 ∧ ¬(64≤k.toNat ∧ k.toNat≤166))
      (definition : mode=true → k≠27) (dst : (42≤k.toNat ∧ k.toNat≤46) ∨ h=176 ∨ requiresZero k=false) :
      Admitted d mode (.ordinary h (k::args))
  | call (id : Nat) (main : mode=false) (target : id<d.routines.length) : Admitted d mode (.call id)
  | batch (b : ReleaseBatch.Batch) (main : mode=false) (wire rest : Bytes)
      (records : ReleaseBatch.read d.routines.length d.banks.length (520000-d.bankBytes) wire=some (b,rest)) :
      Admitted d mode (.batch b)
  | bank (dst kind id : Nat) (age : Option (UInt8 × Nat)) (wire rest : Bytes)
      (kindRange : 64≤kind ∧ kind≤166) (encoded : bankFrame dst kind wire=some (.special (.bank dst kind id age) rest)) :
      Admitted d mode (.bank dst kind id age)

private theorem bankOrdinary (dst kind : Nat) (xs args rest : Bytes) :
    bankFrame dst kind xs≠some (.ordinary (.op args rest)) := by
  let parse (id : Nat) (bs : Bytes) : Option ReleaseControl.Frame := do
    if kind/16=4 || (kind=160 || kind = 166) then
      let age::bs := bs | none
      if age=255 then
        let (n,suffix) ← ReleaseBatch.u32 bs
        return .special (.bank dst kind id (some (age,n))) suffix
      return .special (.bank dst kind id (some (age,0))) bs
    return .special (.bank dst kind id none) bs
  have no (id : Nat) (bs : Bytes) : parse id bs≠some (.ordinary (.op args rest)) := by
    by_cases age : kind/16=4 || (kind=160 || kind = 166)
    · cases bs with
      | nil => simp [parse,age]
      | cons a bs =>
        by_cases special : a=255 <;> simp [parse,age,special,Option.bind_eq_some_iff]
    · simp [parse,age]
  intro hit
  by_cases dest : dst<15
  · by_cases ext : kind≥160
    · cases xs with
      | nil => simp [bankFrame,dest,ext,guard] at hit
      | cons b xs => exact no b.toNat xs (by cases xs <;> simp [bankFrame,dest,ext,guard,parse] at hit ⊢ <;> exact hit)
    · exact no (kind%16) xs (by cases xs <;> simp [bankFrame,dest,ext,guard,parse] at hit ⊢ <;> exact hit)
  · simp [bankFrame,dest,guard,failure] at hit

private theorem fromOrdinary (d : Directory) (mode : Bool) (depth : Nat) (h : UInt8) (input args rest : Bytes)
    (hit : frame d mode depth h input=some (.ordinary (.op args rest))) : Admitted d mode (.ordinary h args) := by
  by_cases group : h.toNat/16=11
  · cases input with
    | nil => simp [frame,group] at hit
    | cons k input =>
      simp only [frame,group,bne_self_eq_false,Bool.false_eq_true,if_false] at hit
      split at hit
      · cases hit
      rename_i live
      split at hit
      · simp [guard,Option.bind_eq_some_iff] at hit
      rename_i batch
      split at hit
      · simp [guard,Option.bind_eq_some_iff] at hit
      rename_i call
      split at hit
      · exact False.elim (bankOrdinary _ _ _ _ _ hit)
      rename_i bank
      split at hit <;> try contradiction
      rename_i defn
      simp only [bind,Option.bind_eq_some_iff] at hit
      obtain ⟨shape,raw,out⟩ := hit
      cases Option.some.inj out
      obtain ⟨a,rfl,form,dst⟩ := policyOperands h k input args rest raw
      have allowed : k≠12 ∧ k≠13 ∧ k≠15 ∧ k≠62 ∧ k≠63 ∧ ¬(64≤k.toNat ∧ k.toNat≤166) := by
        simp only [ReleaseControl.policyMarker,Bool.or_eq_true,decide_eq_true_eq,Bool.and_eq_true] at live bank
        refine ⟨?_,?_,?_,?_,?_,by omega⟩ <;> intro eq <;> subst k <;> simp at *
      have site : mode=true → k≠27 := by intro on eq;subst mode;subst k;simp at defn
      exact .policy h k a group form allowed site dst
  · simp [frame,group,Option.bind_eq_some_iff] at hit
    exact .core h args (core h input args rest group hit)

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

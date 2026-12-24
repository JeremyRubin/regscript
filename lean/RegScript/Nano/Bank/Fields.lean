import RegScript.Nano.Walk.Bank
import RegScript.ReleaseControl.Admission

set_option maxRecDepth 8192
namespace RegScript.NanoBase.TapeBytes
open ReleaseControl

/-- The scan authenticates the bank binding of the selected cursor.
Execution needs the slot bound and exactly the two encoded ULEBs. -/
def AgeFields (limit kind : Nat) (age : Option BankAge) (wire rest : Bytes) : Prop :=
  if kind/16=4 ∨ kind=160 ∨ kind=166 then
    match age with
    | some (.cursor selector arg) =>
      (selector-1)/2<limit ∧ ∃ head tail,wire=248::head ∧
        ReleaseBatch.u32 head=some (selector,tail) ∧ ReleaseBatch.u32 tail=some (arg,rest)
    | some (.indexed b n) =>
      b.toNat≠248 ∧ ∃ payload, wire=b::payload ∧
        if 240≤b.toNat ∧ b.toNat≤247 then ∃ hi : UInt8, payload=hi::rest ∧ n=hi.toNat
        else if b=255 then ReleaseBatch.u32 payload=some (n,rest) else n=0 ∧ payload=rest
    | none => False
  else age=none ∧ wire=rest

private theorem ageFields {bindings : Bytes} (dst kind selected id : Nat) (wire rest : Bytes) (age : Option BankAge)
    (read : bankBody bindings dst kind selected wire ReleaseBatch.u32=some (.special (.bank dst kind id age) rest)) :
    id=selected ∧ AgeFields bindings.length kind age wire rest := by
  by_cases aged : kind/16=4 ∨ kind=160 ∨ kind=166
  · have yes : (decide (kind/16=4) || (decide (kind=160) || decide (kind=166)))=true := by simpa using aged
    unfold AgeFields; rw [if_pos aged]
    cases wire with
    | nil => simp [bankBody,yes] at read
    | cons b bs =>
      simp only [bankBody,yes,if_true] at read
      split at read
      · rename_i pair
        cases bs with
        | nil => contradiction
        | cons hi tail =>
          cases read
          exact ⟨rfl,by omega,hi::rest,rfl,by rw [if_pos pair];exact ⟨hi,rfl,rfl⟩⟩
      rename_i ordinary
      split at read
      · rename_i sel
        subst b
        simp only [bind,Option.bind_eq_some_iff] at read
        obtain ⟨⟨selector,tail⟩,s,⟨arg,end_⟩,a,_,valid,h⟩ := read
        cases h
        have live : (selector-1)/2<bindings.length := by
          simp only [guard] at valid
          split at valid
          · rename_i ok
            exact (List.getElem?_eq_some_iff.mp ok.2).choose
          · contradiction
        exact ⟨rfl,live,bs,tail,rfl,s,a⟩
      rename_i plain
      have notCursor : b.toNat ≠ 248 := fun h => plain (UInt8.toNat_inj.mp h)
      split at read
      · rename_i far
        simp only [bind,Option.bind_eq_some_iff] at read
        obtain ⟨⟨n,tail⟩,raw,h⟩ := read
        cases h
        exact ⟨rfl,notCursor,bs,rfl,by rw [if_neg ordinary,if_pos far];exact raw⟩
      · rename_i short
        cases read
        exact ⟨rfl,notCursor,rest,rfl,by rw [if_neg ordinary,if_neg short];exact ⟨rfl,rfl⟩⟩
  · have no : (decide (kind/16=4) || (decide (kind=160) || decide (kind=166)))=false := by simpa using aged
    simp only [bankBody,no,Bool.false_eq_true,if_false] at read
    cases read
    simp [AgeFields,aged]

theorem bankFields {bindings : Bytes} (dst kind id : Nat) (age : Option ReleaseControl.BankAge) (wire rest : Bytes)
    (ok : bankFrame bindings dst kind wire=some (.special (.bank dst kind id age) rest)) :
    dst<15 ∧ (if kind<160 then id=kind%16 ∧ AgeFields bindings.length kind age wire rest else
      ∃ b payload,wire=b::payload ∧ id=b.toNat ∧ AgeFields bindings.length kind age payload rest) := by
  by_cases reg : dst<15
  · refine ⟨reg,?_⟩
    by_cases short : kind<160
    · rw [if_pos short]
      exact ageFields (bindings:=bindings) dst kind _ _ _ _ _ (by cases wire <;> simpa [bankFrame,reg,guard,show ¬kind≥160 by omega] using ok)
    · rw [if_neg short]
      cases wire with
      | nil => simp [bankFrame,reg,guard,show kind≥160 by omega] at ok
      | cons b payload =>
        exact ⟨b,payload,rfl,ageFields (bindings:=bindings) dst kind _ _ _ _ _ (by cases payload <;> simpa [bankFrame,reg,guard,show kind≥160 by omega] using ok)⟩
  · simp [bankFrame,reg,guard,failure] at ok

theorem AgeFields.suffix (h : AgeFields limit kind age wire rest) : rest <:+ wire := by
  unfold AgeFields at h
  split at h
  · split at h
    · obtain ⟨_,_,_,rfl,s,a⟩ := h
      exact ((ReleaseBatch.u32_suffix a).trans (ReleaseBatch.u32_suffix s)).trans (List.suffix_cons ..)
    · obtain ⟨_,tail,rfl,read⟩ := h
      split at read
      · obtain ⟨hi,rfl,_⟩ := read
        exact (List.suffix_cons ..).trans (List.suffix_cons ..)
      split at read
      · exact (ReleaseBatch.u32_suffix read).trans (List.suffix_cons ..)
      · rw [←read.2];exact List.suffix_cons ..
    · contradiction
  · rw [h.2];exact ⟨[],rfl⟩

end RegScript.NanoBase.TapeBytes

namespace RegScript.NanoBase.WalkBank
open CandidateProbe OperandFrame ControlBranch

abbrev family (kind : Nat) := if kind<160 then (kind-64)/16 else kind-160

end RegScript.NanoBase.WalkBank

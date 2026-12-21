import RegScript.Nano.Original.Admission
import RegScript.Nano.Admission.EntryReceipt

namespace RegScript.NanoBase.PresentedAdmission
open PooledEntry

/-- The three or four original witness items determine the wrapper's
funding check, including absent, empty and wrongly marked annexes. -/
theorem originalDebit (script stream item control live : Bytes) (annex : Option Bytes) (t : UInt32) (cost : Nat) :
    let e : Input := ⟨stream,live,item.length,control,annex⟩
    EntryProgram.unpack (debit (PresentedFrame.shape script stream item control annex) control annex live.length t cost) =
      (if e.admissible t then (atEntry live.length t).bind (EntryProgram.directoryReceipt · cost) else none) := by
  let e : Input := ⟨stream,live,item.length,control,annex⟩
  change _ = if e.admissible t then _ else _
  rw [←EntryProgram.expected_directory e t cost]
  congr 1
  cases control with
  | nil => simp [debit,EntryProgram.expected,EntryProgram.heads,e]
  | cons c tail =>
    have same : shape (PresentedFrame.shape script stream item (c::tail) annex)=EntryProgram.Shape.ofInput ⟨stream,live,item.length,c::tail,annex⟩ := rfl
    rw [debit,same]
    cases annex with
    | none => simp [EntryProgram.expected,EntryProgram.heads,EntryProgram.Shape.ofInput,e]
    | some bs =>
      cases bs with
      | nil => by_cases tag : c=0xdb <;> simp [EntryProgram.expected,EntryProgram.heads,EntryProgram.Shape.ofInput,e,tag,PresentedFrame.shape,PresentedFrame.forWidth]
      | cons a rest => rfl

/-- Every admitted raw frame has a real source entry receipt. Its
remaining balance pays the directory and supplies the release walker. -/
theorem fundedEntry (script stream item control : Bytes) (annex : Option Bytes) (t : UInt32) (v : PresentedScan.Funded)
    (found : PresentedScan.fundedInput script stream item control annex t=some v) :
    let e : Input := ⟨stream,v.layout.1.program,item.length,control,annex⟩
    e.admissible t ∧ ∃ pre, atEntry e.decoded.length t=some pre ∧
      v.layout.2.2≤pre.remaining.toNat ∧ v.paid.remaining.toNat=pre.remaining.toNat-v.layout.2.2 ∧
      v.paid.spent=(pre.spent.toNat+v.layout.2.2).toUInt32 := by
  obtain ⟨r,_,ok⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨paid,good,rfl⟩ := Option.map_eq_some_iff.mp ok
  rw [originalDebit] at good
  split at good
  · rename_i accepted
    obtain ⟨pre,entry,charged⟩ := Option.bind_eq_some_iff.mp good
    unfold EntryProgram.directoryReceipt at charged
    split at charged
    · rename_i enough
      cases charged
      refine ⟨accepted,pre,entry,enough,?_,rfl⟩
      exact UInt32.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt (Nat.sub_le ..) pre.remaining.toNat_lt)
    · contradiction
  · contradiction

end RegScript.NanoBase.PresentedAdmission

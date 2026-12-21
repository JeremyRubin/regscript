import RegScript.RV.Copy.Groups
import RegScript.RV.Emit.Rename

namespace RegScript.RVEmitLiterals
open RV64 Zstd
open RVCopyLiterals (Appended AtGroup Outside Window)

/-- All physical registers written by the symbol loop in each copy. -/
def groupWrites (paged : Bool) : List Nat :=
  if paged then [5,6,7,10,14,15,16,17,28,29,30]
  else [5,6,7,10,17,19,20,28,29,30,31]

private theorem unchanged {p : Bool} {s t : Registers}
    (kept : RVCopyLiterals.PreservesGroup (Site.project (groupSite p) s) t) :
    ∀ i, i ∉ groupWrites p → Site.restore (groupSite p) t i = s i := by
  have mapped : ∀ b : Bool, ∀ j ∈ [6,7,12,18,19,20,21,28,29,30,31],
      Site.reg (groupSite b) j ∈ groupWrites b := by decide +kernel
  intro i stable
  have fixed : Site.inverse (groupSite p) i ∉ [6,7,12,18,19,20,21,28,29,30,31] := by
    intro written
    exact stable (Site.reg_inverse (groupSite p) i ▸ mapped p _ written)
  rw [Site.restore, kept _ fixed, Site.project, Site.reg_inverse]

/-- Drive a positive number of Huffman symbols from word 112 (paged)
or 263 (contiguous). Success reaches word 184 or 335. An overdraw
leaves the tentative writes in RAM and branches to word 347. -/
theorem drive_groups (paged : Bool) {s : Registers} {mem : RAM} {tree : Huffman}
    {input : ByteArray} {ptr base f work dst count left k fuel : Nat} (old : ByteArray)
    (start : AtGroup (Site.project (groupSite paged) s) ptr f dst count left)
    (w : Window mem tree input ptr base f work dst count left)
    (nonempty : 0 < count) (budget : k+143*count ≤ fuel) :
    ∃ j t after, k ≤ j ∧ (∀ i, i ∉ groupWrites paged → t i = s i) ∧
      (∀ p, Outside ptr dst count p → after p = mem p) ∧
      match grouped (prepareTable tree.runs) tree.log input left old count with
      | none => (execute rv code fuel (Site.place (groupSite paged) 69) s).drive mem =
          (execute rv code j 347 t).drive after
      | some (bits, output) =>
        (execute rv code fuel (Site.place (groupSite paged) 69) s).drive mem =
          (execute rv code j (Site.place (groupSite paged) 141) t).drive after ∧
        AtGroup (Site.project (groupSite paged) t) ptr f (dst+count) 0 bits ∧
        readLE after 4 (ptr+24) = bits ∧ Appended old output after dst count := by
  obtain ⟨j, t, after, enough, keep, outside, run⟩ :=
    RVCopyLiterals.drive_groups (Site.groupExit (groupSite paged)) old start w nonempty budget
  refine ⟨j, Site.restore (groupSite paged) t, after, enough, unchanged keep, outside, ?_⟩
  simp only [region_emit, Site.groupExit, Site.restore_project, Site.project_restore,
    show Site.place (groupSite paged) 153 = 347 by rfl] at run ⊢
  exact run

end RegScript.RVEmitLiterals

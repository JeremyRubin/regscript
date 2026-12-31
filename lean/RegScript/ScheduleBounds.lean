import RegScript.GoodSchedule
import RegScript.ReadWindow
import RegScript.ZstdMatchWindow

/-! Sufficient layout rules and obstruction witnesses for P2. Keep a set
of old pages and a rolling window. The match and execution windows end
at the same arrival, so only the larger of the two has to be reserved. -/
namespace RegScript.GoodSchedule

open ExecutionReads (ActiveTrace activeRun)
open WordEncoding (Byte)
open Zstd

/-- At arrival i, an older page outside the pinned set can only be
live if it is in the preceding window. The pins may change at every
arrival. The incoming page needs one more slot. -/
theorem fits_window {pins : Nat → List Nat} {window count slots : Nat} {last : Nat → Nat}
    (space : ∀ i < count, (pins i).length + window < slots)
    (recent : ∀ p i, p < i → i < count → i ≤ last p → p ∉ pins i → i ≤ p + window) :
    PageSchedule.Fits slots count last := by
  intro i hi
  have sub : PageSchedule.prior last i ⊆ pins i ++ List.range' (i - window) window := by
    intro p member
    simp only [PageSchedule.prior, List.mem_filter, List.mem_range, decide_eq_true_eq] at member
    by_cases pin : p ∈ pins i
    · exact List.mem_append_left _ pin
    have := recent p i member.1 hi member.2 pin
    exact List.mem_append_right _ (List.mem_range'_1.mpr (by omega))
  have distinct : (PageSchedule.prior last i).Nodup := List.nodup_range.filter _
  exact Nat.lt_of_le_of_lt (distinct.length_le_of_subset sub) (by simpa using space i hi)

/-- One in-bounds trace per resident success is enough. An unreachable
path need not satisfy the layout rule. -/
def BoundedReads (program : RegScript.Bytes) (pins : List Nat) (back : Nat) : Prop :=
  ∀ ctx host args remaining state, Extensions.run ctx host program args remaining = some state →
    ∃ xs, ActiveTrace ctx host program args remaining xs ∧ (∀ x ∈ xs, x < program.length) ∧
      ReadWindow.Within (· ∈ pins) back xs

variable {body : List Byte} {physical : Nat} {result : Zstd.Result}
  {pins : List Nat} {back history : Nat}

/-- One trace per successful execution suffices. Extra members of the
family only make the capacity condition more conservative. -/
theorem of_family {family : UniversalSchedule.Family}
    (ok : decodeWith wire (taggedItem body) physical = some result)
    (large : 131072 < result.output.size)
    (reads : ∀ ctx host args remaining state,
      Extensions.run ctx host result.output.toList args remaining = some state →
      ∃ xs, ActiveTrace ctx host result.output.toList args remaining xs ∧
        (∀ x ∈ xs, x < result.output.toList.length) ∧ family (PageRead.lastUse 0 xs))
    (fits : let count := (result.output.size + 2047) / 2048
            PageSchedule.Fits 64 count
              (UniversalSchedule.envelope count (Native.lastUse result.trace) family)) :
    ∃ tape, TapeFits result.output.size tape ∧
      decodeWith wire (taggedItem (retape body tape)) physical = some result ∧
      Preserves result.output.toList (some tape) := by
  obtain ⟨choices, _, _, valid, len, pad⟩ := packed_six_bit_tape fits
  let tape := packChoices choices
  have format : TapeFits result.output.size tape := ⟨len, pad⟩
  obtain ⟨source, paths⟩ := UniversalSchedule.works_iff.mpr valid
  refine ⟨tape, format, (decoded_iff ok large format).mpr source, ?_⟩
  intro ctx host args remaining
  cases h : Extensions.run ctx host result.output.toList args remaining with
  | none =>
    cases scheduled : activeRun ctx (some tape) host result.output.toList args remaining with
    | none => rfl
    | some state =>
      have success := ExecutionReads.activeRun_success _ _ _ _ _ _ _ scheduled
      rw [h] at success
      contradiction
  | some state =>
    obtain ⟨xs, trace, bounds, member⟩ := reads _ _ _ _ _ h
    apply (trace.accepted tape state).mpr
    refine ⟨h, (PageRead.check_iff_valid tape xs bounds).mpr ?_⟩
    simpa using paths _ member

/-- The same tape covers every admissible path, even when each path
uses different subsets of the pinned pages. -/
theorem automatic
    (ok : decodeWith wire (taggedItem body) physical = some result)
    (large : 131072 < result.output.size)
    (reads : BoundedReads result.output.toList pins back)
    (historyBound : ∀ p, Native.lastUse result.trace p ≤ p + history)
    (space : pins.length + max back history < 64) :
    ∃ tape, TapeFits result.output.size tape ∧
      decodeWith wire (taggedItem (retape body tape)) physical = some result ∧
      Preserves result.output.toList (some tape) := by
  let family : UniversalSchedule.Family := fun last => ∀ p, p ∉ pins → last p ≤ p + back
  apply of_family ok large (family := family)
  · intro ctx host args remaining state h
    obtain ⟨xs, trace, bounds, order⟩ := reads _ _ _ _ _ h
    exact ⟨xs, trace, bounds, ReadWindow.lastUse_le order⟩
  · apply fits_window (pins := fun _ => pins) (window := max back history) (fun _ _ => space)
    intro p i _ hi live free
    rcases (UniversalSchedule.le_envelope_iff hi).mp live with use | ⟨f, allowed, use⟩
    · have := historyBound p
      omega
    · have := allowed p free
      omega

/-- The full P2 window leaves room for 55 arbitrary pinned pages. -/
theorem automatic_p2
    (ok : decodeWith wire (taggedItem body) physical = some result)
    (large : 131072 < result.output.size)
    (reads : BoundedReads result.output.toList pins back)
    (size : pins.length ≤ 55) (recent : back ≤ 8) :
    ∃ tape, TapeFits result.output.size tape ∧
      decodeWith wire (taggedItem (retape body tape)) physical = some result ∧
      Preserves result.output.toList (some tape) :=
  automatic ok large reads (Native.lastUse_p2 ok large) (by omega)

/-- Sixty pinned pages fit if matches and unpinned reads stay within
three pages. The distance condition concerns the actual encoded blocks. -/
theorem automatic_sixty
    (ok : decodeWith wire (taggedItem body) physical = some result)
    (large : 131072 < result.output.size)
    (reads : BoundedReads result.output.toList pins back)
    (distance : ∀ m ∈ Native.matchesOf result.trace, m.step.distance ≤ 6144)
    (size : pins.length ≤ 60) (recent : back ≤ 3) :
    ∃ tape, TapeFits result.output.size tape ∧
      decodeWith wire (taggedItem (retape body tape)) physical = some result ∧
      Preserves result.output.toList (some tape) :=
  automatic ok large reads (Native.lastUse_of_distance (pages := 3) distance) (by omega)

/-- With page-local matches the entire remaining budget is for execution.
Forward main can keep 63 pages, or 62 if a loop crosses a page boundary. -/
theorem automatic_local
    (ok : decodeWith wire (taggedItem body) physical = some result)
    (large : 131072 < result.output.size)
    (reads : BoundedReads result.output.toList pins back)
    (localCopy : ∀ m ∈ Native.matchesOf result.trace, ∀ j < m.step.length,
      (m.start + j - m.step.distance) / 2048 = (m.start + j) / 2048)
    (size : pins.length + back < 64) :
    ∃ tape, TapeFits result.output.size tape ∧
      decodeWith wire (taggedItem (retape body tape)) physical = some result ∧
      Preserves result.output.toList (some tape) :=
  automatic (history := 0) ok large reads (fun p => Nat.le_of_eq (Native.lastUse_local localCopy p))
    (by omega)

/-- A sharp obstruction. Each of 64 distinct earlier pages must survive
either for a match or for a read after the frontier reaches i. Different
pages may be justified by different successful executions. -/
theorem obstruction {pages : List Nat} {i : Nat}
    (ok : decodeWith wire (taggedItem body) physical = some result)
    (large : 131072 < result.output.size)
    (arrival : i < (result.output.size + 2047) / 2048)
    (distinct : pages.Nodup) (full : 64 ≤ pages.length)
    (live : ∀ p ∈ pages, p < i ∧
      (i ≤ Native.lastUse result.trace p ∨
        ∃ xs x y, Successful result.output.toList xs ∧ [x, y].Sublist xs ∧
          i ≤ x / 2048 ∧ y / 2048 = p)) :
    ¬ ∃ tape, TapeFits result.output.size tape ∧
      decodeWith wire (taggedItem (retape body tape)) physical = some result ∧
      Preserves result.output.toList (some tape) := by
  intro possible
  have room := ((feasible_iff ok large).mp possible).2 i arrival
  have sub : pages ⊆ PageSchedule.prior (envelope result) i := by
    intro p member
    obtain ⟨earlier, use⟩ := live p member
    refine List.mem_filter.mpr ⟨List.mem_range.mpr earlier, decide_eq_true ?_⟩
    apply (UniversalSchedule.le_envelope_iff arrival).mpr
    rcases use with copy | ⟨xs, x, y, success, pair, after, rfl⟩
    · exact .inl copy
    exact .inr ⟨_, ⟨xs, success, rfl⟩, Nat.le_trans after (ReadWindow.late_read pair)⟩
  exact Nat.not_le_of_gt room (Nat.le_trans full (distinct.length_le_of_subset sub))

end RegScript.GoodSchedule

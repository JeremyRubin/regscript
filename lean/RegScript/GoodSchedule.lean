import RegScript.ExecutionSchedule
import RegScript.UniversalSchedule

/-! One replacement tape for the fixed compressed blocks and every
successful execution of the decoded program. The family below ranges
over semantic witnesses. It requires no enumeration or unique trace. -/
namespace RegScript.GoodSchedule

open ExecutionReads (ActiveTrace activeRun)
open WordEncoding (Byte)
open Zstd

/-- Preserve the entire result, including rejection, for every transaction
context, host, argument stream and starting balance. -/
def Preserves (program : RegScript.Bytes) (schedule : Option ByteArray) : Prop :=
  ∀ ctx host args remaining, activeRun ctx schedule host program args remaining =
    Extensions.run ctx host program args remaining

/-- Include every witness for a successful resident run. A failed run
can have an arbitrary trace and imposes no scheduling requirement. -/
def Successful (program : RegScript.Bytes) (xs : List Nat) : Prop :=
  ∃ ctx host args remaining state, ActiveTrace ctx host program args remaining xs ∧
    Extensions.run ctx host program args remaining = some state

/-- A capacity bound alone says nothing about a byte past the end of
the last page. Keep the separate byte bounds from the trace theorem. -/
def InBounds (program : RegScript.Bytes) : Prop :=
  ∀ xs, Successful program xs → ∀ x ∈ xs, x < program.length

def demands (program : RegScript.Bytes) : UniversalSchedule.Family :=
  fun last => ∃ xs, Successful program xs ∧ last = PageRead.lastUse 0 xs

/-- A single concrete tape preserves all executions exactly when it
covers every successful trace. Existence of a trace for each execution
comes from projection of the instrumented interpreter. -/
theorem preserves_iff (program : RegScript.Bytes) (tape : ByteArray) :
    let count := (program.length + 2047) / 2048
    Preserves program (some tape) ↔
      InBounds program ∧ ∀ last, demands program last →
        PageSchedule.Valid 64 count last (unpackChoices wordRead tape count) := by
  intro count
  constructor
  · intro same
    have covers (xs : List Nat) (success : Successful program xs) :
        (∀ x ∈ xs, x < program.length) ∧
          PageSchedule.Valid 64 count (PageRead.lastUse 0 xs)
            (unpackChoices wordRead tape count) := by
      obtain ⟨ctx, host, args, remaining, state, trace, ok⟩ := success
      obtain ⟨_, stop, checked⟩ :=
        (trace.accepted tape state).mp ((same ctx host args remaining).trans ok)
      have bounds := PageRead.check_bounds checked
      exact ⟨bounds, (PageRead.check_iff_valid tape xs bounds).mp ⟨stop, checked⟩⟩
    refine ⟨fun xs success => (covers xs success).1, ?_⟩
    rintro _ ⟨xs, success, rfl⟩
    exact (covers xs success).2
  · rintro ⟨bounds, fits⟩ ctx host args remaining
    cases ok : Extensions.run ctx host program args remaining with
    | none =>
      cases scheduled : activeRun ctx (some tape) host program args remaining with
      | none => rfl
      | some state =>
        have success := ExecutionReads.activeRun_success _ _ _ _ _ _ _ scheduled
        rw [ok] at success
        contradiction
    | some state =>
      obtain ⟨xs, trace⟩ := ExecutionReads.activeTrace_exists ctx host program args remaining
      have success : Successful program xs := ⟨ctx, host, args, remaining, state, trace, ok⟩
      exact (trace.accepted tape state).mpr ⟨ok,
        (PageRead.check_iff_valid tape xs (bounds xs success)).mpr (fits _ ⟨xs, success, rfl⟩)⟩

variable {body : List Byte} {physical : Nat} {result : Zstd.Result} {tape : ByteArray}

/-- Decoder demand remains part of the envelope even for a program
with no successful executions. -/
noncomputable def envelope (result : Zstd.Result) : UniversalSchedule.Lifetime :=
  UniversalSchedule.envelope ((result.output.size + 2047) / 2048)
    (Native.lastUse result.trace) (demands result.output.toList)

theorem decoded_iff
    (ok : decodeWith wire (taggedItem body) physical = some result)
    (large : 131072 < result.output.size) (format : TapeFits result.output.size tape) :
    let count := (result.output.size + 2047) / 2048
    decodeWith wire (taggedItem (retape body tape)) physical = some result ↔
      PageSchedule.Valid 64 count (Native.lastUse result.trace)
        (unpackChoices wordRead tape count) := by
  obtain ⟨_, decoded, _⟩ := decode_retape ok large format
  have selected (b : Bool) : (if b then some result else none) = some result ↔ b := by
    cases b <;> simp
  intro count
  rw [decoded, selected]
  exact Native.matches_iff ok tape

theorem replacement_iff
    (ok : decodeWith wire (taggedItem body) physical = some result)
    (large : 131072 < result.output.size) (format : TapeFits result.output.size tape) :
    let count := (result.output.size + 2047) / 2048
    (decodeWith wire (taggedItem (retape body tape)) physical = some result ∧
      Preserves result.output.toList (some tape)) ↔
    InBounds result.output.toList ∧
      PageSchedule.Valid 64 count (envelope result) (unpackChoices wordRead tape count) := by
  have matchesOk := decoded_iff ok large format
  have readsOk := preserves_iff result.output.toList tape
  dsimp only at matchesOk readsOk ⊢
  rw [matchesOk, readsOk]
  simp only [Array.length_toList, envelope, ← UniversalSchedule.works_iff,
    UniversalSchedule.Works]
  exact ⟨fun ⟨d,b,v⟩ => ⟨b,d,v⟩, fun ⟨b,d,v⟩ => ⟨d,b,v⟩⟩

/-- The capacity test counts the union of all earlier pages needed at
each arrival. When it passes, greedy placement supplies a single packed
tape with correct padding. Computing this union is a separate problem. -/
theorem feasible_iff
    (ok : decodeWith wire (taggedItem body) physical = some result)
    (large : 131072 < result.output.size) :
    (∃ tape, TapeFits result.output.size tape ∧
      decodeWith wire (taggedItem (retape body tape)) physical = some result ∧
      Preserves result.output.toList (some tape)) ↔
    InBounds result.output.toList ∧
      PageSchedule.Fits 64 ((result.output.size + 2047) / 2048) (envelope result) := by
  constructor
  · rintro ⟨tape, format, same⟩
    obtain ⟨bounds, valid⟩ := (replacement_iff ok large format).mp same
    exact ⟨bounds, valid.fits⟩
  · rintro ⟨bounds, room⟩
    obtain ⟨choices, _, _, valid, len, pad⟩ := packed_six_bit_tape room
    have format : TapeFits result.output.size (packChoices choices) := ⟨len, pad⟩
    exact ⟨_, format, (replacement_iff ok large format).mpr ⟨bounds, valid⟩⟩

/-- Replacing the tape never changes the item length. The sender can
therefore test strict savings once for these particular blocks, including
the selector and all schedule bytes, before looking for a shared tape. -/
theorem shorter_iff
    (ok : decodeWith wire (taggedItem body) physical = some result)
    (large : 131072 < result.output.size) :
    (∃ tape, TapeFits result.output.size tape ∧
      (taggedItem (retape body tape)).size < result.output.size ∧
      decodeWith wire (taggedItem (retape body tape)) physical = some result ∧
      Preserves result.output.toList (some tape)) ↔
    (taggedItem body).size < result.output.size ∧ InBounds result.output.toList ∧
      PageSchedule.Fits 64 ((result.output.size + 2047) / 2048) (envelope result) := by
  rw [← feasible_iff ok large]
  constructor
  · rintro ⟨t, format, shorter, same⟩
    rw [(decode_retape ok large format).1] at shorter
    exact ⟨shorter, t, format, same⟩
  · rintro ⟨shorter, t, format, same⟩
    exact ⟨t, format, by rw [(decode_retape ok large format).1]; exact shorter, same⟩

private theorem realize {program : RegScript.Bytes} {sample : List UniversalSchedule.Lifetime}
    (member : ∀ last ∈ sample, demands program last) :
    ∃ traces : List (List Nat), traces.map (PageRead.lastUse 0) = sample ∧
      ∀ xs ∈ traces, Successful program xs := by
  induction sample with
  | nil => exact ⟨[], rfl, by simp⟩
  | cons last sample ih =>
    obtain ⟨head, tail⟩ := List.forall_mem_cons.mp member
    obtain ⟨xs, success, rfl⟩ := head
    obtain ⟨traces, rfl, valid⟩ := ih tail
    exact ⟨xs :: traces, rfl, List.forall_mem_cons.mpr ⟨success, valid⟩⟩

/-- A negative answer has at most 64 successful execution traces as
witnesses. An invalid offset takes one trace. Otherwise each of the 64
older pages at an overflow needs at most one trace to justify its use.
The sample still has to defeat every replacement of the fixed tape. -/
theorem finite_obstruction
    (ok : decodeWith wire (taggedItem body) physical = some result)
    (large : 131072 < result.output.size) :
    (¬ ∃ tape, TapeFits result.output.size tape ∧
      decodeWith wire (taggedItem (retape body tape)) physical = some result ∧
      Preserves result.output.toList (some tape)) ↔
    ∃ sample : List (List Nat), sample.length ≤ 64 ∧
      (∀ xs ∈ sample, Successful result.output.toList xs) ∧
      ¬ ∃ tape, TapeFits result.output.size tape ∧
        decodeWith wire (taggedItem (retape body tape)) physical = some result ∧
        ∀ xs ∈ sample, ∃ stop, PageRead.check tape result.output.size 0 xs = some stop := by
  constructor
  · intro bad
    by_cases bounds : InBounds result.output.toList
    · let count := (result.output.size + 2047) / 2048
      have full : ¬ ∃ choices, UniversalSchedule.Works 64 count
          (Native.lastUse result.trace) (demands result.output.toList) choices :=
        fun works => bad ((feasible_iff ok large).mpr
          ⟨bounds, (UniversalSchedule.feasible_iff ..).mp works⟩)
      obtain ⟨lasts, i, len, member, answer⟩ := UniversalSchedule.no_iff_finite.mp full
      obtain ⟨sample, rfl, success⟩ := realize member
      refine ⟨sample, by simpa using len, success, ?_⟩
      rintro ⟨tape, format, decoded, checks⟩
      have impossible := UniversalSchedule.schedule_spec 64 count
        (Native.lastUse result.trace) (sample.map (PageRead.lastUse 0))
      rw [answer] at impossible
      refine impossible.2 ⟨_, (decoded_iff ok large format).mp decoded, ?_⟩
      intro last h
      obtain ⟨xs, mem, rfl⟩ := List.mem_map.mp h
      obtain ⟨stop, checked⟩ := checks xs mem
      exact (PageRead.check_iff_valid tape xs (PageRead.check_bounds checked)).mp ⟨stop, checked⟩
    · obtain ⟨xs, badRead⟩ := Classical.not_forall.mp bounds
      obtain ⟨success, outside⟩ := Classical.not_imp.mp badRead
      refine ⟨[xs], by simp, by simpa using success, ?_⟩
      rintro ⟨_, _, _, checks⟩
      obtain ⟨_, checked⟩ := checks xs (by simp)
      exact outside (by simpa using PageRead.check_bounds checked)
  · rintro ⟨sample, _, member, blocked⟩ ⟨tape, format, decoded, same⟩
    refine blocked ⟨tape, format, decoded, ?_⟩
    intro xs mem
    obtain ⟨ctx, host, args, remaining, state, trace, success⟩ := member xs mem
    simpa using ((trace.accepted tape state).mp ((same ctx host args remaining).trans success)).2

/-- If each successful execution can already pass its own page checks,
byte bounds follow. The remaining condition for a shared transport item
is the union capacity. Individual tapes need not agree, and the fixed
decoder's matches are still checked even if no execution succeeds. -/
theorem transport_iff_of_individual
    (ok : decodeWith wire (taggedItem body) physical = some result)
    (large : 131072 < result.output.size)
    (each : ∀ ctx host args remaining state,
      Extensions.run ctx host result.output.toList args remaining = some state →
        ∃ tape, activeRun ctx (some tape) host result.output.toList args remaining = some state) :
    (∃ tape, TapeFits result.output.size tape ∧
      ZstdTransport.spec (taggedItem (retape body tape)) physical =
        some ⟨result.output.toList, some tape⟩ ∧
      Preserves result.output.toList (some tape)) ↔
    PageSchedule.Fits 64 ((result.output.size + 2047) / 2048) (envelope result) := by
  have bounds : InBounds result.output.toList := by
    rintro xs ⟨ctx, host, args, remaining, state, trace, success⟩
    obtain ⟨tape, passes⟩ := each ctx host args remaining state success
    obtain ⟨_, _, checked⟩ := (trace.accepted tape state).mp passes
    exact PageRead.check_bounds checked
  refine Iff.trans ?_ ((feasible_iff ok large).trans (and_iff_right bounds))
  apply exists_congr
  intro tape
  apply and_congr_right
  intro format
  obtain ⟨_, decoded, transported⟩ := decode_retape ok large format
  rw [transported, decoded]
  split <;> simp

/-- The resident path emits no tape through 128 KiB, independently of
the execution traces. -/
theorem resident {item : ByteArray}
    (ok : decodeWith wire item physical = some result) (small : result.output.size ≤ 131072) :
    ZstdTransport.spec item physical = some ⟨result.output.toList, none⟩ ∧
      Preserves result.output.toList none := by
  refine ⟨?_, fun _ _ _ _ => rfl⟩
  unfold decodeWith at ok
  unfold ZstdTransport.spec ZstdTransport.usingReaders
  split at ok <;> try contradiction
  rename_i rest shape
  obtain ⟨h, admitted, parsed⟩ := Option.bind_eq_some_iff.mp ok
  have size := (payload_complete admitted (by rw [executable_eq]; exact parsed)).1
  have empty := (prefix_bounds admitted).2.2.2.2.2.1.mpr (size ▸ small)
  simp [shape, admitted, parsed]
  simpa using empty

end RegScript.GoodSchedule

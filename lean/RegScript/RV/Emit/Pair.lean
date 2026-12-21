import RegScript.RV.Emit.BeforeMatch
import RegScript.RV.Emit.Restore
import RegScript.RV.Emit.Extract
import RegScript.RV.Emit.Parsed

namespace RegScript.RVEmitLiterals
open RV64 RVSlot Zstd
open RVCopyLiterals (Host)
open RVPagedMatch (Delivery frontier OutputState TableEffect)

set_option maxRecDepth 16384
set_option maxHeartbeats 800000

/-- Use the same memory routine and read-only visitor for both calls. -/
def matchHost (host : Host) (visit : Visitor) : RVPagedMatch.Host :=
  ⟨host, fun args m => (visit args m, m)⟩

private theorem match_valid {host : Host} {visit : Visitor} {ret visitor next : Nat}
    {h : Prefix} {sp out base start last : Nat} (valid : Valid host visit ret visitor)
    (caller : next ≠ 0x12000) (away : visitor ≠ 0 → visitor ≠ next) :
    (matchHost host visit).Valid next visitor h sp out base start last :=
  ⟨caller, fun enabled => ⟨away enabled, (valid.distinct enabled).2.1⟩, valid.hostOk.safe,
    fun args m => ⟨valid.safe args m, RVPagedMatch.Protected.refl ..⟩⟩

/-- During decoding the optional planning table is disabled. The
read-only visitor and match stores preserve all unread literals,
even when a match replaces the current page and no callback runs. -/
theorem PageState.after_match {h : Prefix} {sp out lit base start header visitor ctx last left : Nat}
    {initial m ram : RAM} {old : ByteArray} {bytes : Bytes} {ss : List LiteralSource.Segment}
    {host : Host} {visit : Visitor}
    (state : PageState h sp out lit base start header visitor ctx last left initial old ss m)
    (layout : Paging h sp out lit base start)
    (final : OutputState h out base start last visitor ctx initial bytes ram)
    (safe : RVPagedMatch.Respects h sp out base last (matchHost host visit).keeps m ram)
    (decoding : last = 0) :
    PageState h sp out lit base start header visitor ctx last left initial ⟨bytes⟩ ss ram := by
  have keep (p : Nat) (outside : RVPagedMatch.Outside h sp out base last p) : ram p = m p :=
    safe p outside (fun _ _ => rfl)
  refine ⟨final.record, ⟨?_, final.observe.pointer, final.observe.arg, final.pointer⟩,
    final.buffer, state.input.after_match layout.stable layout.apart ?_⟩
  · refine Eq.trans (read_same _ _ ?_) state.fields.sizeField
    have := layout.output
    have data := layout.buffer.2
    intro p lo hi
    exact keep p ⟨by omega, by omega, by omega, by omega, .inl decoding⟩
  · intro p frame record data
    exact keep p ⟨frame, by omega, by omega, data, .inl decoding⟩

/-- The two helper calls on the paged sequence path, given the caller's
argument registers and the remaining bytes of a valid literal section. The match
receives the RAM returned by the emitter, including any slot replacements.
An invalid distance or evicted source can still reject the sequence. -/
theorem drive_pair {r q : Registers} {m initial : RAM} {host : Host} {visit : Visitor}
    {visitor ctx last sp out lit base start n left : Nat} {body physical h}
    {old decoded : ByteArray} {ss : List LiteralSource.Segment}
    (ok : admit body physical = some h) (valid : Valid host visit (r 1) visitor)
    (layout : Paging h sp out lit base start) (stack : Stack r sp)
    (state : PageState h sp out lit base start (r 10) visitor ctx last left initial old ss m)
    (output : r 11 = out) (literals : r 12 = lit) (length : r 13 = n)
    (enough : n ≤ left) (small : left < 2^31) (fits : old.size+n+q 12 ≤ h.size)
    (drained : LiteralSource.drain .empty ss = some decoded)
    (target : RVPagedMatch.Layout q h sp out base start last) (arg : q 10 = out)
    (bounded : q 12 ≤ 16384) (caller : q 1 ≠ 0x12000) (away : visitor ≠ 0 → visitor ≠ q 1) :
    let fuel := 20+243*n
    let slot := Native.slotAt (schedule h)
    let literalsOut := Native.emit old.data decoded.data 0 n
    let answer := Native.ownerCopy (some slot) literalsOut (q 11) (q 12)
    ∃ between before regs ram pages rest, ∃ middle : ByteArray,
      (if n = 0 then between = m ∧ before = [] else
        ∃ t, service host visit (r 1) visitor fuel (2*n+1)
          ((linked emitLiteralsBytes (fuel+30) r).drive m) = some (t, between, before) ∧
          t 10 = 1 ∧ Preserved r t) ∧
      middle.size = old.size+n ∧ middle.data = literalsOut ∧
      LiteralSource.drain .empty rest = some (decoded.extract n decoded.size) ∧
      PageState h sp out lit base start (r 10) visitor ctx last (left-n) initial middle rest between ∧
      RVPagedMatch.serve (matchHost host visit) (q 1) visitor 222
        ((linked emitPagedMatchBytes 120 q).drive between) = some (regs, ram, pages) ∧
      regs 10 = (if answer.isSome then 1 else 0) ∧ Preserved q regs ∧
      ∀ bytes, answer = some bytes →
        bytes.size = old.size+n+q 12 ∧
        OutputState h out base start last visitor ctx initial bytes ram ∧
        (last = 0 → PageState h sp out lit base start (r 10) visitor ctx last (left-n)
          initial ⟨bytes⟩ rest ram) ∧
        TableEffect h last middle.size (q 11) (q 12) between ram ∧
        (visitor ≠ 0 → Physical.observed slot initial (memory old.data) (frontier h.size old.size) ++
          (before ++ pages).flatMap Delivery.bytes =
          Physical.observed slot initial (memory bytes) (frontier h.size bytes.size)) := by
  intro fuel slot literalsOut answer
  obtain ⟨middle, rest, copied⟩ :=
    copy_of_drain old drained (n := n) (by rw [state.input.remaining]; exact enough)
  obtain ⟨between, before, first, size, next, delivered⟩ :=
    drive_before_match ok valid layout stack state output literals length enough small (by omega) copied
  obtain ⟨native, suffix⟩ := copy_extract drained copied size
  have eq : answer = Native.ownerCopy (some slot) middle.data (q 11) (q 12) := by rw [native]
  have room : middle.data.size+q 12 ≤ h.size := by
    change middle.size+q 12 ≤ h.size
    omega
  obtain ⟨regs, ram, pages, second, status, keep, success⟩ :=
    RVPagedMatch.drive_native ok room bounded target arg (match_valid valid caller away)
      (next.toMatch valid)
  rw [eq]
  refine ⟨between, before, regs, ram, pages, rest, middle, first, size, native, suffix, next,
    second, status, keep, ?_⟩
  intro bytes good
  obtain ⟨count, final, table, safe, observer⟩ := success bytes good
  refine ⟨?_, final, next.after_match layout final safe, table, ?_⟩
  · rw [← size]
    exact count
  · intro enabled
    rw [List.flatMap_append, ← List.append_assoc, delivered enabled]
    exact observer enabled

end RegScript.RVEmitLiterals

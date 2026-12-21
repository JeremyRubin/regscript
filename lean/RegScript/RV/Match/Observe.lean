import RegScript.RV.Match.Return
import RegScript.RV.Match.Skip
import RegScript.RV.Match.Protect

namespace RegScript.RVPagedMatch
open RV64 RVSlot Zstd

set_option maxRecDepth 8192
set_option maxHeartbeats 600000

/-- If a page is due, inspect the actual jump, arguments and bytes
before the host runs. Continue for every ABI return and every change
to RAM outside the protected regions and the caller's watched bytes. Otherwise drive straight on. -/
def VisitThen (h : Prefix) (f out base start last visitor ctx pos n : Nat)
    (watch : Nat → Prop) (written : RAM) (next : Trace × RAM → Prop) (tr : Trace) (m : RAM) : Prop :=
  let run := tr.drive m
  if Visit visitor (pos+n) h.size then
    ∃ args, run.1 = .tail visitor args ∧ args 1 = address 38 ∧ args 10 = ctx ∧
      args 11 = pos/2048*2048 ∧
      args 12 = base + pageSlot wordRead (schedule h) (pos/2048)*2048 ∧
      args 13 = pos+n-pos/2048*2048 ∧ readLE run.2 4 (out+8) = pos+n ∧
      VisitorBytes run.2 written base h.size run.1 ∧
      ∀ result after, Restores args result →
        Protected h f out base start last run.2 after →
        (∀ p, watch p → after p = run.2 p) →
        next ((resume 93 args result).drive after)
  else next run

/-- Both paths subtract the piece length before deciding whether to
exit. A returning visitor and a skipped visit give the same guarantees
on the registers and the RAM needed to decode subsequent fragments. -/
theorem advance_host {r s : Registers} {h : Prefix}
    {f out base start last visitor ctx pos dist n len fuel : Nat}
    {watch : Nat → Prop} {initial written m : RAM} {next : Trace × RAM → Prop}
    (layout : Layout r h f out base start last)
    (within : pos+len ≤ h.size) (cap : h.size ≤ 4000000) (ge : 103 ≤ fuel)
    (frame : CopyFrame r f out len s) (piece : s 8 = n) (offset : s 9 = dist)
    (nonempty : 0 < n) (fits : n ≤ len) (inside : pos%2048+n ≤ 2048)
    (cursor : readLE m 4 (out+8) = pos) (observer : Observer m out h.size visitor ctx)
    (current : readLE m 8 (out+152) = base + pageSlot wordRead (schedule h) (pos/2048)*2048)
    (history : ∀ i < min h.size 131072, storeLE m 4 (out+8) (pos+n) (base+i) =
      Physical.replay (pageSlot wordRead (schedule h)) initial written (pos+n) i)
    (continueAt : ∀ j t ram, 91 ≤ j → CopyFrame r f out (len-n) t → t 9 = dist →
      Protected h f out base start last (storeLE m 4 (out+8) (pos+n)) ram →
      (∀ p, watch p → ram p = storeLE m 4 (out+8) (pos+n) p) →
      next ((execute rv code j (if len = n then 207 else 40) t).drive ram)) :
    VisitThen h f out base start last visitor ctx pos n watch written next
      (execute rv code fuel 194 s) m := by
  unfold VisitThen
  dsimp only
  by_cases due : Visit visitor (pos+n) h.size
  · rw [if_pos due]
    have room : pos+n ≤ h.size := by omega
    obtain ⟨called, stores⟩ := callback (fuel := fuel) frame.output piece (by omega)
      layout.record (observer.target due.1) cursor observer.pointer (observer.sizeField due.1)
      observer.arg current room cap due
    obtain ⟨args, jump, link, arg, page, ptr, count, resumed⟩ :=
      resume_visit called frame piece offset fits (by omega)
    refine ⟨args, jump, link, arg, page, ptr, count, ?_, ?_, ?_⟩
    · rw [stores]
      exact read_store _ _ _ _ (by omega)
    · rw [stores]
      exact visitor_bytes called nonempty inside room due history
    · intro result ram restored intact kept
      rw [stores] at intact kept
      obtain ⟨t, step, saved, distance⟩ := resumed result restored
      rw [step]
      exact continueAt 91 t ram (by decide) saved distance intact kept
  · obtain ⟨j, t, enough, saved, distance, step⟩ := drive_skip layout.record within cap ge
      frame piece offset fits cursor observer.pointer observer.sizeField due
    rw [if_neg due, step]
    exact continueAt j t _ enough saved distance (.refl ..) (fun _ _ => rfl)

end RegScript.RVPagedMatch

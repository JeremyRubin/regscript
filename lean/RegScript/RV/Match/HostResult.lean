import RegScript.RV.Match.Deliver
import RegScript.RV.Match.Wire

namespace RegScript.RVPagedMatch
open RV64 RVSlot Zstd
open ZstdMatch (pagePieces copyPieces)

set_option maxRecDepth 8192
set_option maxHeartbeats 800000

private theorem delivery_bounds (slot : Nat → Nat) (input : Bytes) (dist len : Nat) :
    let kept := if Zstd.guarded (some slot) input dist len then
        completed slot input.size dist (pagePieces input.size dist len)
      else []
    let expected := match wireCopy (some slot) input dist len with
      | some output => memory output
      | none => copyPieces ZstdCopy.copy (memory input) input.size dist kept
    kept.length ≤ 17 ∧ (kept ≠ [] → 0 < dist ∧ dist ≤ input.size) ∧
      ∀ i < input.size+kept.sum,
        copyPieces ZstdCopy.copy (memory input) input.size dist kept i = expected i := by
  dsimp only
  split
  · rename_i good
    have bounds := completed_bounds slot input.size dist len
    have count := (ZstdMatch.scheduled_match (memory input) good.1 good.2.1
      (good.2.2 rfl).2).1
    refine ⟨Nat.le_trans bounds.2 count, fun _ => ⟨good.1, good.2.1⟩, ?_⟩
    split
    · rename_i output wire
      have live : checkPieces slot input.size dist (pagePieces input.size dist len) := by
        apply Classical.byContradiction
        intro bad
        rw [wire_failed slot input _ _ (.inr bad)] at wire
        contradiction
      dsimp only at bounds
      rw [completed_all live] at bounds ⊢
      intro i hi
      exact wire_bytes wire i (Nat.lt_of_lt_of_le hi (Nat.add_le_add_left bounds.1 _))
    · exact fun _ _ => rfl
  · rename_i invalid
    rw [wire_failed slot input _ _ (.inl invalid)]
    simp

/-- The dispatcher needs no copy schedule or page oracle. Starting at
the linked image, it returns the wire status and an ordered snapshot
of every delivered page, including pages no longer resident at exit. -/
theorem drive_host {r : Registers} {host : Host} {f out base start last visitor ctx : Nat}
    {body physical h} {mem initial : RAM} (input : Bytes)
    (ok : admit body physical = some h) (enough : input.size+r 12 ≤ h.size)
    (bounded : r 12 ≤ 16384)
    (layout : Layout r h f out base start last) (arg : r 10 = out)
    (init : RVDestination.Initial mem (schedule h) out base start input.size)
    (pointer : readLE mem 8 (out+176) = last)
    (observe : Observer mem out h.size visitor ctx)
    (valid : host.Valid (r 1) visitor h f out base start last)
    (buffer : ∀ i < min h.size 131072, mem (base+i) =
      Physical.replay (pageSlot wordRead (schedule h)) initial (memory input) input.size i) :
    let slot := pageSlot wordRead (schedule h)
    let kept := if Zstd.guarded (some slot) input (r 11) (r 12) then
        completed slot input.size (r 11) (pagePieces input.size (r 11) (r 12))
      else []
    let answer := wireCopy (some slot) input (r 11) (r 12)
    let stop := if answer.isSome then input.size+r 12 else input.size+kept.sum
    let expected := match answer with
      | some output => memory output
      | none => copyPieces ZstdCopy.copy (memory input) input.size (r 11) kept
    ∃ regs ram, serve host (r 1) visitor 222 ((linked emitPagedMatchBytes 120 r).drive mem) =
        some (regs, ram, (reported visitor h.size input.size stop).map
          (pageData ctx h.size expected)) ∧
      regs 10 = (if answer.isSome then 1 else 0) ∧ Preserved r regs ∧
      readLE ram 4 (out+8) = stop ∧
      TableEffect h last input.size (r 11) (if answer.isSome then r 12 else kept.sum) mem ram ∧
      (∀ i < min h.size 131072, ram (base+i) = Physical.replay slot initial expected stop i) ∧
      ∀ output, answer = some output →
        output.size = stop ∧ RVDestination.Initial ram (schedule h) out base start stop ∧
        readLE ram 8 (out+176) = last ∧ Observer ram out h.size visitor ctx ∧
        Respects h f out base last host.keeps mem ram := by
  intro slot kept answer stop expected
  obtain ⟨timing, pieces⟩ := drive_wire input host.keeps ok enough bounded layout arg init pointer observe buffer
  obtain ⟨count, backed, same⟩ := delivery_bounds slot input (r 11) (r 12)
  have budget : 13*kept.length+1 ≤ 222 := by
    change kept.length ≤ 17 at count
    omega
  have dispatch := pieces.deliver (expected := expected) valid (by
    intro t m post
    have ret := post.1
    cases t <;> try exact False.elim ret
    exact ⟨_, congrArg (fun target => Trace.tail target _) ret.1⟩) backed same budget
  obtain ⟨regs, ram, ran, returned, cursor, table, result⟩ := dispatch
  rw [drive_stable, timing] at ran
  refine ⟨regs, ram, ran, returned.2.1, returned.2.2, cursor, table, ?_⟩
  change (match answer with
    | some output =>
      output.size = stop ∧ RVDestination.Initial ram (schedule h) out base start stop ∧
      readLE ram 8 (out+176) = last ∧ Observer ram out h.size visitor ctx ∧
      Respects h f out base last host.keeps mem ram ∧
      ∀ i < min h.size 131072, ram (base+i) =
        Physical.replay slot initial (memory output) output.size i
    | none =>
      ∀ i < min h.size 131072, ram (base+i) =
        Physical.replay slot initial
          (copyPieces ZstdCopy.copy (memory input) input.size (r 11) kept) stop i) at result
  cases wire : answer with
  | none =>
    rw [wire] at result
    refine ⟨?_, by simp⟩
    unfold expected
    rw [wire]
    exact result
  | some output =>
    rw [wire] at result
    obtain ⟨size, initialized, ptr, obs, safe, history⟩ := result
    refine ⟨?_, ?_⟩
    · unfold expected
      rw [wire, ← size]
      exact history
    · intro other equal
      cases equal
      exact ⟨size, initialized, ptr, obs, safe⟩

end RegScript.RVPagedMatch

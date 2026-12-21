import RegScript.RV.Match.HostResult
import RegScript.RV.Match.Stream
import RegScript.ZstdNativeOutput

namespace RegScript.RVPagedMatch
open RV64 RVSlot Zstd

set_option maxRecDepth 8192
set_option maxHeartbeats 800000

/-- State shared by successive requests on the same output object. -/
structure OutputState (h : Prefix) (out base start last visitor ctx : Nat)
    (initial : RAM) (bytes : Bytes) (mem : RAM) : Prop where
  record : RVDestination.Initial mem (schedule h) out base start bytes.size
  pointer : readLE mem 8 (out+176) = last
  observe : Observer mem out h.size visitor ctx
  buffer : ∀ i < min h.size 131072, mem (base+i) =
    Physical.replay (Native.slotAt (schedule h)) initial (memory bytes) bytes.size i

/-- A linked match implements the copy operation used by the native
sequence model. Success restores the invariant for the next request.
The observed prefix grows by exactly the bytes delivered to the host. -/
theorem drive_native {r : Registers} {host : Host} {f out base start last visitor ctx : Nat}
    {body physical h} {mem initial : RAM} {input : Bytes}
    (ok : admit body physical = some h) (enough : input.size+r 12 ≤ h.size)
    (bounded : r 12 ≤ 16384)
    (layout : Layout r h f out base start last) (arg : r 10 = out)
    (valid : host.Valid (r 1) visitor h f out base start last)
    (before : OutputState h out base start last visitor ctx initial input mem) :
    let slot := Native.slotAt (schedule h)
    let answer := Native.ownerCopy (some slot) input (r 11) (r 12)
    ∃ regs ram pages, serve host (r 1) visitor 222 ((linked emitPagedMatchBytes 120 r).drive mem) =
        some (regs, ram, pages) ∧
      regs 10 = (if answer.isSome then 1 else 0) ∧ Preserved r regs ∧
      ∀ output, answer = some output →
        output.size = input.size+r 12 ∧
        OutputState h out base start last visitor ctx initial output ram ∧
        TableEffect h last input.size (r 11) (r 12) mem ram ∧
        Respects h f out base last host.keeps mem ram ∧
        (visitor ≠ 0 → Physical.observed slot initial (memory input) (frontier h.size input.size) ++
          pages.flatMap Delivery.bytes =
          Physical.observed slot initial (memory output) (frontier h.size output.size)) := by
  have history := before.buffer
  rw [Native.slotAt_eq] at history
  obtain ⟨regs, ram, ran, status, preserved, _, table, replay, success⟩ :=
    drive_host input ok enough bounded layout arg before.record before.pointer
      before.observe valid history
  dsimp only
  rw [Native.ownerCopy_eq, bulkCopy_eq, Native.slotAt_eq]
  refine ⟨regs, ram, _, ran, status, preserved, ?_⟩
  intro output wire
  obtain ⟨size, record, pointer, observer, safe⟩ := success output wire
  rw [wire] at size record table replay
  simp only [Option.isSome_some, if_true] at size record table replay
  refine ⟨size, ⟨?_, pointer, observer, ?_⟩, table, safe, ?_⟩
  · rw [size]
    exact record
  · rw [Native.slotAt_eq, size]
    exact replay
  · intro enabled
    rw [wire]
    simp only [Option.isSome_some, if_true]
    rw [← size]
    exact stream_append _ _ _ _ enabled (by omega) (by omega) (wire_prefix wire)

end RegScript.RVPagedMatch

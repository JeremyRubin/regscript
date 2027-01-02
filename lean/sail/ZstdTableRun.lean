import ZstdTableSymbol
import ZstdTableVerifier
import ZstdSequenceRun

/-! Compose the actual first table call with compressed_block. A valid
  literal-length symbol writes the table and reaches the offset table
  setup. Empty input and rejected symbols unwind the entire block. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block

open Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def symbolPtr (w : Registers) (m : RAM) := w 11+modeIndex w m+1
def symbolLeft (w : Registers) (m : RAM) := w 12-modeIndex w m-1
def llSymbol (w : Registers) (m : RAM) := readLE m 1 (symbolPtr w m)
def consumedLL (w t : Registers) (m : RAM) :=
  Table.taken t (tableRAM w m) (symbolPtr w m) (symbolLeft w m)
def installedLL (w t : Registers) (m : RAM) :=
  Table.installed t (consumedLL w t m) (llSymbol w m)

variable {domain : Nat → Prop} {s : Cpu} {w t : Registers} {m : RAM} {fuel pc : Nat}

theorem FirstTable.cursor (call : FirstTable w m t ZstdPC.block) (h : Input domain w)
    (present : modeIndex w m < w 12) (mode : modeByte w m/64 = 1) :
    Table.Cursor domain t (tableRAM w m) (symbolPtr w m) (symbolLeft w m) := by
  have := h.top
  have := h.fits 2
  obtain ⟨ptr, size⟩ := tableRAM.input h present
  refine ⟨by rw [call.ll]; decide, call.mode.trans mode, ?_, ?_, ?_, ?_⟩
  · rw [call.data]; omega
  · rw [call.data]
    exact fun i lo hi => h.mapped i (by omega) (by omega)
  · rw [call.data]; exact ptr
  rw [call.data]; exact size

theorem zstdFirstMissing (hit : Link.AtPC text domain s fuel ZstdPC.table t (tableRAM w m))
    (input : Input domain w) (link : w 1 = address pc) (call : FirstTable w m t ZstdPC.block)
    (mode : modeByte w m/64 = 1) (empty : w 12 = modeIndex w m+1) :
    Rejected domain s fuel pc w m := by
  have cursor := call.cursor input (by omega) mode
  rw [show symbolLeft w m = 0 by unfold symbolLeft; omega] at cursor
  obtain ⟨u, kept, result, done⟩ := zstd_sequence_table.missingSymbol verifier_image
    hit cursor call.link
  have fail := zstdBlockAfterFirstTable input link call kept (fun _ _ _ => rfl) done
  rw [if_pos result] at fail
  obtain ⟨r, same, status, returned⟩ := fail
  have full := returned.weaken 48
  rw [show 48+(fuel+10+18) = fuel+76 by omega] at full
  exact ⟨_, _, same, status, (tableRAM.scratch w m).outside input.space, full⟩

private theorem inputSymbol (call : FirstTable w m t ZstdPC.block) (h : Input domain w)
    (mode : modeByte w m/64 = 1) (more : modeIndex w m+1 < w 12)
    (rom : Link.Rodata domain dataAddress rodata m)
    (away : 0x1cd74 ≤ sp w ∨ w 2 ≤ 0x1cd70) :
    Table.SymbolInput domain t (tableRAM w m) (symbolPtr w m) (symbolLeft w m) ∧
      readLE (tableRAM w m) 1 (symbolPtr w m) = llSymbol w m := by
  have := h.top
  have := h.range
  have := h.apart
  have ptr : symbolPtr w m = w 11+modeIndex w m+1 := rfl
  have sep : symbolPtr w m < sp w ∨ w 2 ≤ symbolPtr w m := by omega
  have hold (i : Nat) (outside : i < sp w ∨ w 2 ≤ i) :=
    (tableRAM.scratch w m).outside h.space i outside
  refine ⟨⟨call.cursor h (by omega) mode, ?_, by omega, by omega, ?_, ?_, ?_, ?_⟩, ?_⟩
  · unfold symbolLeft; omega
  · exact fun i lo hi => h.source i (by omega) (by omega)
  · rw [call.data]; omega
  · rw [call.ll]
    have constants := Table.Constants.release (i := 0) rom (by decide)
    refine ⟨constants.symbols.1, (read_same _ _ ?_).trans constants.symbols.2⟩
    exact fun i lo hi => hold i (by omega)
  · rw [call.ll, call.data]; omega
  exact read_same _ _ (fun i lo hi => hold i (by omega))

theorem zstdFirstSymbol (hit : Link.AtPC text domain s fuel ZstdPC.table t (tableRAM w m))
    (input : Input domain w) (link : w 1 = address pc) (call : FirstTable w m t ZstdPC.block)
    (mode : modeByte w m/64 = 1) (more : modeIndex w m+1 < w 12)
    (rom : Link.Rodata domain dataAddress rodata m)
    (away : 0x1cd74 ≤ sp w ∨ w 2 ≤ 0x1cd70) (above : w 2 ≤ w 10)
    (frame : w 10+16 ≤ 2^64) (work : w 2 ≤ readLE m 8 (w 10))
    (fits : readLE m 8 (w 10)+4 ≤ 2^64) :
    if llSymbol w m < 36 then
      ∃ u, Preserved t u ∧ u 10 = 1 ∧
        Link.AtPC text domain s (fuel+28) (ZstdPC.block+166) u (installedLL w t m)
    else ∃ r, Preserved w r ∧ r 10 = 0 ∧
      Link.AtPC text domain s (fuel+45) pc r (consumedLL w t m) := by
  obtain ⟨symbol, value⟩ := inputSymbol call input mode more rom away
  have target : Table.Target t := by
    constructor
    · rw [call.table]; exact fits
    rw [Table.logAddress, call.state, call.ll]; exact frame
  obtain ⟨u, saved, status, returned⟩ :=
    zstd_sequence_table.singleTable verifier_image hit call.link symbol target
  rw [value, call.ll, show Table.alphabet 0 = 36 from rfl] at status returned
  have keep (i : Nat) (lo : sp w+744 ≤ i) : consumedLL w t m i = tableRAM w m i := by
    exact Table.taken.keep (by rw [call.data]; omega)
  split
  · rename_i valid
    rw [decide_eq_true valid] at status
    change u 10 = 1 at status
    rw [if_pos valid] at returned
    have hold (i : Nat) (lo : sp w+744 ≤ i) (hi : i < w 2) :
        installedLL w t m i = tableRAM w m i := by
      unfold installedLL Table.installed
      rw [Table.logAddress, call.state, call.ll, call.table]
      repeat rw [store_outside _ _ _ _ _ (by omega)]
      exact keep i lo
    have next := zstdBlockAfterFirstTable input link call saved hold returned
    rw [if_neg (by omega)] at next
    exact ⟨u, saved, status, next⟩
  rename_i invalid
  rw [decide_eq_false invalid] at status
  change u 10 = 0 at status
  rw [if_neg invalid] at returned
  have fail := zstdBlockAfterFirstTable input link call saved (fun i lo _ => keep i lo) returned
  rw [if_pos status] at fail
  exact fail

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block

import WalkLoopEnter
import WalkPreflight

/-! Project the new REPEAT slot and the narrowed reader from the
  linked stores. The prior frames occupy the lower indices. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {domain : Nat → Prop} {v : Registers} {pc p len start n j pos fuel : Nat}
  {m a : RAM} {text : List Nat} {x : Prefix} {ord : UInt8} {bs : List UInt8}

def Prefix.saved (x : Prefix) (v : Registers) (len : Nat) (ord : UInt8) : Native.Execute.Saved :=
  ⟨len, x.stop len, ord.toNat, x.width.toNat, x.visits v⟩

theorem Slot.keep {f : Native.Execute.Saved} (h : Slot v n m f)
    (same : ∀ i, v 12+12*n+24 ≤ i → i < v 12+12*n+36 → a i = m i) :
    Slot v n a f := by
  refine ⟨⟨(read_same _ _ ?_).trans h.range.size, (read_same _ _ ?_).trans h.range.resume⟩,
    (read_same _ _ ?_).trans h.outer, (read_same _ _ ?_).trans h.width,
    (read_same _ _ ?_).trans h.count⟩
  all_goals exact fun i lo hi => same i (by omega) (by omega)

theorem saveLoop.slot (fits : len < 2^32) (stop : x.stop len ≤ len) :
    Slot v n (saveLoop v len n x ord m) (x.saved v len ord) := by
  have := x.visits_bound v
  dsimp only [saveLoop]
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [read_disjoint _ _ _ _ _ _ (by omega), read_disjoint _ _ _ _ _ _ (by omega),
      read_disjoint _ _ _ _ _ _ (by omega), read_disjoint _ _ _ _ _ _ (by omega)]
    exact read_store _ _ _ _ fits
  · rw [read_disjoint _ _ _ _ _ _ (by omega), read_disjoint _ _ _ _ _ _ (by omega),
      read_disjoint _ _ _ _ _ _ (by omega)]
    exact read_store _ _ _ _ (Nat.lt_of_le_of_lt stop fits)
  · rw [read_disjoint _ _ _ _ _ _ (by omega), read_disjoint _ _ _ _ _ _ (by omega)]
    exact read_store _ _ _ _ ord.toNat_lt
  · rw [read_disjoint _ _ _ _ _ _ (by omega)]
    exact read_store _ _ _ _ x.width.toNat_lt
  exact read_store _ _ _ _ (show x.visits v < 256^2 by omega)

theorem loopPushRAM.frames (machine : Ordinals v) (small : n < 36) (limited : j < 4)
    (i : Nat) (lo : v 12+24 ≤ i) (hi : i < v 12+12*n+36) :
    loopPushRAM v len n j x ord m i = saveLoop v len n x ord m i := by
  have := machine.state
  rw [loopPushRAM, narrow.outside i (by omega) (by omega), activateLoop.outside i (by omega) (by omega)]

theorem loopPushRAM.slot (machine : Ordinals v) (small : n < 36) (limited : j < 4)
    (fits : len < 2^32) (stop : x.stop len ≤ len) :
    Slot v n (loopPushRAM v len n j x ord m) (x.saved v len ord) :=
  (saveLoop.slot fits stop).keep fun i lo hi =>
    loopPushRAM.frames machine small limited i (by omega) hi

theorem loopPushRAM.lower (machine : Ordinals v) (small : n < 36) (limited : j < 4)
    (i : Nat) (lo : v 12+24 ≤ i) (hi : i < v 12+24+12*n) :
    loopPushRAM v len n j x ord m i = m i := by
  rw [loopPushRAM.frames machine small limited i lo (by omega), saveLoop.outside i (by omega)]

structure Bounds (v : Registers) (m : RAM) (pos len n j : Nat) : Prop where
  cursor : readLE m 8 (v 12+16) = pos
  limit : readLE m 8 (v 12+8) = len
  depth : readLE m 4 (v 12+460) = n
  loops : readLE m 4 (v 12+464) = j

theorem loopPushRAM.bounds (machine : Ordinals v) (small : n < 36) (limited : j < 4)
    (fits : len < 2^32) (stop : x.stop len ≤ len) (cursor : readLE m 8 (v 12+16) = pos) :
    Bounds v (loopPushRAM v len n j x ord m) pos (x.stop len) (n+1) (j+1) := by
  have := machine.state
  constructor
  · refine (read_same _ _ ?_).trans cursor
    intro i lo hi
    rw [loopPushRAM, narrow.outside i (by omega) (by omega),
      activateLoop.outside i (by omega) (by omega), saveLoop.outside i (by omega)]
  · dsimp only [loopPushRAM, narrow]
    rw [read_disjoint _ _ _ _ _ _ (by omega), read_disjoint _ _ _ _ _ _ (by omega)]
    exact read_store _ _ _ _ (show x.stop len < 256^8 by omega)
  · dsimp only [loopPushRAM, narrow]
    rw [read_disjoint _ _ _ _ _ _ (by omega)]
    exact read_store _ _ _ _ (show n+1 < 256^4 by omega)
  exact read_store _ _ _ _ (show j+1 < 256^4 by omega)

theorem readLoop.some (ok : readLoop bs = some x) :
    bs = x.last :: x.width :: x.rest ∧ x.width.toNat ≤ x.rest.length := by
  match bs with
  | [] | [_] => contradiction
  | last::width::rest =>
    rw [readLoop] at ok
    split at ok
    · cases ok
      exact ⟨rfl, by assumption⟩
    contradiction

theorem loopRAM.outside (h : Caller domain v pc p len) (stack : Stack domain v)
    (i : Nat) (lo : v 12+24 ≤ i) (hi : i < v 12+472) : loopRAM v len bs m i = m i := by
  have := h.top
  have := stack.apart
  rw [loopRAM, localByte.outside i (by omega) (by omega), localByte.outside i (by omega) (by omega)]

theorem consumed.outside {b : UInt8} (h : Caller domain v pc p len) (stack : Stack domain v)
    (i : Nat) (lo : v 12+24 ≤ i) (hi : i < v 12+472) : consumed v len b bs m i = m i := by
  rw [consumed, OperandReader.advance, store_outside _ _ _ _ _ (by omega)]
  exact stack.initial h i (by omega) hi

theorem Caller.afterHeader {b : UInt8} (h : Caller domain v pc p len)
    (input : OperandReader (v 12) p len m (b::bs)) :
    OperandReader (v 12) p len (consumed v len b bs m) bs :=
  (h.keep input).skip (k := 1) (by simp)

theorem Caller.afterPrefix (h : Caller domain v pc p len)
    (input : OperandReader (v 12) p len m bs) (ok : readLoop bs = some x) :
    OperandReader (v 12) p len (loopRAM v len bs m) x.rest := by
  rw [(readLoop.some ok).1] at input ⊢
  exact h.afterByte (by decide : 40 < 72) (h.afterByte (by decide : 56 < 72) input)

open Native.Scan

structure ScanStack (v : Registers) (m : RAM) (fs : List Native.Scan.Saved) : Prop where
  depth : readLE m 4 (v 12+460) = fs.length
  loops : readLE m 4 (v 12+464) = Native.Scan.loops fs
  frames : Scanning v m fs

variable {fs : List Native.Scan.Saved}

theorem ScanStack.keep (fields : ScanStack v m fs) (small : fs.length ≤ 36)
    (same : ∀ i, v 12+24 ≤ i → i < v 12+472 → a i = m i) : ScanStack v a fs := by
  refine ⟨(read_same _ _ ?_).trans fields.depth, (read_same _ _ ?_).trans fields.loops,
    fields.frames.keep ?_⟩
  all_goals exact fun i lo hi => same i (by omega) (by omega)

def Prefix.nextScan (x : Prefix) (len : Nat) (fs : List Native.Scan.Saved) : Native.Scan.State :=
  ⟨len-x.rest.length, x.stop len, ⟨true, x.stop len, len⟩ :: fs⟩

theorem ScanStack.enter (fields : ScanStack v m fs) (scan : v 11 ≠ 0)
    (machine : Ordinals v) (small : fs.length < 36) (limited : Native.Scan.loops fs < 4)
    (fits : len < 2^32) (stop : x.stop len ≤ len)
    (cursor : readLE m 8 (v 12+16) = len-x.rest.length) :
    ScanState v (loopPushRAM v len fs.length (Native.Scan.loops fs) x ord m) (x.nextScan len fs) := by
  have bounds := loopPushRAM.bounds (ord := ord) machine small limited fits stop cursor
  have slot := loopPushRAM.slot (m := m) (ord := ord) machine small limited fits stop
  refine ⟨bounds.cursor, bounds.limit, bounds.depth, ?_, slot.range, ?_,
    fields.frames.keep (loopPushRAM.lower machine small limited)⟩
  · simpa [Prefix.nextScan, Native.Scan.loops] using bounds.loops
  · exact slot.count.trans (show x.visits v = 1 from if_pos scan)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch

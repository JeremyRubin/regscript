import WalkLoopMemory
import RegScript.ReleaseRangeWalk
import RegScript.Extensions.Instructions

/-! From rs_walk_step entry through the caller return for REPEAT. Compare the new range and continuation stack to preflight. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Native.Scan

def repeatScan (len : Nat) (fs : List Saved) (bs : List UInt8) :
    Wire.PreflightResult ⊕ State :=
  if 4 ≤ loops fs then .inl .malformed else
    match readLoop bs with
    | none => .inl .malformed
    | some x => .inr (x.nextScan len fs)

def ScanReply (text : List Nat) (domain : Nat → Prop) (s : Cpu) (v : Registers)
    (pc : Nat) (m : RAM) : Wire.PreflightResult ⊕ State → Prop
  | .inl .malformed => ∃ a, Invalid text domain s v pc a ∧ ScanChanges v a m
  | .inr next => Advances text domain s v pc m next
  | _ => False

variable {domain : Nat → Prop} {v : Registers} {pc p len start reader addr d pos : Nat}
  {m : RAM} {text bytes : List Nat} {s : Cpu} {bs wire : List UInt8} {fs : List Saved}

theorem ScanReply.before {a : RAM} {result : Wire.PreflightResult ⊕ State}
    (prior : ScanChanges v a m) (done : ScanReply text domain s v pc a result) :
    ScanReply text domain s v pc m result := by
  cases result with
  | inl status =>
    cases status <;> try contradiction
    obtain ⟨z, out, same⟩ := done
    exact ⟨z, out, same.trans prior⟩
  | inr next =>
    obtain ⟨z, out, state, same⟩ := done
    exact ⟨z, out, state, same.trans prior⟩

private theorem loop_changes (h : Caller domain v pc p len) :
    ScanChanges v (loopRAM v len bs m) m := by
  have := h.top
  have := h.room
  intro i sp range _
  rw [loopRAM, localByte.outside i (by omega) (by omega),
    localByte.outside i (by omega) (by omega)]

private theorem loop_store_changes {n j : Nat} {x : Prefix} {ord : UInt8}
    (scan : v 11 ≠ 0) (small : n < 36) :
    ScanChanges v (loopPushRAM v len n j x ord m) m := by
  intro i _ range count
  rw [loopPushRAM, narrow.outside i (by omega) count, activateLoop, if_pos scan,
    saveLoop.outside i (by omega)]

private theorem LoopStep.validBody (code : LoopStep text start reader)
    (caller : Caller domain v pc p len) (stack : Stack domain v) (machine : Ordinals v)
    (mapped : Mapped domain 1 (v 10+64)) (scan : v 11 ≠ 0)
    (small : fs.length < 36) (limited : loops fs < 4) (fits : len < 2^32)
    (state : ScanStack v m fs) (input : OperandReader (v 12) p len m bs)
    (result : ParsedLoop text domain s start pc p len v bs m) :
    ScanReply text domain s v pc m (repeatScan len fs bs) := by
  rw [repeatScan, if_neg (by omega)]
  unfold ParsedLoop at result
  cases parsed : readLoop bs with
  | none =>
    rw [parsed] at result
    exact ⟨_, result, loop_changes caller⟩
  | some x =>
    rw [parsed] at result
    obtain ⟨_, u, body, hit⟩ := result
    have accepted := code.fee.scan code.leaf.toImage hit body scan (caller.fits 11) (caller.fits 10)
    have after : ScanStack v (loopRAM v len bs m) fs :=
      state.keep (by omega) (loopRAM.outside caller stack)
    let ord := loopRAM v len bs m (v 10+64)
    have outer : readLE (loopRAM v len bs m) 1 (v 10+64) = ord.toNat := by
      rw [readLE, readLE, Nat.mul_zero, Nat.add_zero]
    have ret := code.enter accepted caller stack machine small limited fits
      after.depth after.loops mapped outer
    exact ⟨_, ret, after.enter scan machine small limited fits body.stop
      (caller.afterPrefix input parsed).pos,
      (loop_store_changes scan small).trans (loop_changes caller)⟩

theorem LoopStep.scan (code : LoopStep text start reader) (headers : Headers text bytes addr start)
    (entry : Ready s v (ptr start)) (ram : Covers s m domain)
    (caller : Caller domain v pc p len) (stack : Stack domain v) (machine : Ordinals v)
    (input : OperandReader (v 12) p len m (0x50::bs)) (scan : v 11 ≠ 0)
    (table : Link.Rodata domain addr bytes m ∧ Protected v)
    (mapped : Mapped domain 1 (v 10+64)) (fits : len < 2^32)
    (state : ScanState v m ⟨pos, len, fs⟩) (branches : ifs fs ≤ 32) (limit : loops fs ≤ 4) :
    ScanReply text domain s v pc m (repeatScan len fs bs) := by
  have depth := count_depth fs
  have before : ScanStack v m fs := ⟨state.depth, state.loops, state.frames⟩
  have live : ScanStack v (consumed v len 0x50 bs m) fs :=
    before.keep (by omega) (consumed.outside caller stack)
  have step := headers.scan entry ram caller input scan repeat_pending table
  have r := caller.afterHeader input
  have read := code.read step caller stack live.loops r
  by_cases full : 4 ≤ loops fs
  · rw [if_pos full] at read
    rw [repeatScan, if_pos full]
    exact ⟨_, read, ScanChanges.consumed caller⟩
  rw [if_neg full] at read
  apply ScanReply.before (ScanChanges.consumed (b := 0x50) (bs := bs) caller)
  exact code.validBody caller stack machine mapped scan (by omega) (by omega) fits live r read

theorem release_repeat (dir : ReleaseControl.Directory) (current : Option Nat) (depth : Nat)
    (bs : List UInt8) :
    ReleaseRange.physical Extensions.reader dir current depth 0x50 bs = Wire.frame 0x50 bs := by
  rw [ReleaseRange.physical, show Extensions.reader dir current depth 0x50 bs =
      ReleaseControl.frame dir current depth 0x50 bs from rfl, readLoop_release, readLoop_wire]
  cases readLoop bs <;> rfl

theorem repeat_step (grammar : Grammar)
    (read : grammar.read (loops fs) 0x50 bs = Wire.frame 0x50 bs)
    (wireAt : Native.rangeBytes wire pos len = 0x50 :: bs)
    (remaining : (0x50 :: bs : List UInt8).length ≤ len)
    (cursor : len-(0x50 :: bs : List UInt8).length = pos) :
    grammar.step wire ⟨pos, len, fs⟩ = repeatScan len fs bs := by
  simp only [List.length_cons] at remaining cursor
  have active : pos ≠ len := by omega
  simp only [Grammar.step, active, ↓reduceIte, wireAt, read, readLoop_wire, repeatScan]
  cases ok : readLoop bs with
  | none => simp
  | some x =>
    obtain ⟨eq, fits⟩ := readLoop.some ok
    rw [eq, List.length_cons, List.length_cons] at cursor remaining
    have start : pos+3 = len-x.rest.length := by omega
    simp only [Option.map_some, Prefix.frame, List.length_take, Nat.min_eq_left fits, start,
      Prefix.nextScan, Prefix.stop]

/-- The release scanner uses ReleaseRange.physical as its grammar's
reader. Only its behavior on this header is needed at this step. -/
theorem LoopStep.preflight (code : LoopStep text start reader)
    (headers : Headers text bytes addr start) (entry : Ready s v (ptr start))
    (ram : Covers s m domain) (caller : Caller domain v pc p len)
    (stack : Stack domain v) (machine : Ordinals v)
    (input : OperandReader (v 12) p len m (0x50::bs)) (scan : v 11 ≠ 0)
    (table : Link.Rodata domain addr bytes m ∧ Protected v)
    (mapped : Mapped domain 1 (v 10+64)) (fits : len < 2^32)
    (state : ScanState v m ⟨pos, len, fs⟩) (ok : Valid wire.length ⟨pos, len, fs⟩)
    (wireAt : Native.rangeBytes wire pos len = 0x50 :: bs)
    (grammar : Grammar) (dir : ReleaseControl.Directory) (current : Option Nat)
    (packed : grammar.read = ReleaseRange.physical Extensions.reader dir current) :
    let result := grammar.step wire ⟨pos, len, fs⟩
    ScanReply text domain s v pc m result ∧
      ∀ next, result = .inr next → Valid wire.length next := by
  have cursor : len-(0x50 :: bs : List UInt8).length = pos := input.pos.symm.trans state.cursor
  have done := code.scan headers entry ram caller stack machine input scan
    table mapped fits state ok.2.2.1 ok.2.2.2
  dsimp only
  have read : grammar.read (loops fs) 0x50 bs = Wire.frame 0x50 bs := by
    rw [packed, release_repeat]
  refine ⟨?_, fun _ eq => grammar.valid_next ok eq⟩
  rw [repeat_step grammar read wireAt input.remaining cursor]
  exact done

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch

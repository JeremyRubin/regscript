import BatchHeader

/-! The range check in rs_walk_step, argument shuffle, linked call
and conversion of COMPLETE to WALK_MORE. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def range (op : Alu) (w : Registers) :=
  let t := put w 10 (op.plus (w 15) (2^64-92))
  put (put t 11 (op.mask (t 10) 255)) 10 (op.plus 0 2)

def args (op : Alu) (w : Registers) :=
  let t := put (put w 10 (op.plus (w 19) 0)) 11 (op.plus (w 12) 0)
  let t := put (put t 12 (op.plus (w 15) 0)) 13 (op.plus (w 8) 0)
  put t 14 (op.plus 0 0)

def callee (start : Nat) (w : Registers) :=
  put (args rv (range rv w)) 1 (address (start+333))

structure Branch (code : List Insn) (start : Nat) (l : Site) : Prop where
  guard : ∀ op w, runSegment code op 4 (start+322) w =
    let t := range op w
    if t 10 < t 11 then .tail (address (start+397)) t else .tail (address (start+326)) t
  setup : ∀ op w, runSegment code op 7 (start+326) w =
    runSegment code op 2 (start+331) (args op w)
  target : Replay.callTarget code (start+331) = some (address (l.start-36))
  result : ∀ op w, runSegment code op 3 (start+333) w =
    let t := put w 11 (op.plus 0 1)
    if w 10 = t 11 then .tail (address (start+169)) t else .tail (address (start+156)) t
  stop : ∀ op w, runSegment code op 1 (start+156) w = .tail (address (start+170)) w
  complete : ∀ op w, runSegment code op 1 (start+169) w =
    .tail (address (start+170)) (put w 10 (op.plus 0 3))

def stepStatus (status : Nat) := if status = 1 then 3 else status

variable {text : List Nat} {domain : Nat → Prop} {s : Cpu} {l : Site} {start fuel : Nat}
  {w t : Registers} {m : RAM} {header : UInt8}

/-- Subtraction wraps below 0x5c. Only the three packed call
headers fall through this unsigned range check. -/
theorem in_range (w : Registers) (b : UInt8) (hdr : w 15 = b.toNat) :
    ¬ (range rv w) 10 < (range rv w) 11 ↔ b = 0x5c ∨ b = 0x5d ∨ b = 0x5e := by
  have values (op : Alu) : range op w 10 = op.plus 0 2 ∧
      range op w 11 = op.mask (op.plus (w 15) (2^64-92)) 255 := ⟨rfl, rfl⟩
  rw [(values rv).1, (values rv).2, hdr]
  exact (show ∀ c : Fin 256, ¬ rv.plus 0 2 < rv.mask (rv.plus c.val (2^64-92)) 255 ↔
    UInt8.ofFin c = 0x5c ∨ UInt8.ofFin c = 0x5d ∨ UInt8.ofFin c = 0x5e by decide +kernel) b.toFin

theorem Branch.call (code : Branch (loadLinked text 0) start l) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+322) w m)
    (hdr : w 15 = header.toNat) (kind : header = 0x5c ∨ header = 0x5d ∨ header = 0x5e) :
    Link.AtPC text domain s (fuel+11) (l.start-36) (callee start w) m := by
  have guard := code.guard rv w
  dsimp only at guard
  rw [if_neg ((in_range w header hdr).mpr kind)] at guard
  have enter := hit.then_tail image (by decide) guard
  have setup := code.setup rv (range rv w)
  rw [Replay.direct_call code.target] at setup
  exact enter.then_tail image (by decide) setup

theorem callee_kept (w : Registers) (start : Nat) : Restores w (callee start w) := by
  intro i other quiet
  have a : i ≠ 10 := by rintro rfl; contradiction
  have b : i ≠ 11 := by rintro rfl; contradiction
  have c : i ≠ 12 := by rintro rfl; contradiction
  have d : i ≠ 13 := by rintro rfl; contradiction
  have e : i ≠ 14 := by rintro rfl; contradiction
  simp [callee, args, range, put, a, b, c, d, e, other]

theorem Branch.resume (code : Branch (loadLinked text 0) start l) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+333) t m)
    (abi : Preserved (callee start w) t) :
    ∃ u, Restores w u ∧ u 10 = stepStatus (t 10) ∧
      Link.AtPC text domain s (fuel+4) (start+170) u m := by
  have keep : Restores w (put t 11 1) := by
    intro i other quiet
    have ne : i ≠ 11 := by rintro rfl; contradiction
    exact (show put t 11 1 i = t i from if_neg ne).trans
      ((abi i quiet).trans (callee_kept w start i other quiet))
  have step := code.result rv t
  dsimp only at step
  rw [show put t 11 (rv.plus 0 1) 11 = 1 from rfl] at step
  unfold stepStatus
  split
  · rename_i complete
    rw [if_pos complete] at step
    have resume := hit.then_tail image (by decide) step
    refine ⟨put (put t 11 1) 10 3, ?_, rfl,
      resume.then_tail image (by decide) (code.complete rv _)⟩
    intro i other quiet
    have ne : i ≠ 10 := by rintro rfl; contradiction
    exact (show put (put t 11 1) 10 3 i = put t 11 1 i from if_neg ne).trans (keep i other quiet)
  · rename_i stop
    rw [if_neg stop] at step
    have last := hit.then_tail image (by decide) step
    exact ⟨_, keep, rfl, last.then_tail image (by decide) (code.stop rv _)⟩

/-- Start at the unsigned range check, before any call arguments
have been moved. Finish at the rs_walk_step restore sequence. -/
theorem Branch.scan (code : Branch (loadLinked text 0) start l) (image : Link.Image text)
    (headers : Batch.HeaderScan text l)
    {d p table origin loops : Nat} {memory : ReleaseControl.Bytes} {r : CSource.Reader}
    {dir : ReleaseControl.Directory} {current : Option Nat}
    (hit : Link.AtPC text domain s fuel (start+322) w m)
    (hdr : w 15 = header.toNat) (scan : w 8 = 1)
    (kind : header = 0x5c ∨ header = 0x5d ∨ header = 0x5e)
    (h : Batch.Call domain (callee start w) m d (start+333)) (live : r.Live memory (2^64-1))
    (input : Batch.Operands domain (callee start w) d p r.len m (r.unread memory))
    (restore : header = 0x5e → Batch.GuardReads domain (callee start w) m d ∧
      (current = none → Batch.callCount m d = 0))
    (loaded : Batch.Loaded domain (callee start w) m d p table origin dir current)
    (bindings : Batch.Bindings domain (callee start w) d dir.cursorBanks.length m) :
    let frame := ReleaseControl.frame dir current loops header (r.unread memory)
    let status := Batch.frameStatus frame
    ∃ cost u a, Restores w u ∧ u 10 = stepStatus status ∧
      Link.AtPC text domain s (fuel+11+cost+4) (start+170) u a ∧
      Batch.Outside (callee start w) a m ∧
      ∀ rest, Batch.frameTail frame = some rest →
        Verifier.OperandReader (callee start w 11) p r.len a rest := by
  have arg : callee start w 12 = header.toNat := by
    change rv.plus (w 15) 0 = _
    rw [hdr]
    exact Nat.mod_eq_of_lt (by have := header.toNat_lt; omega)
  have mode : callee start w 13 = 1 := by
    change rv.plus (w 8) 0 = _
    rw [scan]
    rfl
  obtain ⟨t, setup, entry, covered⟩ := code.call image hit hdr kind
  obtain ⟨cost, z, a, abi, status, ⟨cpu, steps, done⟩, outside, suffix⟩ :=
    headers (loops := loops) entry covered h live input arg mode rfl kind restore loaded bindings
  have back : Link.AtPC text domain s (fuel+11+cost) (start+333) z a :=
    ⟨cpu, setup.append steps, done⟩
  obtain ⟨u, kept, value, finished⟩ := code.resume image back abi
  exact ⟨cost, u, a, kept, value.trans (congrArg stepStatus status), finished, outside, suffix⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch

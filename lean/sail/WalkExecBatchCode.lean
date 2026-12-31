import WalkExecUnwind

/-! The continuation call to rs_batch_visit is distinct from a BATCH
  header. It passes more=true and branches on COMPLETE directly. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Preflight

open Native.Scan CSource.ReleaseScan

open CSource.Charge

variable {domain : Nat → Prop} {v w t r u caller : Registers} {s : Cpu} {m a z : RAM}
  {text bytes : List Nat} {site fuel pc addr workspace origin slots width size count : Nat}
  {program : List UInt8} {work : Work} {dir : ReleaseControl.Directory}
variable {p n start owner storage : Nat}

variable {l : Site}

def batchArgs (op : Alu) (w : Registers) :=
  let t := put (put w 10 8192) 10 (op.plus 8192 1896)
  let t := put t 11 (op.plus (w 2) (t 10))
  let t := put (put t 12 (op.plus 0 93)) 14 (op.plus 0 1)
  put (put t 10 (op.plus (w 8) 0)) 13 (op.plus 0 0)

structure BatchContinue (code : List Insn) (site : Nat) (l : Site) : Prop where
  pages : ∀ w, runSegment code rv 1 (site+246) w =
    if w 19 = 0 then .tail (address (site+255)) w else .tail (address (site+247)) w
  args : ∀ op w, runSegment code op 9 (site+255) w =
    runSegment code op 2 (site+262) (batchArgs op w)
  call : Replay.callTarget code (site+262) = some (address (l.start-36))
  status : ∀ w, runSegment code rv 1 (site+264) w =
    if w 10 = w 22 then .tail (address (site+217)) w else .tail (address (site+265)) w
  failure : ∀ w, runSegment code rv 1 (site+265) w = .tail (address (site+283)) w

structure BatchCall (v w : Registers) (site : Nat) : Prop where
  link : w 1 = address (site+264)
  machine : w 10 = v 10
  reader : w 11 = v 2+10088
  kind : w 12 = 0x5d
  execute : w 13 = 0
  more : w 14 = 1

def AtBatch (text : List Nat) (domain : Nat → Prop) (s : Cpu) (v caller : Registers)
    (pc : Nat) (m : RAM) (site owner : Nat) (l : Site) :=
  ∃ w, Driver text domain s v w caller pc m owner (l.start-36) ∧ BatchCall v w site

private theorem batchValues (op : Alu) (w : Registers) (pc : Nat) :
    let t := put (batchArgs op w) 1 (address pc)
    Restores w t ∧ t 1 = address pc ∧ t 10 = op.plus (w 8) 0 ∧
      t 11 = op.plus (w 2) (op.plus 8192 1896) ∧ t 12 = op.plus 0 93 ∧ t 13 = op.plus 0 0 ∧
      t 14 = op.plus 0 1 := by
  refine ⟨?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  intro k ne quiet
  have free : k ≠ 10 ∧ k ≠ 11 ∧ k ≠ 12 ∧ k ≠ 13 ∧ k ≠ 14 := by simp [volatile] at quiet; omega
  simp only [batchArgs, put, ne, free, ↓reduceIte]

theorem AfterPop.continueBatch (run : AfterPop text domain s v caller pc m site owner true)
    (code : BatchContinue (loadLinked text 0) site l) (image : Link.Image text) :
    AtBatch text domain s v caller pc m site owner l := by
  obtain ⟨w, d⟩ := run
  obtain ⟨fuel, hit⟩ := d.hit
  have direct : Link.AtPC text domain s (fuel+1) (site+255) w m := by
    apply hit.then_tail image (by decide)
    rw [if_pos rfl, code.pages, d.regs.resident, if_pos rfl]
  have step : Link.AtPC text domain s (fuel+1+9) (l.start-36)
      (put (batchArgs rv w) 1 (address (site+264))) m := by
    apply direct.then_tail image (by decide)
    rw [code.args, Replay.direct_call code.call]
  obtain ⟨same, link, machine, reader, kind, mode, more⟩ := batchValues rv w (site+264)
  have := d.frame.top
  have := d.frame.room
  rw [d.args.sp, show rv.plus 8192 1896 = 10088 by decide] at reader
  have arg : rv.plus (w 8) 0 = w 8 := Nat.mod_eq_of_lt (d.args.fits 8)
  exact ⟨_, d.advance step same, link, machine.trans (arg.trans d.args.machine),
    reader.trans (Nat.mod_eq_of_lt (by omega)), kind, mode, more⟩

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch

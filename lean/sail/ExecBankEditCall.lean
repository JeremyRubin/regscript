import ExecBankStore
import ExecBankFrame
import ExecPolicySizeTail
import SourceBankMemory

/-! Replacement uses the newest-relative index. Front insertion passes
  logical index zero after decrementing the ring cursor. -/
namespace RegScript.RV64.SailProof.BankOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 700000

open WalkBatch CSource.Charge

variable {text : List Nat} {domain : Nat → Prop} {s back : Cpu} {m a z : RAM} {v w t u : Registers}
  {start fuel pc pool row ptr len n first count arena lengths workspace width reg id age : Nat}
  {b : ReleaseDirectory.Bank} {xs : List UInt8} {work : Work}

variable {store fwd ret : Nat}

structure EditCall (text : List Nat) (domain : Nat → Prop) (s : Cpu) (v u : Registers)
    (pc store ret : Nat) (m : RAM) (pool row fwd ptr len : Nat) : Prop
    extends Frame domain v u pc m where
  link : u 1 = address ret
  args : BankStore.Args u pool row fwd ptr len
  descriptor : u 9 = row
  hit : ∃ n, Link.AtPC text domain s n store u m

theorem EditCall.fits (call : EditCall text domain s v u pc store ret m pool row fwd ptr len) :
    ∀ i, u i < 2^64 := by
  obtain ⟨_, hit⟩ := call.hit
  apply PolicyOp.Size.AtWord.fits hit call.stack.fits
  intro i other
  exact call.fixed i (by simp [volatile]; omega) (by omega) (by simp [slots]; omega)

def replaceArgs (op : Alu) (w : Registers) (count ptr : Nat) :=
  let t := put (put w 10 (op.signed 32 count)) 13 ptr
  let t := put t 12 (op.xor (t 18) (2^64-1))
  let t := put t 12 (op.addWord (t 10) (t 12))
  put (put t 10 (op.plus (t 8) 0)) 11 (op.plus (t 9) 0)

structure ReplaceCode (code : List Insn) (start store : Nat) : Prop where
  args : ∀ op w, runSegment code op 6 (start+352) w =
    .read 4 (op.plus (w 9) 12) fun count =>
    .read 8 (op.plus (w 2) 16) fun ptr =>
      .tail (address (start+358)) (replaceArgs op w count ptr)
  call : Replay.callTarget code (start+358) = some (address store)

theorem ReplaceCode.callStore (code : ReplaceCode (loadLinked text 0) start store)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+352) w m)
    (frame : Frame domain v w pc m) (deques : w 8 = pool) (room : pool < 2^64)
    (descriptor : w 9 = row) (data : SourceOp.Row domain m row arena b first count)
    (offset : w 18 = age) (valid : age < count)
    (source : readLE m 8 (base v+16) = ptr) (size : w 14 = len) :
    ∃ u, EditCall text domain s v u pc store (start+360) m pool row (count-1-age) ptr len := by
  have := data.room
  have := data.countBound
  have := frame.stack.top
  have := frame.stack.fits 2
  let t := replaceArgs rv w count ptr
  have next : Link.AtPC text domain s (fuel+6) (start+358) t m := by
    apply hit.then_segment image (by decide)
    rw [code.args, descriptor, frame.sp,
      show rv.plus row 12 = row+12 from Nat.mod_eq_of_lt (by omega),
      show rv.plus (base v) 16 = base v+16 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun i lo hi => data.mapped i (by omega) (by omega)) data.countEq ?_
    exact Link.Reaches.load (fun i lo hi => frame.stack.mapped i (by omega) (by omega)) source
      (.tail _ _ _ _)
  have entry := next.then_tail image (by decide) (Replay.direct_call code.call _)
  have kept : Frame domain v t pc m := by
    unfold t replaceArgs
    iterate 6 apply Frame.put _ _ _ (by decide)
    exact frame
  refine ⟨_, kept.put 1 (address (start+360)) (by decide), rfl,
    ⟨?_, ?_, ?_, rfl, size⟩, descriptor, _, entry⟩
  · change rv.plus (w 8) 0 = pool
    rw [deques]; exact Nat.mod_eq_of_lt room
  · change rv.plus (w 9) 0 = row
    rw [descriptor]; exact Nat.mod_eq_of_lt (by omega)
  change rv.addWord (rv.signed 32 count) (rv.xor (w 18) (2^64-1)) = _
  rw [offset, show rv.signed 32 count = count from if_pos (show count < 2^31 by omega)]
  exact SourceOp.newestWord data.countBound valid

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.BankOp

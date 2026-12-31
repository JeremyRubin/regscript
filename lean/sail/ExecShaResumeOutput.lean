import ExecShaResumeOctets

/-! One induction proves both 32-byte output loops. Their register allocations differ, while their byte extraction and destination are identical. -/
namespace RegScript.RV64.SailProof.ExtensionOp.Sha.Resume

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 2600000

open Extensions.StreamingSha

variable {domain : Nat → Prop} {text : List Nat} {v w t u : Registers}
  {m a z : RAM} {s : Cpu} {start update fuel sp ctx pc p i : Nat}
  {st : Extensions.StreamingSha.State} {saved xs ys : Bytes} {parts : List Bytes}
  {finish framed : Bool}
  {base : RAM} {n table ret : Nat}
  {out : Option Bytes}

def sourceReg (final : Bool) := if final then 8 else 13
def shiftReg (final : Bool) := if final then 10 else 11
def indexReg (final : Bool) := if final then 11 else 12
def stopReg (final : Bool) := if final then 12 else 14
def destReg (final : Bool) := if final then 13 else 10
def outputPC (start : Nat) (final : Bool) := if final then start+239 else start+273
def nextByte (final : Bool) := if final then digestByteRegs else stateByteRegs

theorem Code.replayByte {code : List Insn} (layout : Code code start update)
    (final : Bool) (op : Alu) (w : Registers) :
    runSegment code op 11 (outputPC start final) w =
      .read 4 (op.plus (op.plus (w (sourceReg final))
        (op.mask (w (indexReg final)) (2^64-4))) 0) fun x =>
      .write 1 (op.plus (op.plus (w (destReg final)) (w (indexReg final))) 0)
        (op.byte (op.shift (op.signed 32 x)
          (op.mask (op.xor (w (shiftReg final)) (2^64-1)) 24))) <|
      let t := nextByte final op w x
      if op.plus (w (indexReg final)) 1 ≠ w (stopReg final) then
        .tail (address (outputPC start final)) t
      else .tail (address (outputPC start final+11)) t := by
  cases final
  · exact layout.stateByte op w
  exact layout.digestByte op w

structure Writing (v w : Registers) (sp : Nat) (final : Bool) (i : Nat) : Prop where
  source : w (sourceReg final) = sp+72
  index : w (indexReg final) = i
  shift : w (shiftReg final) = 8 * i
  stop : w (stopReg final) = 32
  dest : w (destReg final) = v 16
  pending : w 19 = sp+104

theorem Writing.next (regs : Writing v w sp finish i) (x : Nat) (bound : i < 32) :
    Writing v (nextByte finish rv w x) sp finish (i+1) := by
  have fields (op : Alu) :
      let t := nextByte finish op w x
      t (sourceReg finish) = w (sourceReg finish) ∧
      t (indexReg finish) = op.plus (w (indexReg finish)) 1 ∧
      t (shiftReg finish) = op.plus (w (shiftReg finish)) 8 ∧
      t (stopReg finish) = w (stopReg finish) ∧
      t (destReg finish) = w (destReg finish) ∧ t 19 = w 19 := by
    cases finish <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨source,index,shift,stop,dest,pending⟩ := fields rv
  rw [regs.index] at index
  rw [regs.shift] at shift
  exact ⟨source.trans regs.source,index.trans (Nat.mod_eq_of_lt (by omega)),
    shift.trans ((Nat.mod_eq_of_lt (by omega)).trans (by omega)),stop.trans regs.stop,
    dest.trans regs.dest,pending.trans regs.pending⟩

theorem Frame.writeByte (frame : Frame domain v w pc sp m)
    (finish : Bool) (op : Alu) (x : Nat) :
    Frame domain v (nextByte finish op w x) pc sp m := by
  cases finish
  · unfold nextByte
    unfold stateByteRegs
    iterate 9 refine Frame.put ?_ _ _ (by decide)
    exact frame
  unfold nextByte
  unfold digestByteRegs
  iterate 9 refine Frame.put ?_ _ _ (by decide)
  exact frame

abbrev written (m : RAM) (v : Registers) (st : Extensions.StreamingSha.State) (i : Nat) :=
  writeOctets m (v 16) (Sha256Frame.digestBytes st.words) i

theorem Code.emitOctets (code : Code (loadLinked text 0) start update) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (outputPC start finish) w (written m v st i))
    (live : Frame domain v w pc sp (written m v st i)) (regs : Writing v w sp finish i)
    (stored : Update.Stored m (sp+72) st.words) (bound : i < 32)
    (above : v 2 ≤ v 16) (room : v 16+103 < 2^64) :
    ∃ f t, Frame domain v t pc sp (written m v st 32) ∧ Writing v t sp finish 32 ∧
      Link.AtPC text domain s f (outputPC start finish+11) t (written m v st 32) := by
  suffices ∀ k, i+k = 32 →
      ∃ f t, Frame domain v t pc sp (written m v st 32) ∧ Writing v t sp finish 32 ∧
      Link.AtPC text domain s f (outputPC start finish+11) t (written m v st 32) from
    this (32 - i) (by omega)
  intro k eq
  induction k generalizing i w fuel with
  | zero => omega
  | succ k ih =>
    have := live.stack.top
    have words := stored.keep (a := written m v st i)
      (fun j lo hi => writeOctets.keep (by omega))
    obtain ⟨x,read,byte⟩ := readByte st.words words i bound
    let t := nextByte finish rv w x
    have active := live.keep (a := written m v st (i+1))
      (fun j lo hi => store_outside _ _ _ _ _ (by omega))
    have frame := active.writeByte finish rv x
    have off : rv.mask i (2^64-4) = 4*(i/4) :=
      (indexes _ bound).1
    have next : Link.AtPC text domain s (fuel+11)
        (if i+1 ≠ 32 then outputPC start finish else outputPC start finish+11)
        t (written m v st (i+1)) := by
      apply hit.then_segment image (by decide)
      rw [code.replayByte, regs.source, regs.index, regs.shift, regs.stop, regs.dest,
        show rv.plus (sp+72) (rv.mask i (2^64-4)) = sp+72+rv.mask i (2^64-4) from
          Nat.mod_eq_of_lt (by omega),
        show rv.plus (sp+72+rv.mask i (2^64-4)) 0 = sp+72+rv.mask i (2^64-4) from
          Nat.mod_eq_of_lt (by omega),
        show rv.plus (v 16) i = v 16 + i from Nat.mod_eq_of_lt (by omega),
        show rv.plus (v 16 + i) 0 = v 16 + i from Nat.mod_eq_of_lt (by omega),
        show rv.plus i 1 = i+1 from Nat.mod_eq_of_lt (by omega)]
      refine Link.Reaches.load (fun j lo hi => live.stack.here j (by omega) (by omega)) read ?_
      dsimp only
      rw [byte]
      refine Link.Reaches.store rfl ?_
      split <;> exact Link.Reaches.tail _ _ _ _
    have regs' := regs.next x bound
    by_cases more : i+1 ≠ 32
    · rw [if_pos more] at next
      exact ih next frame regs' (by omega) (by omega)
    rw [if_neg more] at next
    rw [show i+1 = 32 by omega] at next frame regs'
    exact ⟨_,t,frame,regs',next⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ExtensionOp.Sha.Resume

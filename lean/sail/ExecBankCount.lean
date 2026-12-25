import ExecBankDispatch
import ExecBankWrite
import ExecPolicyArithResultMemory
import SourceRingRow
import SourceRingIndex

/-! COUNT uses a signed word load of the live count. The row's arena
  bound makes the upper four bytes zero. The lower four are written
  high byte first in the standard register format. -/
namespace RegScript.RV64.SailProof.BankOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 800000

open PolicyOp.Arith

variable {domain : Nat → Prop} {v w : Registers} {s : Cpu} {m : RAM}
  {text : List Nat} {pc start fuel writer arena first count id pool : Nat}
  {b : ReleaseDirectory.Bank}

def scaled (alu : Alu) (i : Nat) := alu.minus (alu.left i 5) (alu.left i 3)

def countRow (alu : Alu) (w : Registers) :=
  let t := put (put w 11 (alu.left (w 9) 3)) 9 (alu.left (w 9) 5)
  let offset := scaled alu (w 9)
  put (put t 9 offset) 8 (alu.plus (w 8) offset)

def countArgs (alu : Alu) (w : Registers) (n : Nat) :=
  let t := put (put (put (put w 11 n) 12 (alu.right n 24)) 14 (alu.right n 16)) 15 (alu.right n 8)
  put (put (put t 12 (alu.plus (w 2) 16)) 11 (alu.plus (w 13) 0)) 13 (alu.plus 0 8)

def emitCount (alu : Alu) (sp n : Nat) (next : Trace) :=
  padding alu sp <|
  .write 1 (alu.plus sp 20) (alu.byte (alu.right n 24)) <|
  .write 1 (alu.plus sp 21) (alu.byte (alu.right n 16)) <|
  .write 1 (alu.plus sp 22) (alu.byte (alu.right n 8)) <|
  .write 1 (alu.plus sp 23) (alu.byte n) next

structure CountCode (code : List Insn) (start : Nat) : Prop where
  row : ∀ alu w, runSegment code alu 4 (start+148) w =
    .tail (address (start+152)) (countRow alu w)
  load : ∀ alu w, runSegment code alu 16 (start+152) w =
    .read 4 (alu.plus (w 8) 12) fun k =>
      let n := alu.signed 32 k
      emitCount alu (w 2) n (.tail (address (start+228)) (countArgs alu w n))

private theorem emitCount.reaches {next : Trace} {endAt : Link.Exit} {sp : Nat}
    (room : sp+24 < 2^64) (small : count ≤ 520000)
    (done : Link.Reaches domain next (output sp m count true) endAt) :
    Link.Reaches domain (emitCount rv sp count next) m endAt := by
  have offset (i : Nat) (inside : i ≤ 23) : rv.plus sp i = sp + i := Nat.mod_eq_of_lt (by omega)
  unfold emitCount padding
  rw [offset 16 (by decide), offset 17 (by decide), offset 18 (by decide), offset 19 (by decide),
    offset 20 (by decide), offset 21 (by decide), offset 22 (by decide), offset 23 (by decide)]
  iterate 8 refine Link.Reaches.store rfl ?_
  unfold output PolicyOp.WriteWord.chunk at done
  have upper (shift : Nat) (hi : 32 ≤ shift) : count >>> shift = 0 := by
    rw [Nat.shiftRight_eq_div_pow]
    exact Nat.div_eq_of_lt (Nat.lt_of_lt_of_le (show count < 2^32 by omega)
      (Nat.pow_le_pow_right (by decide) hi))
  rw [upper (32+24) (by decide), upper (32+16) (by decide), upper (32+8) (by decide),
    upper 32 (by decide)] at done
  exact done

private theorem countFields (alu : Alu) (w : Registers) (n : Nat) :
    let t := countArgs alu (countRow alu w) n
    t 10 = w 10 ∧ t 11 = alu.plus (w 13) 0 ∧
    t 12 = alu.plus (w 2) 16 ∧ t 13 = alu.plus 0 8 :=
  ⟨rfl,rfl,rfl,rfl⟩

private theorem countFrame (frame : Frame domain v w pc m) (alu : Alu) (n : Nat) :
    Frame domain v (countArgs alu (countRow alu w) n) pc m := by
  unfold countArgs countRow
  iterate 11 refine Frame.put ?_ _ _ (by decide)
  exact frame

private theorem rowAddr (alu : Alu) (w : Registers) :
    countRow alu w 8 = alu.plus (w 8) (alu.minus (alu.left (w 9) 5) (alu.left (w 9) 3)) := rfl

theorem CountCode.run (code : CountCode (loadLinked text 0) start)
    (write : WriteCode (loadLinked text 0) start writer)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+148) w m)
    (active : Active domain v w pc m id 5 pool) (small : id < 64) (fits : pool+1592 ≤ 2^64)
    (row : SourceOp.Row domain m (pool+24 * id) arena b first count) :
    let a := output (base v) m count true
    ∃ t, Write text domain s v t pc writer start a (base v+16)
      (ReleaseWords.word count.toUInt32.toNat) := by
  have := row.room
  have := row.live
  have := row.small
  have := active.stack.top
  have := active.stack.fits 2
  have room : base v+24 < 2^64 := by omega
  let r := countRow rv w
  have index : r 8 = pool+24 * id := by
    unfold r
    rw [rowAddr, active.bank, active.deques]
    exact SourceOp.rowOffset small fits
  have next : Link.AtPC text domain s (fuel+4) (start+152) r m :=
    hit.then_tail image (by decide) (code.row rv w)
  let a := output (base v) m count true
  have enter : Link.AtPC text domain s (fuel+4+16) (start+228) (countArgs rv r count) a := by
    apply next.then_segment image (by decide)
    rw [code.load, index, show rv.plus (pool+24 * id) 12 = pool+24 * id+12 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun i lo hi => row.mapped i (by omega) (by omega)) row.countEq ?_
    dsimp only
    rw [show rv.signed 32 count = count from if_pos (show count < 2^31 by omega),
      show r 2 = base v from active.sp]
    exact emitCount.reaches room (by omega) (Link.Reaches.tail _ _ _ _)
  have frame : Frame domain v (countArgs rv r count) pc a :=
    (countFrame active.toFrame rv count).keep (.refl _) (fun _ lo _ => output.keep (by omega))
  have val : count.toUInt32.toNat = count :=
    UInt32.toNat_ofNat_of_lt' (by change count < 2^32; omega)
  rw [val]
  obtain ⟨machine, dst, ptr, len⟩ := countFields rv w count
  rw [active.dst, show rv.plus (v 13) 0 = v 13 from Nat.mod_eq_of_lt (active.stack.fits 13)] at dst
  rw [active.sp, show rv.plus (base v) 16 = base v+16 from Nat.mod_eq_of_lt (by omega)] at ptr
  have size : (ReleaseWords.word count).length = 8 := by simp [ReleaseWords.word]
  exact write.prepare image enter frame (machine.trans active.machine) dst ptr (len.trans size.symm)
    (output.value room (fun i lo hi => active.stack.mapped i (by omega) (by omega)))

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.BankOp

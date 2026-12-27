import ExecBankDispatch
import ExecBankWrite
import ExecPolicyWriteWordBytes
import SourceRingRow
import SourceRingIndex

/-! COUNT uses a signed word load of the live count. The row's arena
  bound makes the upper four bytes zero. The lower four are written
  high byte first in the standard register format. -/
namespace RegScript.RV64.SailProof.BankOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 800000

open PolicyOp.WriteWord (chunk)

variable {domain : Nat → Prop} {v w : Registers} {s : Cpu} {m : RAM}
  {text : List Nat} {pc start fuel writer arena first count id pool : Nat}
  {b : ReleaseDirectory.Bank}

def scaled (alu : Alu) (i : Nat) := alu.minus (alu.left i 5) (alu.left i 3)

def countRow (alu : Alu) (w : Registers) :=
  let t := put (put w 12 (alu.left (w 11) 3)) 11 (alu.left (w 11) 5)
  let offset := scaled alu (w 11)
  put (put t 11 offset) 11 (alu.plus (w 8) offset)

def countArgs (alu : Alu) (w : Registers) (n : Nat) :=
  let t := put (put (put (put w 11 n) 12 (alu.right n 24)) 14 (alu.right n 16)) 15 (alu.right n 8)
  put (put (put t 12 (alu.plus (w 2) 8)) 11 (alu.plus (w 13) 0)) 13 (alu.plus 0 8)

def emitCount (alu : Alu) (sp n : Nat) (next : Trace) : Trace :=
  .write 1 (alu.plus sp 8) (alu.byte 0) <|
  .write 1 (alu.plus sp 9) (alu.byte 0) <|
  .write 1 (alu.plus sp 10) (alu.byte 0) <|
  .write 1 (alu.plus sp 11) (alu.byte 0) <|
  .write 1 (alu.plus sp 12) (alu.byte (alu.right n 24)) <|
  .write 1 (alu.plus sp 13) (alu.byte (alu.right n 16)) <|
  .write 1 (alu.plus sp 14) (alu.byte (alu.right n 8)) <|
  .write 1 (alu.plus sp 15) (alu.byte n) next

structure CountCode (code : List Insn) (start : Nat) : Prop where
  row : ∀ alu w, runSegment code alu 4 (start+168) w =
    .tail (address (start+172)) (countRow alu w)
  load : ∀ alu w, runSegment code alu 16 (start+172) w =
    .read 4 (alu.plus (w 11) 12) fun k =>
      let n := alu.signed 32 k
      emitCount alu (w 2) n (.tail (address (start+290)) (countArgs alu w n))

def countWord (sp : Nat) (m : RAM) (n : Nat) :=
  chunk (chunk m (sp+8) n 32) (sp+12) n 0

theorem countWord.keep {sp n k : Nat} (away : k < sp+8 ∨ sp+16 ≤ k) :
    countWord sp m n k = m k := by
  unfold countWord chunk
  iterate 8 rw [store_outside _ _ _ _ _ (by omega)]

theorem countWord.value {sp n : Nat} (room : sp+16 < 2^64) (mapped : Mapped domain 8 (sp+8)) :
    SourceOp.Borrow domain (countWord sp m n) (sp+8) (ReleaseWords.word n) := by
  have size : (ReleaseWords.word n).length = 8 := by simp [ReleaseWords.word]
  refine ⟨by omega, fun i lo hi => mapped i (by omega) (by omega), ?_⟩
  intro i b found
  have bound := (List.getElem?_eq_some_iff.mp found).choose
  rw [size] at bound
  rw [ReleaseWords.word, VM.bigEndian, List.getElem?_map, List.getElem?_eq_getElem
    (by simp; exact bound), List.getElem_reverse, List.getElem_range] at found
  cases found
  rw [List.length_range]
  change _ = (n >>> (8*(8-1 - i))) % 256
  unfold countWord chunk
  dsimp only
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    repeat' first
      | exact read_store _ 1 _ _ (Nat.mod_lt _ (by decide : (0:Nat) < 256))
      | rw [RegScript.RV64.Verifier.read_disjoint _ _ _ _ _ _ (by omega)]

private theorem emitCount.reaches {next : Trace} {endAt : Link.Exit} {sp : Nat}
    (room : sp+16 < 2^64) (small : count ≤ 520000)
    (done : Link.Reaches domain next (countWord sp m count) endAt) :
    Link.Reaches domain (emitCount rv sp count next) m endAt := by
  have offset (i : Nat) (inside : i ≤ 15) : rv.plus sp i = sp + i := Nat.mod_eq_of_lt (by omega)
  unfold emitCount
  rw [offset 8 (by decide), offset 9 (by decide), offset 10 (by decide), offset 11 (by decide),
    offset 12 (by decide), offset 13 (by decide), offset 14 (by decide), offset 15 (by decide)]
  iterate 8 refine Link.Reaches.store rfl ?_
  unfold countWord chunk at done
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
    t 12 = alu.plus (w 2) 8 ∧ t 13 = alu.plus 0 8 :=
  ⟨rfl,rfl,rfl,rfl⟩

private theorem countFrame (frame : Frame domain v w pc m) (alu : Alu) (n : Nat) :
    Frame domain v (countArgs alu (countRow alu w) n) pc m := by
  unfold countArgs countRow
  iterate 11 refine Frame.put ?_ _ _ (by decide)
  exact frame

private theorem rowAddr (alu : Alu) (w : Registers) :
    countRow alu w 11 = alu.plus (w 8) (alu.minus (alu.left (w 11) 5) (alu.left (w 11) 3)) := rfl

theorem CountCode.run (code : CountCode (loadLinked text 0) start)
    (write : WriteCode (loadLinked text 0) start writer)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+168) w m)
    (active : Active domain v w pc m id 5 pool) (small : id < 64) (fits : pool+1592 ≤ 2^64)
    (row : SourceOp.Row domain m (pool+24 * id) arena b first count) :
    let a := countWord (base v) m count
    ∃ t, Write text domain s v t pc writer start a (base v+8)
      (ReleaseWords.word count.toUInt32.toNat) := by
  have := row.room
  have := row.live
  have := row.small
  have := active.stack.top
  have := active.stack.fits 2
  have room : base v+16 < 2^64 := by omega
  let r := countRow rv w
  have index : r 11 = pool+24 * id := by
    unfold r
    rw [rowAddr, active.bank, active.deques]
    exact SourceOp.rowOffset small fits
  have next : Link.AtPC text domain s (fuel+4) (start+172) r m :=
    hit.then_tail image (by decide) (code.row rv w)
  let a := countWord (base v) m count
  have enter : Link.AtPC text domain s (fuel+4+16) (start+290) (countArgs rv r count) a := by
    apply next.then_segment image (by decide)
    rw [code.load, index, show rv.plus (pool+24 * id) 12 = pool+24 * id+12 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun i lo hi => row.mapped i (by omega) (by omega)) row.countEq ?_
    dsimp only
    rw [show rv.signed 32 count = count from if_pos (show count < 2^31 by omega),
      show r 2 = base v from active.sp]
    exact emitCount.reaches room (by omega) (Link.Reaches.tail _ _ _ _)
  have frame : Frame domain v (countArgs rv r count) pc a :=
    (countFrame active.toFrame rv count).keep (.refl _) (fun _ lo _ => countWord.keep (by omega))
  have val : count.toUInt32.toNat = count :=
    UInt32.toNat_ofNat_of_lt' (by change count < 2^32; omega)
  rw [val]
  obtain ⟨machine, dst, ptr, len⟩ := countFields rv w count
  rw [active.dst, show rv.plus (v 13) 0 = v 13 from Nat.mod_eq_of_lt (active.stack.fits 13)] at dst
  rw [active.sp, show rv.plus (base v) 8 = base v+8 from Nat.mod_eq_of_lt (by omega)] at ptr
  have size : (ReleaseWords.word count).length = 8 := by simp [ReleaseWords.word]
  exact write.prepare image enter frame (machine.trans active.machine) dst ptr (len.trans size.symm)
    (countWord.value room (fun i lo hi => active.stack.mapped i (by omega) (by omega)))

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.BankOp

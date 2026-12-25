import ExecSliceDecodeCode
import ExecSliceFrame

/-! The high 22 bits of the program field select the start.
  The low 10 bits supply both the input length and the result width. -/
namespace RegScript.RV64.SailProof.SliceOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open WalkBatch ReleaseSliceFields

variable {text : List Nat} {domain : Nat → Prop} {s : Cpu} {v w : Registers} {m : RAM}
  {slice pc fuel ptr : Nat} {a b c d : UInt8} {f : Fields} {indexed : Bool}

private theorem startField (a b c : UInt8) :
    rv.right (rv.join (LongSlice.upper rv a.toNat b.toNat) (rv.mask c.toNat 252)) 2 =
      a.toNat*16384 + b.toNat*64 + c.toNat/4 := by
  have := a.toNat_lt
  have := b.toNat_lt
  have mid : b.toNat <<< 8 < 2^16 := by rw [Nat.shiftLeft_eq]; omega
  have top : a.toNat <<< 16 < 2^64 := by rw [Nat.shiftLeft_eq]; omega
  have bottom : c.toNat &&& 252 = c.toNat / 4 * 4 :=
    (show ∀ i : Fin 256, i.val &&& 252 = i.val / 4 * 4 by decide +kernel) c.toFin
  have low : c.toNat &&& 252 < 2^8 := Nat.lt_of_le_of_lt Nat.and_le_left c.toNat_lt
  change (((a.toNat <<< 16) % 2^64 ||| (b.toNat <<< 8) % 2^64 ||| (c.toNat &&& 252)) >>> 2) = _
  rw [Nat.mod_eq_of_lt top, Nat.mod_eq_of_lt (by omega : b.toNat <<< 8 < 2^64),
    Nat.or_assoc, ← Nat.shiftLeft_add_eq_or_of_lt low]
  have pair : (b.toNat <<< 8) + (c.toNat &&& 252) < 2^16 := by rw [Nat.shiftLeft_eq]; omega
  rw [← Nat.shiftLeft_add_eq_or_of_lt pair, bottom, Nat.shiftRight_eq_div_pow,
    Nat.shiftLeft_eq, Nat.shiftLeft_eq]
  omega

private theorem lengthField (c d : UInt8) :
    rv.join (LongSlice.lower rv c.toNat) d.toNat = c.toNat%4*256 + d.toNat := by
  have lower : LongSlice.lower rv c.toNat = (c.toNat%4) <<< 8 := by
    change ((c.toNat <<< 62) % 2^64) >>> 54 = _
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, Nat.shiftLeft_eq]
    omega
  change LongSlice.lower rv c.toNat ||| d.toNat = _
  rw [lower, ← Nat.shiftLeft_add_eq_or_of_lt d.toNat_lt, Nat.shiftLeft_eq]

private theorem programNonzero (a b c d : UInt8)
    (long : 255 < a.toNat*16384 + b.toNat*64 + c.toNat/4 ∨ 255 < c.toNat%4*256 + d.toNat) :
    rv.join (rv.xor (rv.ltU (LongSlice.upper rv a.toNat b.toNat) 1024) 1)
      (rv.ltU 0 (LongSlice.lower rv c.toNat)) ≠ 0 := by
  have valid : LongSlice.programValid a b c d := by
    have := d.toNat_lt
    unfold LongSlice.programValid
    omega
  have status := LongSlice.program_status a b c d
  rw [if_pos valid] at status
  intro zero
  unfold LongSlice.programStatus at status
  rw [zero] at status
  contradiction

private theorem programRegs (op : Alu) (w : Registers) (ptr a b c d : Nat) :
    let t := programFields op (programArgs op w ptr a b c d)
    let hi := op.join (op.left b 8) (op.left a 16)
    let lo := LongSlice.lower op c
    let len := op.join lo d
    t 20 = len ∧ t 18 = op.plus len 0 ∧ t 21 = op.right (op.join hi (op.mask c 252)) 2 ∧
      t 11 = op.plus 0 0 ∧ t 22 = op.plus 0 1 ∧ t 13 = op.plus 0 1 ∧
      t 12 = op.ltU (op.plus (w 19) (2^64-23)) 1 ∧
      t 14 = op.join (op.xor (op.ltU hi 1024) 1) (op.ltU 0 lo) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem programLive (op : Alu) (active : Active domain v w pc m) :
    Active domain v (programFields op w) pc m := by
  unfold programFields
  iterate 15 refine Active.put ?_ _ _ (by decide)
  exact active

private theorem argsLive (op : Alu) (p x y z n : Nat) (active : Active domain v w pc m) :
    Active domain v (programArgs op w p x y z n) pc m := by
  unfold programArgs
  iterate 9 refine Active.put ?_ _ _ (by decide)
  exact active

theorem DecodeCode.programRun (code : DecodeCode (loadLinked text 0) slice)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (slice+23) w m)
    (active : Active domain v w pc m) (status : w 10 = 1)
    (kind : w 19 = formCode (.program indexed))
    (raw : Borrowed domain (base v) ptr 4 m [a,b,c,d])
    (decoded : ReleaseSliceFields.decode (.program indexed) [a,b,c,d] = some f) :
    ∃ n t, Active domain v t pc m ∧ Decoded t f ∧ Link.AtPC text domain s n (slice+100) t m := by
  rw [program_eq] at decoded
  split at decoded <;> try contradiction
  rename_i valid
  cases decoded
  have check := code.taken w
  rw [status, if_neg (by decide)] at check
  let r := programArgs rv w ptr a.toNat b.toNat c.toNat d.toNat
  have load : Link.AtPC text domain s (fuel+1+9) (slice+33) r m := by
    have := active.stack.top
    have := active.stack.fits 2
    have := raw.fits
    apply (hit.then_tail image (by decide) check).then_segment image (by decide)
    rw [code.inputs, active.sp, show rv.plus (base v) 0 = base v from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load raw.slot raw.pointer ?_
    have addr (i : Nat) (h : i < 4) : rv.plus ptr i = ptr + i := Nat.mod_eq_of_lt (by omega)
    rw [addr 0 (by decide), addr 1 (by decide), addr 2 (by decide), addr 3 (by decide)]
    refine Link.Reaches.load (fun i lo hi => raw.mapped i (by omega) (by omega))
      (raw.bytes 0 (by decide) a rfl) ?_
    refine Link.Reaches.load (fun i lo hi => raw.mapped i (by omega) (by omega))
      (raw.bytes 1 (by decide) b rfl) ?_
    refine Link.Reaches.load (fun i lo hi => raw.mapped i (by omega) (by omega))
      (raw.bytes 2 (by decide) c rfl) ?_
    exact Link.Reaches.load (fun i lo hi => raw.mapped i (by omega) (by omega))
      (raw.bytes 3 (by decide) d rfl) (Link.Reaches.tail _ _ _ _)
  have held : Active domain v r pc m := argsLive rv _ _ _ _ _ active
  have flip : rv.join (rv.left b.toNat 8) (rv.left a.toNat 16) =
      LongSlice.upper rv a.toNat b.toNat := Nat.or_comm _ _
  obtain ⟨width, len, start, sel, bytes, program, index, ok⟩ :=
    programRegs rv w ptr a.toNat b.toNat c.toNat d.toNat
  rw [flip, startField] at start
  rw [flip] at ok
  rw [kind] at index
  rw [lengthField] at len width
  refine ⟨_, _, programLive rv held, ?_, load.then_tail image (by decide) (code.program rv _)⟩
  refine ⟨width, len.trans ?_, start, sel, bytes, program, ?_, ?_⟩
  · exact Nat.mod_eq_of_lt (by have := d.toNat_lt; omega : c.toNat%4*256+d.toNat+0 < 2^64)
  · rw [index]
    cases indexed <;> rfl
  rw [ok]
  exact programNonzero a b c d valid

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.SliceOp

import Zstd.Paged.DecodeArithmetic
import Zstd.Paged.DecodeHeaderVerifier

/-! Check the block budget before loading the three-byte header. The
    high bytes do not have to be read when the kind is reserved. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged.Decode

open Verifier
open WordEncoding (Byte)

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

structure Decoded (w t : Registers) (data len count x : Nat) : Prop extends Loop w t data len count where
  kindReg : t 25 = kind x
  last : t 26%2 = x%2
  header : t 11 = x

variable {domain : Nat → Prop} {s : Cpu} {m a z : RAM} {mode : Mode}
  {v w t u : Registers} {fuel pc : Nat} {body : List Byte}
variable {data len count x : Nat}

private theorem kindTail (op : Alu) (r : Registers) (lo : Nat) :
    let t := kindRegs op r lo
    (if t 25 = t 21 then Trace.tail (address (ZstdPC.decode+127)) t else .tail (address (ZstdPC.decode+73)) t) =
    (if op.right (op.left lo 61) 62 = r 21 then Trace.tail (address (ZstdPC.decode+127)) t
      else .tail (address (ZstdPC.decode+73)) t) := rfl

private theorem sizeTail (op : Alu) (b : Registers) (mid hi : Nat) :
    let t := sizeRegs op b mid hi
    let word := op.join (op.join (op.left mid 8) (op.left hi 16)) (b 26)
    (if t 13 < t 23 then Trace.tail (address (ZstdPC.decode+127)) t else .tail (address (ZstdPC.decode+81)) t) =
    (if op.plus word (b 24) < b 23 then Trace.tail (address (ZstdPC.decode+127)) t
      else .tail (address (ZstdPC.decode+81)) t) := rfl

private theorem kindValue (op : Alu) (r : Registers) (lo : Nat) :
    kindRegs op r lo 25 = op.right (op.left lo 61) 62 := rfl

private theorem sizeValue (op : Alu) (b : Registers) (mid hi : Nat) :
    sizeRegs op b mid hi 11 = op.join (op.join (op.left mid 8) (op.left hi 16)) (b 26) := rfl

private theorem kindCore (op : Alu) (core : Core w t) (lo : Nat) :
    Core w (kindRegs op t lo) := by
  unfold kindRegs
  repeat first | exact core | refine Core.update ?_ (by decide)

private theorem sizeCore (op : Alu) (core : Core w t) (mid hi : Nat) :
    Core w (sizeRegs op t mid hi) := by
  unfold sizeRegs
  repeat first | exact core | refine Core.update ?_ (by decide)

theorem readHeader (ctx : Context domain mode v w) (frame : Frame v w a z)
    (loop : Loop w t data len count) (span : Span domain data len)
    (hit : Link.AtPC text domain s fuel (ZstdPC.decode+64) t z) :
    let raw := readLE z 3 data
    (¬Valid raw len count ∧ Back domain mode v w a 0 s) ∨
    count ≠ 0 ∧ 3 ≤ len ∧ kind raw ≠ 3 ∧ 0 < size raw ∧ size raw ≤ 16384 ∧
      ∃ u, Decoded w u data len count raw ∧ Link.AtPC text domain s (fuel+17) (ZstdPC.decode+81) u z := by
  intro raw
  have code : HeaderCode (loadLinked text 0) ZstdPC.decode := zstd_paged_header
  let r := put t 10 (rv.plus 0 0)
  have core : Core w r := loop.toCore.update (by decide)
  have test := code.count rv t
  rw [loop.blocks] at test
  by_cases noneLeft : count = 0
  · rw [if_pos noneLeft] at test
    exact .inl ⟨fun ok => ok.1 noneLeft,
      frame.pop ctx core.toFixed (hit.then_tail verifier_image (by decide) test)⟩
  rw [if_neg noneLeft] at test
  have left : Link.AtPC text domain s (fuel+2) (ZstdPC.decode+66) r z :=
    hit.then_tail verifier_image (by decide) test
  have room := code.room rv r
  rw [show r 12 = len from loop.rest, core.three] at room
  by_cases short : len < 3
  · rw [if_pos short] at room
    exact .inl ⟨fun ok => Nat.not_lt_of_ge ok.2.1 short,
      frame.pop ctx core.toFixed (left.then_tail verifier_image (by decide) room)⟩
  rw [if_neg short] at room
  have enough := left.then_tail verifier_image (by decide) room
  have ptr := code.data rv r
  have src : r 19 = data := loop.src
  rw [src,if_neg span.ptr] at ptr
  have live := enough.then_tail verifier_image (by decide) ptr
  have := span.fits
  let b := kindRegs rv r (z data).toNat
  have more : Core w b := kindCore rv core (z data).toNat
  have kindEq : b 25 = kind raw := (kindValue rv r (z data).toNat).trans (kindField z data)
  have kindHit : Link.AtPC text domain s (fuel+9)
      (if kind raw = 3 then ZstdPC.decode+127 else ZstdPC.decode+73) b z := by
    apply live.then_segment verifier_image (k := 5) (by decide)
    rw [code.kind,src,show rv.plus data 0 = data from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun i lo hi => span.mapped i lo (by omega))
      (show readLE z 1 data = (z data).toNat by simp [readLE]) ?_
    dsimp only
    rw [kindTail,kindField,core.three]
    split <;> exact Link.Reaches.tail _ _ _ _
  split at kindHit
  · rename_i reserved
    exact .inl ⟨fun ok => ok.2.2.1 reserved, frame.pop ctx more.toFixed kindHit⟩
  rename_i supported
  let u := sizeRegs rv b (z (data+1)).toNat (z (data+2)).toNat
  have readCore : Core w u := sizeCore rv more (z (data+1)).toNat (z (data+2)).toNat
  have headerEq : u 11 = raw := (sizeValue rv b (z (data+1)).toNat (z (data+2)).toNat).trans (packed z data)
  have loaded : Link.AtPC text domain s (fuel+17)
      (if rv.plus raw (2^64-131080) < 2^64-131072 then ZstdPC.decode+127 else ZstdPC.decode+81) u z := by
    apply kindHit.then_segment verifier_image (k := 8) (by decide)
    rw [code.size,show b 19 = data from src,
      show rv.plus data 1 = data+1 from Nat.mod_eq_of_lt (by omega),
      show rv.plus data 2 = data+2 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun i lo hi => span.mapped i (by omega) (by omega))
      (show readLE z 1 (data+1) = (z (data+1)).toNat by simp [readLE]) ?_
    refine Link.Reaches.load (fun i lo hi => span.mapped i (by omega) (by omega))
      (show readLE z 1 (data+2) = (z (data+2)).toNat by simp [readLE]) ?_
    dsimp only
    rw [sizeTail,show b 26 = (z data).toNat from rfl,packed,more.low,more.high]
    split <;> exact Link.Reaches.tail _ _ _ _
  have valid := sizeGate (read_fits z 3 data)
  split at loaded
  · rename_i bad
    exact .inl ⟨fun ok => valid.mp bad ⟨ok.2.2.2.1,ok.2.2.2.2.1⟩,frame.pop ctx readCore.toFixed loaded⟩
  rename_i ok
  have sizeOk : 0 < size raw ∧ size raw ≤ 16384 :=
    Decidable.byContradiction fun bad => ok (valid.mpr bad)
  exact .inr ⟨noneLeft,by omega,supported,sizeOk.1,sizeOk.2,u,
    ⟨⟨readCore,loop.src,loop.rest,loop.blocks⟩,kindEq,lastField z data,headerEq⟩,loaded⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged.Decode

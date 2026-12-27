import ExecBankKind
import ExecBankDispatch
import RegScript.RV.Verifier.OperandReader

/-! Recover the bank and mode at the common pool lookup. Only the
  extended form advances the operand reader. -/
namespace RegScript.RV64.SailProof.BankOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 160000

open Verifier WalkBatch.Preflight.Replay.BankSemantics
open WalkBatch.Preflight.Replay

variable {domain : Nat → Prop} {v w : Registers} {s : Cpu} {m : RAM}
  {text : List Nat} {pc start fuel p len : Nat} {kind id : UInt8} {bs : List UInt8}

def Decoded (text : List Nat) (domain : Nat → Prop) (s : Cpu) (v : Registers)
    (pc start : Nat) (m : RAM) (kind : UInt8) (id : Nat) :=
  ∃ n t, Selected domain v t pc m (bankId kind.toNat id) (opcode kind.toNat id) ∧
    Link.AtPC text domain s n (start+15) t m

private theorem DecodeCode.resolve (code : DecodeCode (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+93) w m)
    (frame : Frame domain v w pc m) (machine : w 10 = v 10) (reader : w 18 = v 11)
    (dst : w 13 = v 13) (bank : w 11 = id.toNat) (index : w 12 = kind.toNat-160)
    (two : w 14 = 2) (mode : w 19 = if id.toNat &&& 64 = 0 then 2 else 7)
    (long : 160 ≤ kind.toNat) : Decoded text domain s v pc start m kind id.toNat := by
  have branch := code.push rv w
  by_cases push : kind.toNat = 162
  · rw [if_pos (by omega)] at branch
    have next := (hit.then_tail image (by decide) branch).then_tail image (by decide) (code.masked rv w)
    have offset (zero : id.toNat &&& 64 = 0) : id.toNat &&& 191 = id.toNat := by
      have full : id.toNat &&& (191 ||| 64) = id.toNat :=
        (Nat.and_two_pow_sub_one_eq_mod id.toNat 8).trans (Nat.mod_eq_of_lt id.toNat_lt)
      rw [Nat.and_or_distrib_left, zero, Nat.or_zero] at full
      exact full
    refine ⟨_, _, ⟨frame.put 11 _ (by decide), machine, reader, dst, ?_, ?_⟩, next⟩
    · change w 11 &&& 191 = _
      rw [bank, push]
      by_cases zero : id.toNat &&& 64 = 0
      · simp [bankId, BankSemantics.front, zero, offset zero]
      simp [bankId, BankSemantics.front, zero]
    change w 19 = _
    rw [mode, push]
    by_cases zero : id.toNat &&& 64 = 0 <;> simp [opcode, BankSemantics.front, zero]
  rw [if_neg (by omega)] at branch
  have next := (hit.then_tail image (by decide) branch).then_tail image (by decide) (code.regular rv w)
  refine ⟨_, _, ⟨frame.put 19 _ (by decide), machine, reader, dst, ?_, ?_⟩, next⟩
  · change w 11 = _
    simp [bankId, BankSemantics.front, push, bank]
  change rv.plus (w 12) 0 = _
  rw [index, show rv.plus (kind.toNat-160) 0 = kind.toNat-160 from
    Nat.mod_eq_of_lt (by have := kind.toNat_lt; omega)]
  simp [opcode, BankSemantics.front, push, Nat.not_lt_of_ge long]

private theorem modeIndex {i : Nat} (lo : 160 ≤ i) (hi : i < 256) :
    rv.addWord i (2^64-160) = i-160 := by
  have dvd : 2^32 ∣ (2^64 : Nat) := by decide
  simp only [rv, addw]
  rw [show i + (2^64-160) = i-160 + 2^64 by omega,
    ← Nat.mod_mod_of_dvd (i-160+2^64) dvd, Nat.add_mod_right, Nat.mod_mod_of_dvd _ dvd,
    Nat.mod_eq_of_lt (by omega), sx, if_pos (by omega)]

private theorem shortIndex {i : Nat} (lo : 64 ≤ i) (hi : i < 160) :
    rv.shift (rv.plus i (2^64-64)) 4 = (i-64)/16 := by
  change sx 32 ((((i + (2^64-64))%2^64)%2^32) >>> 4) = _
  rw [show i + (2^64-64) = i-64 + 2^64 by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt (show i-64 < 2^64 by omega), Nat.mod_eq_of_lt (by omega),
    Nat.shiftRight_eq_div_pow, sx, if_pos (by omega)]

private theorem longFields (alu : Alu) (w : Registers) :
    let t := longKind alu w
    t 10 = w 10 ∧ t 18 = w 18 ∧ t 13 = w 13 ∧ t 11 = w 11 ∧
    t 12 = alu.addWord (w 12) (2^64-160) ∧ t 14 = alu.plus 0 2 ∧
    t 15 = alu.mask (w 11) 64 ∧ t 19 = alu.plus 0 2 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

private theorem DecodeCode.flagResult (code : DecodeCode (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+87) w m)
    (t : Registers)
    (test : runSegment (loadLinked text 0) rv 5 (start+87) w =
      if t 15 = 0 then .tail (address (start+93)) t else .tail (address (start+92)) t)
    (frame : Frame domain v t pc m) (ma : t 10 = v 10) (rd : t 18 = v 11)
    (dest : t 13 = v 13) (row : t 11 = id.toNat) (index : t 12 = kind.toNat-160)
    (two : t 14 = 2) (mode : t 19 = 2) (flag : t 15 = id.toNat &&& 64)
    (long : 160 ≤ kind.toNat) : Decoded text domain s v pc start m kind id.toNat := by
  by_cases zero : id.toNat &&& 64 = 0
  · rw [if_pos (flag.trans zero)] at test
    exact code.resolve (kind := kind) (id := id) image (hit.then_tail image (by decide) test)
      frame ma rd dest row index two (by rw [if_pos zero]; exact mode) long
  rw [if_neg (show t 15 ≠ 0 by rw [flag]; exact zero)] at test
  have next := (hit.then_tail image (by decide) test).then_tail image (by decide) (code.front rv t)
  exact code.resolve (kind := kind) (id := id) image next
    (frame.put 19 (rv.plus 0 7) (by decide)) ma rd dest row index two
    (by rw [if_neg zero]; rfl) long

private theorem DecodeCode.mode (code : DecodeCode (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+87) w m)
    (frame : Frame domain v w pc m) (machine : w 10 = v 10) (reader : w 18 = v 11)
    (dst : w 13 = v 13) (bank : w 11 = id.toNat) (tag : w 12 = kind.toNat)
    (long : 160 ≤ kind.toNat) : Decoded text domain s v pc start m kind id.toNat := by
  have saved (alu : Alu) : Frame domain v (longKind alu w) pc m := by
    unfold longKind
    iterate 4 refine Frame.put ?_ _ _ (by decide)
    exact frame
  obtain ⟨ma, rd, dest, row, index, two, flag, mode⟩ := longFields rv w
  rw [machine] at ma
  rw [reader] at rd
  rw [dst] at dest
  rw [bank] at row flag
  rw [tag, modeIndex long kind.toNat_lt] at index
  exact code.flagResult (kind := kind) (id := id) image hit (longKind rv w) (code.flag rv w)
    (saved rv) ma rd dest row index two mode flag long

private theorem selectedShort (frame : Frame domain v w pc m) (alu : Alu)
    (machine : w 10 = v 10) (reader : w 18 = v 11) (dst : w 13 = v 13) :
    Selected domain v (shortKind alu w) pc m (alu.mask (w 12) 15)
      (alu.shift (alu.plus (w 12) (2^64-64)) 4) := by
  refine ⟨?_, machine, reader, dst, rfl, rfl⟩
  unfold shortKind
  iterate 3 refine Frame.put ?_ _ _ (by decide)
  exact frame

theorem DecodeCode.short (code : DecodeCode (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+9) (put v 2 (base v)) m)
    (frame : Frame domain v (put v 2 (base v)) pc m)
    (tag : v 12 = kind.toNat) (lo : 64 ≤ kind.toNat) (hi : kind.toNat < 160) :
    Decoded text domain s v pc start m kind (kind.toNat%16) := by
  let r := put (put (put v 2 (base v)) 18 (rv.plus (put v 2 (base v) 11) 0)) 11 (rv.plus 0 159)
  have branch := code.branch rv (put v 2 (base v))
  dsimp only at branch
  rw [if_neg (show ¬ r 11 < r 12 by change ¬ 159 < v 12; omega)] at branch
  have next := (hit.then_tail image (by decide) branch).then_tail image (by decide) (code.shortId rv r)
  have kept : Frame domain v r pc m := (frame.put 18 _ (by decide)).put 11 _ (by decide)
  have args := selectedShort kept rv rfl (Nat.mod_eq_of_lt (frame.stack.fits 11)) rfl
  rw [show r 12 = kind.toNat from tag, shortIndex lo hi,
    show rv.mask kind.toNat 15 = kind.toNat%16 from Nat.and_two_pow_sub_one_eq_mod kind.toNat 4] at args
  refine ⟨_, shortKind rv r, ?_, next⟩
  simpa [bankId, opcode, BankSemantics.front, show kind.toNat ≠ 162 by omega, hi] using args

theorem DecodeCode.extended (code : DecodeCode (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+9) (put v 2 (base v)) m)
    (frame : Frame domain v (put v 2 (base v)) pc m)
    (tag : v 12 = kind.toNat) (long : 160 ≤ kind.toNat) (above : v 2 ≤ v 11)
    (mapped : Mapped domain 24 (v 11)) (wire : Mapped domain len p)
    (input : OperandReader (v 11) p len m (id::bs)) :
    Decoded text domain s v pc start (OperandReader.advance (v 11) len (id::bs) 1 m)
      kind id.toNat := by
  let r := put (put (put v 2 (base v)) 18 (rv.plus (put v 2 (base v) 11) 0)) 11 (rv.plus 0 159)
  have branch := code.branch rv (put v 2 (base v))
  dsimp only at branch
  rw [if_pos (show r 11 < r 12 by change 159 < v 12; omega)] at branch
  have here : Link.AtPC text domain s (fuel+3) (start+68) r m :=
    hit.then_tail image (by decide) branch
  let pos := len-(id::bs).length
  let t := put (put r 14 len) 11 pos
  have left := input.remaining
  have := input.fits
  have := input.room
  have := input.range
  have apart := input.separate
  have earlier : pos < len := by unfold pos; simp only [List.length_cons] at *; omega
  have next : Link.AtPC text domain s (fuel+3+3) (start+82) t m := by
    apply here.then_segment image (by decide)
    rw [code.check, show r 18 = v 11 from Nat.mod_eq_of_lt (frame.stack.fits 11),
      show rv.plus (v 11) 8 = v 11+8 from Nat.mod_eq_of_lt (by omega),
      show rv.plus (v 11) 16 = v 11+16 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun i lo hi => mapped i (by omega) (by omega)) input.size ?_
    refine Link.Reaches.load (fun i lo hi => mapped i (by omega) (by omega)) input.pos ?_
    dsimp only
    rw [if_pos (Nat.ne_of_lt earlier)]
    exact Link.Reaches.tail _ _ _ _
  have loaded : Link.AtPC text domain s (fuel+3+3+5) (start+87)
      (readKind rv t p id.toNat) (OperandReader.advance (v 11) len (id::bs) 1 m) := by
    apply next.then_segment image (by decide)
    rw [code.load, show t 18 = v 11 from Nat.mod_eq_of_lt (frame.stack.fits 11), show t 11 = pos from rfl,
      show rv.plus (v 11) 0 = v 11 from Nat.mod_eq_of_lt (by omega),
      show rv.plus (v 11) 16 = v 11+16 from Nat.mod_eq_of_lt (by omega),
      show rv.plus pos 1 = pos+1 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun i lo hi => mapped i lo (by omega)) input.data ?_
    refine Link.Reaches.store rfl ?_
    rw [show rv.plus p pos = p+pos from Nat.mod_eq_of_lt (by omega),
      show rv.plus (p+pos) 0 = p+pos from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun i lo hi => wire i (by omega) (by omega)) ?_
      (Link.Reaches.tail _ _ _ _)
    exact (read_disjoint _ _ _ _ _ _ (by omega)).trans input.head
  refine code.mode (kind := kind) (id := id) image loaded ?_ rfl (Nat.mod_eq_of_lt (frame.stack.fits 11)) rfl rfl tag long
  unfold readKind t r
  iterate 8 refine Frame.put ?_ _ _ (by decide)
  exact frame.keep (fun _ _ => rfl) (fun i _ _ => store_outside _ _ _ _ _ (by omega))

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.BankOp

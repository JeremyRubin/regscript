import ExecSliceDecode
import ExecSliceEntryCode

/-! The compact selector packs the source register into the upper nibble
of byte two. The remaining six bits are the start or the biased length. -/
namespace RegScript.RV64.SailProof.SliceOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open WalkBatch ReleaseSliceFields

variable {text : List Nat} {domain : Nat → Prop} {s : Cpu} {v w : Registers} {m : RAM}
  {slice pc fuel ptr : Nat} {a b : UInt8} {f : Fields} {form : Form} {raw : Bytes}

def field (a b : UInt8) := a.toNat / 16 % 4 * 16 + b.toNat % 16

theorem field_lt (a b : UInt8) : field a b < 64 := by unfold field; omega

theorem field_ge (a b : UInt8) (tag : Extensions.Packing.sliceTag a)
    (high : 128 ≤ a.toNat) : 16 ≤ field a b := by
  have lead : 0 < a.toNat / 16 % 4 :=
    (show ∀ i : Fin 256, Extensions.Packing.sliceTag (UInt8.ofFin i) →
      128 ≤ i.val → 0 < i.val / 16 % 4 by decide +kernel) a.toFin tag high
  unfold field
  omega

def compactFields (a b : UInt8) : Fields :=
  let n := field a b
  let r := b / 16
  if a.toNat < 64 then ⟨n,1,8,r,false,false,false⟩
  else if a.toNat < 128 then ⟨0,n,8,r,false,false,false⟩
  else if a.toNat < 192 then ⟨0,n-15,(n-8)/8,r,false,true,false⟩
  else ⟨0,n-15,n-15,r,false,true,true⟩

def decodeWire (form : Form) (raw : Bytes) : Option Fields :=
  if compact form raw then
    match raw with
    | [a,b] => some (compactFields a b)
    | _ => none
  else ReleaseSliceFields.decode form raw

private theorem pairParts (a b : UInt8) :
    rv.mask (rv.signed 8 a.toNat) 255 = a.toNat ∧
    rv.join (rv.mask b.toNat 15) (rv.mask (rv.signed 8 a.toNat) 48) = field a b ∧
    rv.right b.toNat 4 = (b/16).toNat := by
  have leading : rv.mask (rv.signed 8 a.toNat) 255 = a.toNat ∧
      rv.mask (rv.signed 8 a.toNat) 48 = (a.toNat/16%4) <<< 4 :=
    (show ∀ i : Fin 256, rv.mask (rv.signed 8 i.val) 255 = i.val ∧
      rv.mask (rv.signed 8 i.val) 48 = (i.val/16%4) <<< 4 by decide +kernel) a.toFin
  refine ⟨leading.1, ?_, ?_⟩
  · rw [leading.2, show rv.mask b.toNat 15 = b.toNat%16 from Nat.and_two_pow_sub_one_eq_mod _ 4]
    change _ ||| _ = _
    rw [Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt (by omega : b.toNat%16 < 2^4),
      Nat.shiftLeft_eq]
    rfl
  exact (show ∀ i : Fin 256, rv.right i.val 4 = (UInt8.ofFin i/16).toNat by decide +kernel) b.toFin

private theorem DecodeCode.bitsRun (code : DecodeCode (loadLinked text 0) slice)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (slice+79) w m)
    (live : Tracked domain v w pc m) (tag : w 12 = a.toNat) (n : w 10 = field a b)
    (sel : rv.right (w 11) 4 = (b/16).toNat) (low : a.toNat < 128) :
    ∃ k t, Tracked domain v t pc m ∧ Decoded t (compactFields a b) ∧
      Link.AtPC text domain s k (slice+142) t m := by
  let z := bitRegs rv w
  have held : Tracked domain v z pc m := by
    unfold z bitRegs
    iterate 5 refine Tracked.put ?_ _ _ (by decide)
    exact live
  have step := code.bits rv w
  dsimp only at step
  rw [show bitRegs rv w 16 = 64 from rfl, show bitRegs rv w 12 = a.toNat from tag] at step
  have small := field_lt a b
  have mask : z 15 = rv.minus 0 (rv.ltU a.toNat 64) := by rw [← tag]; rfl
  by_cases tiny : a.toNat < 64
  · rw [if_neg (by omega)] at step
    have next := (hit.then_tail image (by decide) step).then_tail image (by decide) (code.single rv _)
    let r := put z 20 (rv.plus 0 1)
    have done : Tracked domain v (bitFields rv r) pc m := by
      unfold bitFields
      iterate 6 refine Tracked.put ?_ _ _ (by decide)
      exact held.put 20 _ (by decide)
    refine ⟨_, _, done, ?_, next.then_tail image (by decide) (code.bitResult rv _)⟩
    simp only [compactFields, if_pos tiny]
    refine ⟨rfl,rfl,?_,sel,rfl,rfl,rfl,by change (1 : Nat) ≠ 0; decide⟩
    change rv.mask (z 15) (w 10) = field a b
    rw [mask, n, show rv.ltU a.toNat 64 = 1 by simp [rv, sltu, tiny]]
    change (2^64-1) &&& field a b = _
    rw [Nat.and_comm, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega)]
  rw [if_pos (by omega)] at step
  have done : Tracked domain v (bitFields rv z) pc m := by
    unfold bitFields
    iterate 6 refine Tracked.put ?_ _ _ (by decide)
    exact held
  have next := hit.then_tail image (by decide) step
  refine ⟨_, _, done, ?_, next.then_tail image (by decide) (code.bitResult rv _)⟩
  simp only [compactFields, if_neg tiny, if_pos low]
  refine ⟨rfl,?_,?_,sel,rfl,rfl,rfl,by change (1 : Nat) ≠ 0; decide⟩
  · change rv.plus (w 10) 0 = field a b
    rw [n]
    exact Nat.mod_eq_of_lt (by omega)
  change rv.mask (z 15) (w 10) = 0
  rw [mask, show rv.ltU a.toNat 64 = 0 by simp [rv, sltu, tiny]]
  exact Nat.zero_and _

private theorem length_eq (n : Nat) (lo : 16 ≤ n) (hi : n < 64) :
    rv.plus n (2^64-15) = n-15 := by
  simp only [rv, add]
  omega

private theorem width_eq (n : Nat) (lo : 16 ≤ n) (hi : n < 64) :
    rv.shift (rv.plus n (2^64-8)) 3 = (n-8)/8 := by
  have len : rv.plus n (2^64-8) = n-8 := by simp only [rv, add]; omega
  rw [len]
  simp only [rv, srlw, sx, Nat.shiftRight_eq_div_pow, show 2^(3%32) = 8 from rfl,
    Nat.mod_eq_of_lt (by omega : n-8 < 2^32)]
  split <;> omega

private theorem indexedUnit (k : Nat) :
    rv.xor (rv.ltU k 192) 1 = if k < 192 then 0 else 1 := by
  unfold rv
  simp only [sltu]
  split <;> rfl

private theorem indexProjected (op : Alu) (w : Registers) :
    let z := indexedRegs op w
    z 12 = w 12 ∧ z 13 = op.plus 0 191 ∧ z 20 = op.plus (w 10) (2^64-15) ∧
      z 14 = op.ltU (w 12) 192 ∧ z 11 = w 11 ∧ z 10 = w 10 ∧ z 24 = op.plus (z 20) 0 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

private theorem indexLive (op : Alu) (live : Tracked domain v w pc m) :
    Tracked domain v (indexedRegs op w) pc m := by
  unfold indexedRegs
  iterate 4 refine Tracked.put ?_ _ _ (by decide)
  exact live

private theorem widthLive (op : Alu) (live : Tracked domain v w pc m) :
    let t := indexedWidth op w
    Tracked domain v t pc m ∧ t 20 = w 20 ∧ t 11 = w 11 ∧ t 14 = w 14 ∧
      t 24 = op.shift (op.plus (w 10) (2^64-8)) 3 :=
  ⟨(live.put 10 _ (by decide)).put 24 _ (by decide),rfl,rfl,rfl,rfl⟩

private theorem indexFinish {n k : Nat} {r : UInt8} {bytes : Bool}
    (live : Tracked domain v w pc m) (width : w 24 = k) (len : w 20 = n)
    (sel : rv.right (w 11) 4 = r.toNat) (unit : rv.xor (w 14) 1 = bytes.toNat) :
    Tracked domain v (indexedFields rv w) pc m ∧
      Decoded (indexedFields rv w) ⟨0,n,k,r,false,true,bytes⟩ := by
  refine ⟨?_, width,len,rfl,sel,unit,rfl,rfl,by change (1 : Nat) ≠ 0; decide⟩
  unfold indexedFields
  iterate 6 refine Tracked.put ?_ _ _ (by decide)
  exact live

private theorem DecodeCode.indexRun (code : DecodeCode (loadLinked text 0) slice)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (slice+275) w m)
    (live : Tracked domain v w pc m) (tag : w 12 = a.toNat) (n : w 10 = field a b)
    (sel : rv.right (w 11) 4 = (b/16).toNat) (high : 128 ≤ a.toNat)
    (lead : Extensions.Packing.sliceTag a) :
    ∃ k t, Tracked domain v t pc m ∧ Decoded t (compactFields a b) ∧
      Link.AtPC text domain s k (slice+142) t m := by
  have held := indexLive rv live
  have step := code.indexed rv w
  dsimp only at step
  obtain ⟨tagReg, limit, length, unit, reg, count, wide⟩ := indexProjected rv w
  rw [limit, tagReg, tag, show rv.plus 0 191 = 191 from rfl] at step
  have small := field_lt a b
  have lower := field_ge a b lead high
  rw [n, length_eq _ lower small] at length
  rw [tag] at unit
  simp only [compactFields, if_neg (by omega : ¬ a.toNat < 64), if_neg (Nat.not_lt.mpr high)]
  by_cases bits : a.toNat < 192
  · rw [if_neg (by omega)] at step
    have next := (hit.then_tail image (by decide) step).then_tail image (by decide) (code.infer rv _)
    obtain ⟨live', len', reg', unit', narrow⟩ := widthLive rv held
    rw [count,n,width_eq _ lower small] at narrow
    rw [length] at len'
    rw [reg] at reg'
    rw [unit] at unit'
    have bit : rv.xor (indexedWidth rv (indexedRegs rv w) 14) 1 = false.toNat := by
      rw [unit', indexedUnit, if_pos bits]; rfl
    have src : rv.right (indexedWidth rv (indexedRegs rv w) 11) 4 = (b/16).toNat := by
      rw [reg', sel]
    obtain ⟨done, spec⟩ := indexFinish live' narrow len' src bit
    rw [if_pos bits]
    exact ⟨_, _, done, spec, next.then_tail image (by decide) (code.indexedResult rv _)⟩
  rw [if_pos (by omega)] at step
  have next := hit.then_tail image (by decide) step
  rw [length] at wide
  have keep : rv.plus (field a b-15) 0 = field a b-15 := Nat.mod_eq_of_lt (by omega)
  have byte : rv.xor (indexedRegs rv w 14) 1 = true.toNat := by
    rw [unit, indexedUnit, if_neg bits]; rfl
  have src : rv.right (indexedRegs rv w 11) 4 = (b/16).toNat := by rw [reg, sel]
  obtain ⟨done, spec⟩ := indexFinish held (wide.trans keep) length src byte
  rw [if_neg bits]
  exact ⟨_, _, done, spec, next.then_tail image (by decide) (code.indexedResult rv _)⟩

private theorem DecodeCode.compactRun (code : DecodeCode (loadLinked text 0) slice)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (slice+70) w m)
    (live : Tracked domain v w pc m) (status : w 10 = 1)
    (borrow : Borrowed domain (base v) ptr 2 m [a,b])
    (lead : Extensions.Packing.sliceTag a) :
    ∃ k t, Tracked domain v t pc m ∧ Decoded t (compactFields a b) ∧
      Link.AtPC text domain s k (slice+142) t m := by
  let t := pairRegs rv w ptr a.toNat b.toNat
  have held : Tracked domain v t pc m := by
    unfold t pairRegs
    iterate 7 refine Tracked.put ?_ _ _ (by decide)
    exact live
  have check := code.pair w
  rw [status, if_neg (by decide)] at check
  have next : Link.AtPC text domain s (fuel+1+8)
      (if 128 ≤ a.toNat then slice+275 else slice+79) t m := by
    have := borrow.fits
    apply (hit.then_tail image (by decide) check).then_segment image (by decide)
    rw [code.compact, live.buffer]
    refine Link.Reaches.load borrow.slot borrow.pointer ?_
    rw [show rv.plus ptr 0 = ptr+0 from Nat.mod_eq_of_lt (by omega),
      show rv.plus ptr 1 = ptr+1 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun i lo hi => borrow.mapped i (by omega) (by omega))
      (borrow.bytes 0 (by decide) a rfl) ?_
    refine Link.Reaches.load (fun i lo hi => borrow.mapped i (by omega) (by omega))
      (borrow.bytes 1 (by decide) b rfl) ?_
    have sign : rv.signedKey (t 13) < rv.signedKey 0 ↔ 128 ≤ a.toNat := (Slice.tag_bits a).2
    dsimp only
    by_cases high : 128 ≤ a.toNat
    · rw [if_pos (sign.mpr high), if_pos high]; exact Link.Reaches.tail _ _ _ _
    rw [if_neg (mt sign.mp high), if_neg high]; exact Link.Reaches.tail _ _ _ _
  obtain ⟨tag, n, sel⟩ := pairParts a b
  split at next
  · exact code.indexRun image next held tag n sel (by assumption) lead
  exact code.bitsRun image next held tag n sel (by omega)

theorem DecodeCode.wire (code : DecodeCode (loadLinked text 0) slice)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (slice+resume form raw) w m)
    (active : Tracked domain v w pc m) (status : w 10 = 1) (kind : w 19 = formCode form)
    (borrow : Borrowed domain (base v) ptr (spanSize form raw) m raw)
    (decoded : decodeWire form raw = some f) :
    ∃ n t, Tracked domain v t pc m ∧ Decoded t f ∧ Link.AtPC text domain s n (slice+142) t m := by
  unfold resume at hit
  unfold spanSize at borrow
  unfold decodeWire at decoded
  split at decoded
  · rename_i small
    rw [if_pos small] at hit borrow
    split at decoded <;> try contradiction
    cases decoded
    cases form with
    | short => exact code.compactRun image hit active status borrow small
    | _ => simp [SliceOp.compact] at small
  rename_i full
  rw [if_neg full] at hit borrow
  exact code.run image hit active status kind borrow decoded

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.SliceOp

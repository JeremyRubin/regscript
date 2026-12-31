import RegScript.Nano.Admission.HeaderFacts
import RegScript.Extensions.Instructions

namespace RegScript.NanoBase.FlatMarker
open CompiledMerkle ShaMessage Std.Tactic.BVDecide

/-- Unconditional main success families with no operand, independent
of the directory, registers and witness stream. -/
def marker (b : UInt8) := b.toNat/16 = 8 || b.toNat/16 = 15

private def isMarker (b : ByteExpr) : Bit :=
  let hi := .bin b .and (literal 0xf0)
  .bin (same hi (literal 0x80)) .or (same hi (literal 0xf0))

private theorem isMarker_eq (a : BVExpr.Assignment) (b : ByteExpr) :
    flag a (isMarker b) = marker (byte a b) := by
  have bor (x y : Bit) : flag a (.bin x .or y) = (flag a x || flag a y) := by simp [flag]
  have family : ∀ v : Fin 256,
    (((v.val.toUInt8 &&& 240) == 128) ||
     ((v.val.toUInt8 &&& 240) == 240)) = marker v.val.toUInt8 := by decide +kernel
  simp only [isMarker,bor,same_eq]
  simpa [byte,literal] using family (byte a b).toFin

private def ending : Bytes → Bool
  | x::_ => marker x
  | _ => false

private def terminal : List ByteExpr → Bit
  | x::_ => isMarker x
  | _ => .const 0

private theorem terminal_eq (a : BVExpr.Assignment) (xs : List ByteExpr) :
    flag a (terminal xs) = ending (xs.map (byte a)) := by
  cases xs with
  | nil => simp [terminal,ending,flag]
  | cons x _ => exact isMarker_eq a x

private def after : Nat → Bytes → Bool
  | k+1,x::xs => if x.toNat<128 then ending xs else after k xs
  | _,_ => false

private def digits : Nat → List ByteExpr → Bit
  | k+1,x::xs => HeaderFacts.select (.extract 7 1 x) (digits k xs) (terminal xs)
  | _,_ => .const 0

private theorem digits_eq (a : BVExpr.Assignment) (k : Nat) (xs : List ByteExpr) :
    flag a (digits k xs) = after k (xs.map (byte a)) := by
  induction k generalizing xs with
  | zero => simp [digits,after,flag]
  | succ k ih =>
    cases xs with
    | nil => simp [digits,after,flag]
    | cons x xs =>
      have high : flag a (.extract 7 1 x) = decide (128 ≤ (byte a x).toNat) := by
        have all : ∀ b : Fin 256, (b.val.toUInt8.toBitVec.extractLsb' 7 1).getLsbD 0 =
            decide (128 ≤ b.val) := by decide +kernel
        simpa [flag,byte] using all (byte a x).toFin
      unfold digits flag
      rw [HeaderFacts.select_eq,high]
      by_cases small : (byte a x).toNat<128
      · simpa only [Nat.not_le_of_gt small,decide_false,Bool.false_eq_true,if_false,
          List.map_cons,after,small,if_true,flag] using terminal_eq a xs
      · simpa only [Nat.le_of_not_lt small,decide_true,if_true,
          List.map_cons,after,small,if_false,flag] using ih xs

def accepts : Bytes → Bool
  | [] => false
  | b::xs => if b=0 then ending xs else if b=128 then after 4 xs else false

def check : List ByteExpr → Bit
  | [] => .const 0
  | b::xs => HeaderFacts.select (same b (literal 0)) (terminal xs)
      (band (same b (literal 128)) (digits 4 xs))

theorem check_eq (a : BVExpr.Assignment) (xs : List ByteExpr) :
    flag a (check xs) = accepts (xs.map (byte a)) := by
  cases xs with
  | nil => simp [check,accepts,flag]
  | cons b xs =>
    unfold check flag
    rw [HeaderFacts.select_eq,same_eq]
    change (if byte a b == 0 then (terminal xs).eval a else
      (band (same b (literal 128)) (digits 4 xs)).eval a).getLsbD 0 = _
    by_cases z : byte a b = 0
    · simpa [z,accepts,flag] using terminal_eq a xs
    · simp only [beq_iff_eq,z,if_false,List.map_cons,accepts]
      change flag a (band (same b (literal 128)) (digits 4 xs)) = _
      rw [band_eq,same_eq,digits_eq]
      change ((byte a b == 128) && after 4 (xs.map (byte a))) = _
      by_cases marked : byte a b = 128 <;> simp [marked]

private theorem after_suffix (src : Bytes) (fuel n : Nat) (tail : List Compute.Byte)
    (ok : Compute.readUleb fuel (src.map UInt8.toFin) = some (n,tail)) :
    after fuel src = ending (tail.map UInt8.ofFin) := by
  induction fuel generalizing src n with
  | zero => contradiction
  | succ fuel ih =>
    cases src with
    | nil => contradiction
    | cons x xs =>
      simp only [List.map_cons,Compute.readUleb,UInt8.toFin_val] at ok
      by_cases small : x.toNat<128
      · simp [small] at ok
        obtain ⟨rfl,rfl⟩ := ok
        simp [after,small,List.map_map,Function.comp_def]
      · simp only [small,if_false,bind] at ok
        cases parse : Compute.readUleb fuel (xs.map UInt8.toFin) with
        | none => simp [parse] at ok
        | some pair =>
          obtain ⟨v,endBytes⟩ := pair
          simp only [parse,Option.bind_some] at ok
          split at ok
          · contradiction
          · cases ok; simpa [after,small] using ih xs v parse

private theorem header (bs : Bytes) (hdr : Compute.Header) (tail : List Compute.Byte)
    (ok : Compute.readHeader (bs.map UInt8.toFin) = some (hdr,tail)) (yes : accepts bs) :
    hdr.banks = 0 ∧ hdr.routines = 0 ∧ ending (tail.map UInt8.ofFin) := by
  cases bs with
  | nil => contradiction
  | cons b bs =>
    by_cases plain : b=0
    · subst b
      change some (⟨0,0,none⟩,bs.map UInt8.toFin) = some (hdr,tail) at ok
      cases ok
      simpa [List.map_map,Function.comp_def,accepts] using yes
    · have declared : b=128 := by
        by_cases marked : b=128
        · exact marked
        · simp [accepts,plain,marked] at yes
      subst b
      change after 4 bs = true at yes
      simp only [List.map_cons,Compute.readHeader,
        show ¬(128 : UInt8).toFin.val<128 by decide, if_false,bind] at ok
      cases h : Compute.readUleb 4 (bs.map UInt8.toFin) with
      | none => simp [h] at ok
      | some p =>
        obtain ⟨amount,rest⟩ := p
        simp only [h,Option.bind_some] at ok
        split at ok
        · contradiction
        · change some (⟨0,0,some amount⟩,rest) = some (hdr,tail) at ok
          cases ok
          exact ⟨rfl,rfl,(after_suffix bs 4 amount tail h) ▸ yes⟩

private theorem marker_frame (d : ReleaseDirectory.Directory) (x : UInt8) (xs : Bytes)
    (yes : marker x) :
    ReleaseControl.frame d none 0 x xs = some (.ordinary .success) ∧
    Extensions.reader d none 0 x xs = some (.ordinary .success) := by
  have noOp : Extensions.opcode x xs = none := by
    have table : ∀ b : Fin 256, marker b.val.toUInt8 →
        Extensions.opcode b.val.toUInt8 [] = none := by decide +kernel
    have hit : Extensions.opcode x [] = none := by simpa using table x.toFin (by simpa using yes)
    simp only [marker, Bool.or_eq_true, decide_eq_true_eq] at yes
    have same : Extensions.opcode x xs = Extensions.opcode x [] := by
      unfold Extensions.opcode
      simp only [if_neg (show x.toNat / 16 ≠ 11 by omega), if_neg (show x.toNat / 16 ≠ 2 by omega)]
    exact same.trans hit
  have plain : x ≠ 0x5c ∧ x ≠ 0x5e ∧ x ≠ 0x5d ∧ x ≠ 0x53 := by
    repeat' apply And.intro
    all_goals intro eq; subst x; contradiction
  rw [Extensions.reader,noOp]
  simp only [marker, Bool.or_eq_true, decide_eq_true_eq] at yes
  rcases yes with fam | fam <;> simp [ReleaseControl.frame,Wire.frame,fam,plain]

/-- The zero-bank, zero-routine header is followed immediately by main.
Only families that terminate both frame readers qualify. -/
theorem sound (bs : Bytes) (hdr : Compute.Header) (tail : List Compute.Byte)
    (ok : Compute.readHeader (bs.map UInt8.toFin) = some (hdr,tail)) (yes : accepts bs) :
    ∃ main, let d : ReleaseDirectory.Directory :=
      ⟨hdr,[],0,[],main,(bs.length-main.length,[]),[],[]⟩
      ReleaseDirectory.parse bs = some (d,0) ∧ ReleaseControl.scan d none main = .success ∧
      ReleaseControl.scan d none main Extensions.reader = .success := by
  obtain ⟨banks,routines,done⟩ := header bs hdr tail ok yes
  cases tail with
  | nil => contradiction
  | cons x xs =>
    refine ⟨(x::xs).map UInt8.ofFin,?_,?_⟩
    · simp [ReleaseDirectory.parse,ReleaseDirectory.layout,ok,banks,routines,ReleaseDirectory.bankTable,
        ReleaseDirectory.lengths,ReleaseDirectory.splitBodies,ReleaseDirectory.bytes,ReleaseDirectory.positions,guard]
    · have hit (d : ReleaseDirectory.Directory) := marker_frame d (UInt8.ofFin x) (xs.map UInt8.ofFin) done
      simp only [ReleaseControl.scan,List.map_cons,List.length_cons,ReleaseControl.scanRange,
        fun d => (hit d).1, fun d => (hit d).2, and_self]

#guard accepts [0,0xf0]
#guard accepts [128,1,0x80]
#guard !accepts [0,0x20,0xff,16]
#guard !accepts [0,0,0xf0]

end RegScript.NanoBase.FlatMarker

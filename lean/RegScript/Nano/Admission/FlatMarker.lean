import RegScript.Nano.Admission.HeaderFacts
import RegScript.ReleaseInterpreter

namespace RegScript.NanoBase.FlatMarker
open CompiledMerkle ShaMessage Std.Tactic.BVDecide

/-- Unconditional main success families with no operand, independent
of the directory, registers and witness stream. -/
def marker (b : UInt8) := b.toNat/16 = 2 || b.toNat/16 = 8 || b.toNat/16 = 15

private def isMarker (b : ByteExpr) : Bit :=
  let hi := .bin b .and (literal 0xf0)
  .bin (.bin (same hi (literal 0x20)) .or (same hi (literal 0x80))) .or (same hi (literal 0xf0))

private theorem isMarker_eq (a : BVExpr.Assignment) (b : ByteExpr) :
    flag a (isMarker b) = marker (byte a b) := by
  have bor (x y : Bit) : flag a (.bin x .or y) = (flag a x || flag a y) := by simp [flag]
  have family : ∀ v : Fin 256,
    (((v.val.toUInt8 &&& 240) == 32) || ((v.val.toUInt8 &&& 240) == 128) ||
     ((v.val.toUInt8 &&& 240) == 240)) = marker v.val.toUInt8 := by decide +kernel
  simp only [isMarker,bor,same_eq]
  simpa [byte,literal] using family (byte a b).toFin

private def ending : Bytes → Bool
  | c::x::_ => (c==0) && marker x
  | _ => false

private def terminal : List ByteExpr → Bit
  | c::x::_ => band (same c (literal 0)) (isMarker x)
  | _ => .const 0

private theorem terminal_eq (a : BVExpr.Assignment) (xs : List ByteExpr) :
    flag a (terminal xs) = ending (xs.map (byte a)) := by
  rcases xs with _|⟨c,_|⟨x,xs⟩⟩
  · simp [terminal,ending,flag]
  · simp [terminal,ending,flag]
  · simp only [terminal,band_eq,same_eq,isMarker_eq,List.map_cons,ending]; rfl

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
    hdr.banks = 0 ∧ ending (tail.map UInt8.ofFin) := by
  cases bs with
  | nil => contradiction
  | cons b bs =>
    by_cases plain : b=0
    · subst b
      simp only [accepts,if_true] at yes
      simp only [List.map_cons,Compute.readHeader] at ok
      have fact : ((0 : UInt8).toFin.val % 128 > 64) = False := by decide
      simp only [fact,if_false,show (0 : UInt8).toFin.val<128 by decide,if_true] at ok
      split at ok
      · contradiction
      · cases ok; simpa [List.map_map,Function.comp_def] using yes
    · have declared : b=128 := by
        by_cases marked : b=128
        · exact marked
        · simp [accepts,plain,marked] at yes
      subst b
      simp only [accepts,show (128 : UInt8) ≠ 0 by decide,if_false,if_true] at yes
      simp only [List.map_cons,Compute.readHeader] at ok
      simp only [show ¬(128 : UInt8).toFin.val%128>64 by decide,show ¬(128 : UInt8).toFin.val<128 by decide,
        if_false,bind] at ok
      cases h : Compute.readUleb 4 (bs.map UInt8.toFin) with
      | none => simp [h] at ok
      | some p =>
        obtain ⟨amount,rest⟩ := p
        simp only [h,Option.bind_some] at ok
        split at ok
        · contradiction
        · have afterOk := after_suffix bs 4 amount rest h
          cases ok; exact ⟨rfl,afterOk ▸ yes⟩

/-- On an authenticated program, a match certifies a real release
directory with no declarations, zero directory debit and an early
success in main, irrespective of the suffix following the marker. -/
theorem sound (bs : Bytes) (hdr : Compute.Header) (tail : List Compute.Byte)
    (ok : Compute.readHeader (bs.map UInt8.toFin) = some (hdr,tail)) (yes : accepts bs) :
    ∃ main, let d : ReleaseDirectory.Directory := ⟨hdr,[],0,[],main,(bs.length-main.length,[])⟩
      ReleaseDirectory.parse bs = some (d,0) ∧ ReleaseControl.scan d false main = .success := by
  obtain ⟨banks,done⟩ := header bs hdr tail ok yes
  rcases tail with _|⟨c,_|⟨x,xs⟩⟩
  · contradiction
  · simp [ending] at done
  · by_cases zero : UInt8.ofFin c=0
    · have markerOk : marker (UInt8.ofFin x) := by simpa [ending,zero] using done
      have cZero : c = 0 := by simpa using congrArg UInt8.toFin zero
      subst c
      refine ⟨(x::xs).map UInt8.ofFin,?_,?_⟩
      · have count : Header.readU32 (0::x::xs) = some (0,x::xs) := rfl
        simp [ReleaseDirectory.parse,ReleaseDirectory.layout,ok,banks,ReleaseDirectory.bankTable,
          count,ReleaseDirectory.lengths,ReleaseDirectory.splitBodies,ReleaseDirectory.bytes,ReleaseDirectory.positions,guard]
      · simp only [marker,Bool.or_eq_true,decide_eq_true_eq] at markerOk
        change (x.val/16 = 2 ∨ x.val/16 = 8) ∨ x.val/16 = 15 at markerOk
        rcases markerOk with (family|family)|family <;>
          simp [ReleaseControl.scan,ReleaseControl.scanRange,ReleaseControl.frame,Wire.frame,family]
    · simp [ending,zero] at done

end RegScript.NanoBase.FlatMarker

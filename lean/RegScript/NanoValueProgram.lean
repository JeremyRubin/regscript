import RegScript.Nano.Bank.Codec
import RegScript.Nano.Encoding.ByteOutput
import RegScript.Nano.Admission.HeaderFacts

namespace RegScript.NanoBase.ValueProgram
open Std.Tactic.BVDecide ShaMessage CompiledMerkle

/-- Registers and bank transfer slots have identical physical layouts.
A present empty value has its live bit set and a zero length. -/
abbrev Width := BankProgram.bits 520
abbrev Row := BVExpr Width

def make (size : BVExpr 10) (bytes : BVExpr 4160) : Row :=
  .append bytes (.append size (.const 1#1) rfl) rfl

def length (v : Row) : BVExpr 10 := .extract 1 10 v
def present (v : Row) : Bit := .extract 0 1 v
def atByte (v : Row) (i : Nat) : ByteExpr := .extract (11+8*i) 8 v

def read (v : BitVec Width) : Bytes :=
  List.ofFn fun i : Fin (v.extractLsb' 1 10).toNat => ⟨v.extractLsb' (11+8*i.val) 8⟩

/-- The directory owns bank occupancy. A byte-producing opcode may set
this bit independently of the incoming register's physical padding. -/
def withPresence (b : Bit) (x : Row) : Row := .append (.extract 1 4170 x) b rfl

theorem presence_eq (b : Bit) (x : Row) (a : BVExpr.Assignment) :
    ((withPresence b x).eval a).getLsbD 0=flag a b := by
  change ((x.eval a).extractLsb' 1 4170 ++ b.eval a).getLsbD 0=_
  rw [BitVec.getLsbD_append (x:=(x.eval a).extractLsb' 1 4170) (y:=b.eval a),if_pos (by decide)];rfl

theorem read_withPresence (b : Bit) (x : Row) (a : BVExpr.Assignment) :
    read ((withPresence b x).eval a)=read (x.eval a) := by
  let v := (withPresence b x).eval a
  have bits (j : Nat) (lo : 0<j) (hi : j<4171) : v.getLsbD j=(x.eval a).getLsbD j := by
    change ((x.eval a).extractLsb' 1 4170 ++ b.eval a).getLsbD j=_
    rw [BitVec.getLsbD_append (x:=(x.eval a).extractLsb' 1 4170) (y:=b.eval a),if_neg (by omega),BitVec.getLsbD_extractLsb',show 1+(j-1)=j by omega]
    simp [show j-1<4170 by omega]
  have payload (j k : Nat) (pos : 0<j) : v.extractLsb' j k=(x.eval a).extractLsb' j k := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_extractLsb',hi,decide_true,Bool.true_and]
    by_cases room : j+i<4171
    · exact bits _ (by omega) room
    · simp [BitVec.getLsbD_of_ge _ _ (show Width≤j+i by change 4171≤_;omega)]
  change read v=_
  apply List.ext_getElem
  · simp only [ValueProgram.read,List.length_ofFn,payload 1 10 (by decide)]
  · intro i _ _
    simp only [ValueProgram.read,List.getElem_ofFn]
    exact congrArg UInt8.ofBitVec (payload _ 8 (by omega))

def fixed (xs : List ByteExpr) : Row :=
  make (.const (BitVec.ofNat 10 xs.length)) (.extract 0 4160 (ByteOutput.pack xs))

def literal (bs : Bytes) : Row := fixed (bs.map ShaMessage.literal)

theorem length_make (a : BVExpr.Assignment) (n : BVExpr 10) (p : BVExpr 4160) :
    (length (make n p)).eval a = n.eval a := by
  change ((p.eval a ++ (n.eval a ++ 1#1)).extractLsb' 1 10) = _
  rw [BitVec.extractLsb'_append_eq_of_add_le (by decide),BitVec.extractLsb'_append_eq_left]

theorem present_make (a : BVExpr.Assignment) (n : BVExpr 10) (p : BVExpr 4160) :
    flag a (present (make n p)) = true := by
  change ((p.eval a ++ (n.eval a ++ 1#1)).extractLsb' 0 1).getLsbD 0 = _
  rw [BitVec.extractLsb'_append_eq_of_add_le (by decide),BitVec.extractLsb'_append_eq_right]
  decide

theorem length_read (v : Row) (a : BVExpr.Assignment) :
    (read (v.eval a)).length = ((length v).eval a).toNat := by simp [read,length]

private theorem fixed_byte (xs : List ByteExpr) (i : Nat) (hi : i < xs.length)
    (fits : xs.length ≤ 520) (a : BVExpr.Assignment) :
    byte a (atByte (fixed xs) i) = byte a xs[i] := by
  apply UInt8.toBitVec_inj.mp
  change (((((ByteOutput.pack xs).eval a).extractLsb' 0 4160) ++
    (BitVec.ofNat 10 xs.length ++ 1#1)).extractLsb' (11+8*i) 8) = _
  rw [BitVec.extractLsb'_append_eq_of_le (by omega)]
  rw [show 11+8*i-11 = 8*i by omega, BitVec.extractLsb'_extractLsb'_of_le (by omega)]
  have pick := congrArg (fun ys : Bytes => ys[i]?.getD 0) (ByteOutput.read_eq xs a)
  simpa [ByteOutput.read,List.getElem?_ofFn,hi,byte] using congrArg UInt8.toBitVec pick

theorem fixed_eq (xs : List ByteExpr) (a : BVExpr.Assignment) (fits : xs.length ≤ 520) :
    read ((fixed xs).eval a) = xs.map (byte a) := by
  have size : ((length (fixed xs)).eval a).toNat = xs.length := by
    rw [fixed,length_make,BVExpr.eval_const,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  apply List.ext_getElem
  · simp [length_read,size]
  · intro i _ hi
    have inside : i < xs.length := by simpa using hi
    simpa only [read,List.getElem_ofFn,List.getElem_map,byte,atByte,BVExpr.eval_extract] using fixed_byte xs i inside fits a

theorem literal_eq (xs : Bytes) (a : BVExpr.Assignment) (fits : xs.length ≤ 520) :
    read ((literal xs).eval a) = xs := by
  rw [literal,fixed_eq _ _ (by simpa)]
  simp [List.map_map,Function.comp_def,byte,ShaMessage.literal]

/-- The live length determines which payload bytes belong to a value.
Unused bytes in an incoming register can have arbitrary contents. -/
theorem read_at (v : Row) (a : BVExpr.Assignment) (i : Nat) (hi : i < (read (v.eval a)).length) :
    (read (v.eval a))[i] = byte a (atByte v i) := by
  simp only [read,List.getElem_ofFn,byte,atByte,BVExpr.eval_extract]

def sized (size : BVExpr 10) (bytes : Fin 520 → ByteExpr) : Row :=
  make size (.extract 0 4160 (ByteOutput.pack (List.ofFn bytes)))

theorem sized_eq (size : BVExpr 10) (bytes : Fin 520 → ByteExpr) (a : BVExpr.Assignment)
    (fit : (size.eval a).toNat ≤ 520) :
    read ((sized size bytes).eval a) = (List.ofFn fun i => byte a (bytes i)).take (size.eval a).toNat := by
  have extent : (read ((sized size bytes).eval a)).length = (size.eval a).toNat := by
    rw [length_read,sized,length_make]
  apply List.ext_getElem
  · simpa only [extent,List.length_take,List.length_ofFn] using (Nat.min_eq_left fit).symm
  · intro i hi hr
    have inside : i < 520 := Nat.lt_of_lt_of_le (extent ▸ hi) fit
    rw [read_at _ _ _ hi,List.getElem_take,List.getElem_ofFn]
    change byte a (atByte (make size _) i) = _
    have clean (n : BVExpr 10) (p : BVExpr 4160) :
        byte a (atByte (make n p) i) = UInt8.ofBitVec ((p.eval a).extractLsb' (8*i) 8) := by
      apply UInt8.toBitVec_inj.mp
      change (p.eval a ++ (n.eval a ++ 1#1)).extractLsb' (11+8*i) 8 = _
      rw [BitVec.extractLsb'_append_eq_of_le (by omega)]
      congr 1; omega
    have pick := fixed_byte (List.ofFn bytes) i (by simpa only [List.length_ofFn] using inside)
      (by rw [List.length_ofFn]; exact Nat.le_refl _) a
    rw [clean]
    simpa only [fixed,clean,List.getElem_ofFn] using pick

/-- Read a live bank or register row directly into the value interface. -/
def fromFrame (f : Fin Width → Bool) : BitVec Width :=
  (BitVec.ofBoolListLE (List.ofFn f)).cast (by simp)

theorem fromFrame_bit (f : Fin Width → Bool) (i : Fin Width) :
    (fromFrame f).getLsbD i.val = f i := by
  simp only [fromFrame,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,
    List.getElem?_ofFn,i.isLt,dite_true,Option.getD_some]

private theorem field_frame (f : Fin Width → Bool) (start bits : Nat) :
    ((fromFrame f).extractLsb' start bits).toNat = BankProgram.field (b:=520) f start bits := by
  let v := (fromFrame f).extractLsb' start bits
  have field := BankProgram.field_eq (b:=520) f start bits v.toNat (by
    intro i hi
    change _ = v.getLsbD i
    simp only [v,BitVec.getLsbD_extractLsb',hi,decide_true,Bool.true_and]
    split <;> rename_i inside
    · exact (fromFrame_bit f ⟨_,inside⟩).symm
    · exact (BitVec.getLsbD_of_ge _ _ (Nat.le_of_not_lt inside)).symm)
  exact (field.trans (Nat.mod_eq_of_lt v.isLt)).symm

theorem read_frame (f : Fin Width → Bool) : read (fromFrame f) = BankProgram.decodeRow 520 f := by
  have size := field_frame f 1 10
  apply List.ext_getElem
  · simpa [read,BankProgram.decodeRow] using size
  · intro i _ _
    simp only [read,BankProgram.decodeRow,List.getElem_ofFn]
    apply UInt8.toNat_inj.mp
    have part := field_frame f (11+8*i) 8
    exact part.trans (UInt8.toNat_ofNat_of_lt' (part ▸ (BitVec.extractLsb' (11+8*i) 8 (fromFrame f)).isLt)).symm

theorem read_bank (xs : Bytes) (fits : xs.length ≤ 520) :
    read (fromFrame (BankProgram.encodeValue 520 xs)) = xs :=
  (read_frame _).trans (BankProgram.decode_encode _ _ fits fits)

end RegScript.NanoBase.ValueProgram

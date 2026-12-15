import RegScript.NanoSignedRead

namespace RegScript.NanoBase.RowEncoding
open Std.Tactic.BVDecide CompiledMerkle ValueProgram ShaMessage RowWord

inductive Format where | signed | little | big
inductive Op where | compact | pack (fmt : Format) | unpack (fmt : Format)

def Format.code : Format → UInt8 | .signed => 0 | .little => 1 | .big => 2

def result (op : Op) (xs : Bytes) : Option Bytes := do
  match op with
  | .compact => guard (xs.length=8);return ReleaseWords.compact (VM.unsigned xs).toUInt64
  | .pack fmt => guard (xs.length=8);ReleaseWords.pack fmt.code (VM.unsigned xs).toUInt64
  | .unpack fmt => return ReleaseWords.word (← ReleaseWords.unpack fmt.code xs).toNat

def live (x : Row) (n : Nat) : List ByteExpr := List.ofFn fun i : Fin n => atByte x i.val

theorem live_eq (x : Row) (n : Nat) (a : BVExpr.Assignment) (size : (read (x.eval a)).length=n) :
    (live x n).map (byte a)=read (x.eval a) := by
  apply List.ext_getElem (by simp [live,size])
  intro i _ hi
  rw [read_at x a i hi]
  simp [live]

private def sameSize (x : Row) (n : Nat) : Bit :=
  RowWord.zero (.extract 0 64 (.bin (length x) .xor (.const (BitVec.ofNat 10 n))))

private theorem sameSize_eq (x : Row) (n : Nat) (a : BVExpr.Assignment) (small : n<1024) :
    flag a (sameSize x n)=decide ((read (x.eval a)).length=n) := by
  rw [sameSize,zero_eq,length_read]
  have eqv (u v : BitVec 10) : ((u^^^v).extractLsb' 0 64).toNat=0 ↔ u=v := by
    rw [show (0:Nat)=(0#64).toNat from rfl,BitVec.toNat_inj]
    bv_decide
  simp only [BVExpr.eval_extract,BVExpr.eval_bin,BVBinOp.eval_xor,BVExpr.eval_const,eqv,←BitVec.toNat_inj,
    BitVec.toNat_ofNat,Nat.mod_eq_of_lt small]

private def accepts (condition : Bit) (x : Row) : Row := .append (.extract 1 4170 x) condition rfl

private def canonical (xs : List ByteExpr) (x : Row) : Bit :=
  band (sameSize x xs.length) (equal xs (live x xs.length))

private theorem canonical_eq (xs : List ByteExpr) (x : Row) (a : BVExpr.Assignment) (small : xs.length≤9) :
    flag a (canonical xs x)=((xs.map (byte a))==read (x.eval a)) := by
  rw [canonical,band_eq,sameSize_eq _ _ _ (by omega),equal_eq]
  by_cases fit : (read (x.eval a)).length=xs.length
  · simp [fit,live_eq x xs.length a fit]
  · have diff : xs.map (byte a)≠read (x.eval a) := fun e => fit (by simpa using (congrArg List.length e).symm)
    simp [fit,diff]

private def packWord (f : Format) (w : Word) : Row :=
  match f with
  | .signed => signed w
  | .little => magnitude w 8
  | .big => ValueBytes.reverse (magnitude w 8)

private theorem packWord_eq (f : Format) (w : Word) (a : BVExpr.Assignment) :
    some (read ((packWord f w).eval a))=ReleaseWords.pack f.code (UInt64.ofBitVec (w.eval a)) := by
  have small := (w.eval a).isLt
  have mag := magnitude_eq w a 8 (by decide) small
  cases f with
  | signed => exact congrArg some (signed_eq w a)
  | little => exact congrArg some mag
  | big =>
    change some (read ((ValueBytes.reverse _).eval a))=some _
    have fits := magLength (w.eval a).toNat 8 small
    rw [ValueBytes.reverse_eq _ _ (by rw [mag];omega),mag]
    rfl

def build (op : Op) (x : Row) (n : Nat) : Row :=
  let xs := live x n
  match op with
  | .compact => if n=8 then accepts (.const 1) (compact (input x)) else .const 0
  | .pack f => if n=8 then accepts (.const 1) (packWord f (input x)) else .const 0
  | .unpack .signed =>
    if n≤9 then
      let d := decodeSigned xs
      accepts (band d.accept (canonical xs (signed d.value))) (ValueALU.word d.value)
    else .const 0
  | .unpack f =>
    if n≤8 then accepts (.const 1) (ValueALU.word (input (fixed (match f with | .little => xs.reverse | _ => xs)))) else .const 0

def observe (x : BitVec Width) : Option Bytes := if x.getLsbD 0 then some (read x) else none

private theorem observeZero (a : BVExpr.Assignment) : observe ((BVExpr.const (0:BitVec Width)).eval a)=none := by
  simp [observe]

private theorem observeAccepts (b : Bit) (x : Row) (a : BVExpr.Assignment) :
    observe ((accepts b x).eval a)=if flag a b then some (read (x.eval a)) else none := by
  let v := (accepts b x).eval a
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
  have low : v.getLsbD 0=flag a b := by
    change ((x.eval a).extractLsb' 1 4170 ++ b.eval a).getLsbD 0=_
    rw [BitVec.getLsbD_append (x:=(x.eval a).extractLsb' 1 4170) (y:=b.eval a),if_pos (by decide)];rfl
  have same : ValueProgram.read v=ValueProgram.read (x.eval a) := by
    apply List.ext_getElem
    · simp only [ValueProgram.read,List.length_ofFn,payload 1 10 (by decide)]
    · intro i _ _
      simp only [ValueProgram.read,List.getElem_ofFn]
      exact congrArg UInt8.ofBitVec (payload _ 8 (by omega))
  change (if v.getLsbD 0 then some (ValueProgram.read v) else none)=_
  rw [low,same]

private theorem packedLive (x : Row) (a : BVExpr.Assignment) (fit : (read (x.eval a)).length≤8) :
    UInt64.ofBitVec ((input x).eval a)=(VM.unsigned (read (x.eval a))).toUInt64 := by
  rw [input_eq,List.take_of_length_le fit];rfl

theorem build_eq (op : Op) (x : Row) (n : Nat) (a : BVExpr.Assignment) (size : (read (x.eval a)).length=n) :
    observe ((build op x n).eval a)=result op (read (x.eval a)) := by
  let xs := read (x.eval a)
  have liveBytes := live_eq x n a size
  have len : xs.length=n := size
  cases op with
  | compact =>
    by_cases ok : n=8
    · rw [build,if_pos ok,observeAccepts,compact_eq,packedLive _ _ (by omega)]
      simp [result,size,ok,flag,guard]
    · simp [build,ok,observe,result,size,guard,failure]
  | pack fmt =>
    by_cases ok : n=8
    · rw [build,if_pos ok,observeAccepts,show flag a (.const 1)=true from by simp [flag],if_pos rfl,packWord_eq,packedLive _ _ (by omega)]
      simp [result,size,ok,guard]
    · simp [build,ok,observe,result,size,guard,failure]
  | unpack fmt =>
    cases fmt with
    | signed =>
      by_cases small : n≤9
      · let d := decodeSigned (live x n)
        let num := UInt64.ofBitVec (d.value.eval a)
        have decoded : d.get a = VM.CPolicyWord.decodeBits xs := (decodeSigned_eq _ _).trans (by rw [liveBytes])
        rw [build,if_pos small,observeAccepts,band_eq,canonical_eq _ _ _ (by simpa [live] using small),liveBytes,signed_eq,ValueALU.word_eq]
        change (if flag a d.accept && (xs == VM.CPolicyEncode.encodeBits num) then some (ReleaseWords.word num.toNat) else none)=_
        unfold result ReleaseWords.unpack Format.code
        change _ = (do let y ← (do let z ← VM.CPolicyWord.decodeBits xs;guard (xs=VM.CPolicyEncode.encodeBits z);pure z);pure (ReleaseWords.word y.toNat))
        rw [←decoded,Decoded.get]
        cases h : flag a d.accept <;> by_cases same : xs=VM.CPolicyEncode.encodeBits num <;> simp [same,num,guard,failure]
      · simp [build,small,observe,result,ReleaseWords.unpack,Format.code,VM.CPolicyWord.decodeBits,size]
    | little | big =>
      by_cases ok : n≤8
      · simp only [build,ok,if_true,observeAccepts,show flag a (.const 1)=true from by simp [flag],ValueALU.word_eq]
        all_goals
          rw [input_eq,BitVec.toNat_ofNat,fixed_eq _ _ (by simp [live];omega)]
          simp [List.map_reverse,liveBytes,result,Format.code,ReleaseWords.unpack,guard,size,ok,
            List.take_of_length_le (show (read (x.eval a)).length≤8 by omega),
            List.take_of_length_le (show (read (x.eval a)).reverse.length≤8 by simpa [size] using ok)]
      · simp [build,ok,observe,result,ReleaseWords.unpack,Format.code,size,guard,failure]

end RegScript.NanoBase.RowEncoding

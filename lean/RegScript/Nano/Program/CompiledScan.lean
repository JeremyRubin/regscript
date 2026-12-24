import RegScript.Nano.Encoding.UlebSelect
import RegScript.Nano.Circuit.Compile
import RegScript.CPolicyFrame
import RegScript.Nano.Control.Frame
import RegScript.FrameGeometry
import RegScript.Nano.Circuit.Wiring

/-! Compile a bounded wire scan to a single bit-register body. Input rows
hold bytes in reverse wire order. A second row bank stores the result of
starting at each possible instruction boundary. Later boundaries are ready
before earlier instructions consult them; the input never selects code at
compile time. -/
namespace RegScript.NanoBase.CompiledScan
open Compile

abbrev File (rows : Nat) := Fin rows → UInt8

def bits (s : File rows) : Compile.State rows 8 :=
  fun r i => (s r).toBitVec.getLsbD i.val

/-- One observation either yields an immediate outcome, follows an
already-scanned boundary, or consults a byte at a known input row. -/
private inductive Decision (rows : Nat) where
  | value (v : UInt8)
  | follow (r : Fin rows)
  | inspect (r : Fin rows) (i : Fin 8) (yes no : Decision rows)

private def answer (s : File rows) : Decision rows → UInt8
  | .value v => v
  | .follow r => s r
  | .inspect r i yes no => if (s r).toBitVec.getLsbD i then answer s yes else answer s no

private def emit (dst : Fin rows) : Decision rows → Program rows 8
  | .value v => .set dst (.literal v.toBitVec)
  | .follow r => .set dst (.copy r)
  | .inspect r i yes no => .branch (r,i) (emit dst yes) (emit dst no)

private def put (s : File rows) (r : Fin rows) (v : UInt8) : File rows :=
  fun q => if q = r then v else s q

private theorem emit_eq (dst : Fin rows) (s : File rows) (d : Decision rows) :
    eval (emit dst d) (pack (bits s)) = some (pack (bits (put s dst (answer s d)))) := by
  induction d with
  | value v =>
    simp only [emit,eval,view_pack,answer]
    congr 2
    funext r i
    change (if r = dst then v.toBitVec.getLsbD i else (s r).toBitVec.getLsbD i) = _
    by_cases same : r = dst <;> simp [bits,put,same]
  | follow src =>
    simp only [emit,eval,view_pack,answer]
    congr 2
    funext r i
    change (if r = dst then (s src).toBitVec.getLsbD i else (s r).toBitVec.getLsbD i) = _
    by_cases same : r = dst <;> simp [bits,put,same]
  | inspect r i yes no ihY ihN =>
    simp only [emit,eval,view_pack,bits,answer]
    split <;> assumption

/-- Status bytes: 0 invalid, 1 complete, 2 early success, 3 needs
structural decoding of a policy or REPEAT frame. -/
private def inRow (n : Nat) (i : Fin n) : Fin (2*n+1) := ⟨i, by omega⟩
private def outRow (n i : Nat) (h : i ≤ n) : Fin (2*n+1) := ⟨n+i, by omega⟩

private def next (i : Fin n) (width : Nat) : Decision (2*n+1) :=
  if width ≤ i.val then .follow (outRow n (i.val-width) (by omega)) else .value 0

/-- Drop whole subtrees of the byte dispatch when even the smallest
value with that prefix would exceed the enclosing operand range. -/
private def lookup (r : Fin rows) (max : Nat) (entry : Nat → Decision rows) :
    List (Fin 8) → Nat → Decision rows
  | [], base => if base ≤ max then entry base else .value 0
  | i::is, base =>
    if max < base * 2^(is.length+1) then .value 0 else
      .inspect r i (lookup r max entry is (2*base+1)) (lookup r max entry is (2*base))

private def matchBits (r : Fin rows) (bits : List (Fin 8)) (v : UInt8) (yes no : Decision rows) : Decision rows :=
  match bits with
  | [] => yes
  | i :: rest =>
    let tail := matchBits r rest v yes no
    if v.toBitVec.getLsbD i then .inspect r i tail no else .inspect r i no tail

private def vector (i : Fin n) (prefixLen : Nat) : Decision (2*n+1) :=
  if fits : prefixLen < i.val then
    let r := inRow n ⟨i.val-prefixLen-1,by omega⟩
    lookup r (i.val-prefixLen-1) (fun x => next i (prefixLen+1+x)) (List.finRange 8).reverse 0
  else .value 0

private def extendedHash (i : Fin n) : Decision (2*n+1) :=
  if fits : 1 < i.val then
    lookup (inRow n ⟨i.val-1-1,by omega⟩) 255
      (fun c => if c = 0 ∨ 7 < c then next i (2+c) else .value 0) (List.finRange 8).reverse 0
  else .value 0

private def packedHash (i : Fin n) : Decision (2*n+1) :=
  if fits : 0 < i.val then
    lookup (inRow n ⟨i.val-0-1,by omega⟩) 7
      (fun c => if c = 0 then extendedHash i else next i (1+c)) [7,6,5] 0
  else .value 0

/-- Only the unit bit, width code and length can cause a duplicate
short SLICE encoding. Neither the selector nor the offset is read. -/
private def shortValid (tag len : Nat) : Bool :=
  tag % 4 == 0 || 2^(tag%4) != ReleaseSliceFields.inferred (tag/4*128) len

private def shortSlice (i : Fin n) : Decision (2*n+1) :=
  if fits : 2 < i.val then
    let check (tag : Nat) :=
      if tag % 4 = 0 then next i 3 else
      lookup (inRow n ⟨i.val-2-1,by omega⟩) 255
        (fun len => if shortValid tag len then next i 3 else .value 0) (List.finRange 8).reverse 0
    lookup (inRow n ⟨i.val-0-1,by omega⟩) 7 check [7,5,4] 0
  else .value 0

private def scalarEffect (h : UInt8) : Bool :=
  (ReleaseEffectFields.kind h).isSome && h != 85

private theorem effect_frame (h : UInt8) (bs : Bytes) (family : h.toNat/16=5)
    (repeat_ : h ≠ 80) (curve : h ≠ 85) :
    ReleaseEffectFields.control h bs =
      if scalarEffect h then Wire.fixed 1 bs else Wire.frame h bs := by
  have table : ∀ j : Fin 256, j.val.toUInt8 ≠ 85 →
      ReleaseEffectFields.kind j.val.toUInt8 ≠ some 35 := by decide +kernel
  have other : ReleaseEffectFields.kind h ≠ some 35 := by
    simpa using table ⟨h.toNat,h.toNat_lt⟩ (by simpa using curve)
  unfold ReleaseEffectFields.control scalarEffect
  cases hit : ReleaseEffectFields.kind h with
  | none => simp [Wire.frame,family,repeat_]
  | some k =>
    have plain : k ≠ 35 := fun eq => other (hit.trans (congrArg some eq))
    unfold ReleaseEffectFields.frame
    simp [plain,curve]

/-- The six assigned modes occupy three pairs. Only bits 6 through 4
of the final byte matter after establishing that the entire frame fits. -/
private def reduction (i : Fin n) : Decision (2*n+1) :=
  if fits : 2 < i.val then
    lookup (inRow n ⟨i.val-2-1,by omega⟩) 7
      (fun pair => if pair < 3 then next i 3 else .value 2) [6,5,4] 0
  else .value 0

private def packedEqual (i : Fin n) : Decision (2*n+1) :=
  if fits : 0 < i.val then
    lookup (inRow n ⟨i.val-0-1,by omega⟩) 255 (fun tag =>
      if tag = 255 then
        if two : 1 < i.val then
          lookup (inRow n ⟨i.val-1-1,by omega⟩) 255
            (fun k => if k < 127 then .value 0 else next i (2+k)) (List.finRange 8).reverse 0
        else .value 0
      else next i (1+(tag-128))) (List.finRange 8).reverse 0
  else .value 0

private def baseFrame (h : UInt8) (bs : List UInt8) :=
  if h.toNat/16 = 1 then ReleaseHashFields.frame bs else
  if h.toNat/16 = 9 then Wire.fixed 3 bs else
  if h.toNat/16 = 10 then ReleaseReductionFields.frame bs else
  if h.toNat/16 = 12 then ReleaseEqualFields.frame h bs else
  if h.toNat/16 = 3 then ReleaseSliceFields.frame .short [] bs else
  if h.toNat/16 = 5 ∧ scalarEffect h then Wire.fixed 1 bs else Wire.frame h bs

private theorem base_parts (h : UInt8) (bs a r : List UInt8) (ok : baseFrame h bs = some (.op a r)) :
    bs = a ++ r := by
  unfold baseFrame at ok
  split at ok
  · exact ReleaseHashFields.partitions _ _ _ ok
  split at ok
  · rw [Wire.CPolicyFrame.fixed_prefix] at ok
    split at ok <;> cases ok
    exact (List.take_append_drop ..).symm
  split at ok
  · exact ReleaseReductionFields.partitions ok
  split at ok
  · exact ReleaseEqualFields.partitions ok
  split at ok
  · obtain ⟨_,_,_,eq,part,_⟩ := ReleaseSliceFields.operands ok
    cases eq
    exact part
  split at ok
  · rw [Wire.CPolicyFrame.fixed_prefix] at ok
    split at ok <;> cases ok
    exact (List.take_append_drop ..).symm
  · exact Wire.frame_partitions h bs _ ok

private inductive PolicyAction
  | invalid | marker | context | fixed (bytes : Nat)

private def policyAction (zero : Bool) (k : UInt8) : PolicyAction :=
  let n := k.toNat
  if ReleaseControl.policyMarker n then .marker
  else if 64 ≤ n && n ≤ 166 then .context
  else if (ReleaseSliceFields.policyForm k).isSome then .context
  else if ReleaseProduct.handles k then .fixed (ReleaseProduct.width k)
  else if 42 ≤ n && n ≤ 46 then .fixed (if n ≤ 43 then 1 else if n = 44 then 2 else 3)
  else if !zero && Wire.CPolicyFrame.requiresZero k then .marker
  else match (Wire.CPolicyFrame.format k).toNat with
    | 4 | 5 | 6 | 7 => .context
    | 8 => .marker
    | n => .fixed (1+n)

private def policyDecision (i : Fin n) (zero : Bool) (k : Nat) : Decision (2*n+1) :=
  match policyAction zero k.toUInt8 with
  | .invalid => .value 0
  | .marker => .value 2
  | .context => .value 3
  | .fixed bytes => next i bytes

private def policy (i : Fin n) : Decision (2*n+1) :=
  if has : 0 < i.val then
    let r := inRow n ⟨i.val-1,by omega⟩
    let table (z : Bool) := lookup r 255 (policyDecision i z) (List.finRange 8).reverse 0
    matchBits (inRow n i) [3,2,1,0] 0 (table true) (table false)
  else .value 0

def controlHeader (h : UInt8) : Prop := h = 80 ∨ h = 83 ∨ h = 85 ∨ h = 92 ∨ h = 93 ∨ h = 94

instance (h : UInt8) : Decidable (controlHeader h) := by unfold controlHeader; infer_instance

private def action (i : Fin n) (family : Nat) : Decision (2*n+1) :=
  match family with
  | 0 | 13 => next i 1
  | 1 => packedHash i
  | 2 => .value 3
  | 8 | 15 => .value 2
  | 3 => shortSlice i
  | 4 => next i 4
  | 5 => lookup (inRow n i) 255 (fun h => if controlHeader h.toUInt8 then .value 3 else if scalarEffect h.toUInt8 then next i 1 else .value 2) (List.finRange 8).reverse 0
  | 6 => vector i 0
  | 7 => next i 5
  | 9 => next i 3
  | 10 => reduction i
  | 11 => policy i
  | 12 =>
    matchBits (inRow n i) [3,2,1,0] 15 (.value 2) (packedEqual i)
  | 14 => vector i 4
  | _ => .value 0

private def step (i : Fin n) : Decision (2*n+1) :=
  lookup (inRow n i) 15 (action i) [7,6,5,4] 0

private def addr (b : UInt8) (bits : List (Fin 8)) (base : Nat) :=
  bits.foldl (fun x i => 2*x + (b.toBitVec.getLsbD i.val).toNat) base

private theorem prefix_le (b : UInt8) (is : List (Fin 8)) (base : Nat) :
    base*2^is.length ≤ addr b is base := by
  induction is generalizing base with
  | nil => simp [addr]
  | cons i is ih =>
    have h := ih (2*base+(b.toBitVec.getLsbD i).toNat)
    change _ ≤ addr b is (2*base+(b.toBitVec.getLsbD i).toNat)
    simp only [List.length_cons,Nat.pow_succ,Nat.add_mul] at *
    calc
      _ = (2*base)*2^is.length := by ac_rfl
      _ ≤ _ := Nat.le_add_right _ _
      _ ≤ _ := h

private theorem lookup_eq (r : Fin rows) (cap : Nat) (entry : Nat → Decision rows)
    (is : List (Fin 8)) (base : Nat) (s : File rows) :
    answer s (lookup r cap entry is base) =
      if addr (s r) is base ≤ cap then answer s (entry (addr (s r) is base)) else 0 := by
  induction is generalizing base with
  | nil => by_cases fits : base ≤ cap <;> simp [lookup,addr,fits,answer]
  | cons i is ih =>
    by_cases past : cap < base*2^(is.length+1)
    · have out := prefix_le (s r) (i::is) base
      simp only [List.length_cons] at out
      simp [lookup,past,answer,show ¬addr (s r) (i::is) base ≤ cap by omega]
    · simp only [lookup,past,if_false,answer]
      cases test : (s r).toBitVec.getLsbD i.val <;>
        simp only [test,Bool.false_eq_true,if_false,if_true,ih,addr,List.foldl_cons,
          Bool.toNat_false,Bool.toNat_true,Nat.add_zero] <;> rfl

private theorem matchBits_eq (r : Fin rows) (is : List (Fin 8)) (v : UInt8) (y n : Decision rows)
    (s : File rows) :
    answer s (matchBits r is v y n) =
      if is.all (fun i => (s r).toBitVec.getLsbD i.val == v.toBitVec.getLsbD i.val)
      then answer s y else answer s n := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    cases a : v.toBitVec.getLsbD i.val <;> cases b : (s r).toBitVec.getLsbD i.val <;>
      simp only [matchBits,a,if_false,if_true,answer,b,Bool.false_eq_true,ih,List.all_cons] <;> rfl

private theorem byteAddr (b : UInt8) : addr b (List.finRange 8).reverse 0 = b.toNat := by
  have all : ∀ i : Fin 256, addr i.val.toUInt8 (List.finRange 8).reverse 0 = i.val := by decide +kernel
  simpa using all b.toFin

private theorem familyAddr (b : UInt8) : addr b [7,6,5,4] 0 = b.toNat / 16 := by
  have all : ∀ i : Fin 256, addr i.val.toUInt8 [7,6,5,4] 0 = i.val/16 := by decide +kernel
  simpa using all b.toFin

private def outcome (s : File (2*n+1)) (i : Fin n) : Option Wire.Frame → UInt8
  | none => 0
  | some .success => 2
  | some (.op args _) => if h : args.length ≤ i.val then s (outRow n (i.val-args.length) (by omega)) else 0
  | _ => 3

private theorem fixed_eq (s : File (2*n+1)) (i : Fin n) (width : Nat) (bs : List UInt8)
    (len : bs.length = i.val) : answer s (next i width) = outcome s i (Wire.fixed width bs) := by
  by_cases fits : width ≤ i.val
  · simp [next, fits, Wire.fixed, Wire.span, len, Nat.min_eq_left fits, outcome, answer]
  · simp [next, fits, Wire.fixed, Wire.span, len, Nat.min_eq_right (Nat.le_of_not_ge fits),
      show i.val ≠ width by omega, outcome, answer]

private def Encoded (s : File (2*n+1)) (i : Fin n) (bs : List UInt8) :=
  ∀ j (h : j < i.val), bs[j]? = some (s (inRow n ⟨i.val-j-1,by omega⟩))

private theorem reduction_eq (s : File (2*n+1)) (i : Fin n) (bs : List UInt8)
    (len : bs.length = i.val) (enc : Encoded s i bs) :
    answer s (reduction i) = outcome s i (ReleaseReductionFields.frame bs) := by
  match bs with
  | [] | [_] | [_,_] => simp [reduction,← len,answer,outcome,ReleaseReductionFields.frame]
  | x::y::flags::rest =>
    have fits : 2 < i.val := by simp [← len]
    have third := Option.some.inj (enc 2 fits)
    have pairs : addr flags [6,5,4] 0 ≤ 7 ∧
        (addr flags [6,5,4] 0 < 3 ↔ flags.toNat / 8 % 16 < 6) := by
      have all : ∀ j : Fin 256, addr j.val.toUInt8 [6,5,4] 0 ≤ 7 ∧
          (addr j.val.toUInt8 [6,5,4] 0 < 3 ↔ j.val / 8 % 16 < 6) := by decide +kernel
      simpa using all flags.toFin
    simp only [reduction,dif_pos fits,lookup_eq,← third,if_pos pairs.1,pairs.2,ReleaseReductionFields.frame]
    split
    · exact fixed_eq s i 3 (x::y::flags::rest) len
    · rfl

private theorem shortSlice_eq (s : File (2*n+1)) (i : Fin n) (bs : List UInt8)
    (len : bs.length = i.val) (enc : Encoded s i bs) :
    answer s (shortSlice i) = outcome s i (ReleaseSliceFields.frame .short [] bs) := by
  rw [ReleaseSliceFields.scan_eq]
  by_cases fits : 2 < i.val
  · have room : 3 ≤ bs.length := by omega
    obtain ⟨f,start,l,rest,rfl⟩ : ∃ f start l rest, bs=f::start::l::rest := by
      match bs with
      | [] | [_] | [_,_] => simp at room
      | _::_::_::_ => exact ⟨_,_,_,_,rfl⟩
    have first := Option.some.inj (enc 0 (by omega))
    have third := Option.some.inj (enc 2 fits)
    let tag := addr f [7,5,4] 0
    have shape : tag ≤ 7 ∧ tag%4 = f.toNat/16%4 ∧ (128 ≤ tag/4*128 ↔ 128 ≤ f.toNat) := by
      have all : ∀ j : Fin 256, let t := addr j.val.toUInt8 [7,5,4] 0
          t ≤ 7 ∧ t%4 = j.val/16%4 ∧ (128 ≤ t/4*128 ↔ 128 ≤ j.val) := by decide +kernel
      simpa [tag] using all f.toFin
    unfold tag at shape
    have live : l.toNat ≤ 255 := by have := l.toNat_lt; omega
    simp only [shortSlice,dif_pos fits,lookup_eq,← first,if_pos shape.1,shape.2.1,
      ReleaseSliceFields.size,List.take_succ_cons,List.take_zero,
      ReleaseSliceFields.decode]
    have advance := fixed_eq s i 3 (f::start::l::rest) len
    rw [Wire.CPolicyFrame.fixed_prefix,if_pos room] at advance
    by_cases zero : f.toNat/16%4=0
    · simpa [zero,guard] using advance
    · rw [if_neg zero,lookup_eq,byteAddr,← third,if_pos live]
      by_cases dup : 2^(f.toNat/16%4) = (if f.toNat ≥ 128 then l.toNat else max 1 ((l.toNat+7)/8))
      · simp [shortValid,shape.2.1,ReleaseSliceFields.inferred,shape.2.2,dup,zero,guard,failure,answer,outcome]
      · simpa [shortValid,shape.2.1,ReleaseSliceFields.inferred,shape.2.2,dup,zero,guard] using advance
  · simp [shortSlice,fits,ReleaseSliceFields.size,len,show ¬3 ≤ i.val by omega,outcome,answer]

private def hashWidth (bs : List UInt8) : Option Nat := do
  let field :: tail := bs | none
  let n := field.toNat / 32
  if n = 0 then
    let count :: _ := tail | none
    if count.toNat = 0 ∨ 7 < count.toNat then some (2+count.toNat) else none
  else some (1+n)

private theorem hashWidth_eq (bs : List UInt8) :
    ReleaseHashFields.frame bs = (hashWidth bs).bind (fun n => Wire.fixed n bs) := by
  cases bs with
  | nil => rfl
  | cons field tail =>
    unfold ReleaseHashFields.frame
    by_cases short : 32 ≤ field.toNat
    · have bound := field.toNat_lt
      rw [ReleaseHashFields.inline _ _ short]
      simp [hashWidth,show field.toNat / 32 ≠ 0 by omega,ReleaseHashFields.headerSize,
        show 1 ≤ field.toNat / 32 ∧ field.toNat / 32 ≤ 7 by omega]
    · have long := Nat.lt_of_not_ge short
      cases tail with
      | nil =>
        have eq := (Prod.mk.inj (ReleaseHashFields.split_eq field)).2
        simp [hashWidth,ReleaseHashFields.read,bind,StateT.bind,ReleaseHashFields.byte,eq,Nat.div_eq_of_lt long]
      | cons c rest =>
        rw [ReleaseHashFields.extended _ _ _ long]
        split
        · simp [hashWidth,Nat.div_eq_of_lt long,ReleaseHashFields.headerSize,
            show ¬(1 ≤ c.toNat ∧ c.toNat ≤ 7) by omega, *]
        · simp [hashWidth,Nat.div_eq_of_lt long, *]

private theorem packedHash_eq (s : File (2*n+1)) (i : Fin n) (bs : List UInt8)
    (len : bs.length = i.val) (enc : Encoded s i bs) :
    answer s (packedHash i) = outcome s i (ReleaseHashFields.frame bs) := by
  have high (b : UInt8) : addr b [7,6,5] 0 = b.toNat / 32 := by
    have all : ∀ j : Fin 256, addr j.val.toUInt8 [7,6,5] 0 = j.val/32 := by decide +kernel
    simpa using all b.toFin
  rw [hashWidth_eq]
  cases bs with
  | nil => simp [packedHash,← len,answer,hashWidth,outcome]
  | cons field tail =>
    have one : 0 < i.val := by simp [← len]
    have first := Option.some.inj (enc 0 one)
    have bound := field.toNat_lt
    simp only [packedHash,dif_pos one,lookup_eq,high,← first,if_pos (by omega : field.toNat/32 ≤ 7),hashWidth]
    split
    · cases tail with
      | nil =>
        have small : ¬1 < i.val := by simp [← len]
        simp [extendedHash,small,answer,outcome]
      | cons c rest =>
        have two : 1 < i.val := by simp [← len]
        have second := Option.some.inj (enc 1 two)
        have limit := c.toNat_lt
        simp only [extendedHash,dif_pos two,lookup_eq,byteAddr,← second,if_pos (by omega : c.toNat ≤ 255)]
        split <;> first | exact fixed_eq _ _ _ _ len | rfl
    · exact fixed_eq _ _ _ _ len

private theorem vector_eq (s : File (2*n+1)) (i : Fin n) (p : Nat) (bs : List UInt8)
    (len : bs.length = i.val) (enc : Encoded s i bs) :
    answer s (vector i p) = outcome s i (Wire.vector p bs) := by
  by_cases fits : p < i.val
  · let r := inRow n ⟨i.val-p-1,by omega⟩
    have atP : bs[p]? = some (s r) := enc p fits
    simp only [vector,fits,dif_pos,lookup_eq,byteAddr,Wire.vector,atP]
    change (if (s r).toNat ≤ i.val-p-1 then answer s (next i (p+1+(s r).toNat)) else 0) = _
    by_cases room : (s r).toNat ≤ i.val-p-1
    · simpa only [if_pos room] using fixed_eq s i (p+1+(s r).toNat) bs len
    · have long : ¬p+1+(s r).toNat ≤ i.val := by omega
      have h := fixed_eq s i (p+1+(s r).toNat) bs len
      rw [if_neg room]
      simpa [next,long,answer] using h
  · have out : bs[p]? = none := List.getElem?_eq_none_iff.mpr (by omega)
    simp [vector,Wire.vector,fits,out,answer,outcome]

private def tagMatch (is : List (Fin 8)) (b v : UInt8) :=
  is.all (fun i => b.toBitVec.getLsbD i.val == v.toBitVec.getLsbD i.val)

private theorem tags (h : UInt8) :
    (tagMatch (List.finRange 8) h 255 = decide (h = 255)) ∧
    (tagMatch [3,2,1,0] h 0 = decide (h.toNat%16 = 0)) ∧
    (tagMatch [3,2,1,0] h 15 = decide (h.toNat%16 = 15)) := by
  have all : ∀ i : Fin 256,
      tagMatch (List.finRange 8) i.val.toUInt8 255 = decide (i.val.toUInt8 = 255) ∧
      tagMatch [3,2,1,0] i.val.toUInt8 0 = decide (i.val%16 = 0) ∧
      tagMatch [3,2,1,0] i.val.toUInt8 15 = decide (i.val%16 = 15) := by decide +kernel
  simpa using all h.toFin

private theorem eqFrame (s : File (2*n+1)) (i : Fin n) (bs : List UInt8)
    (len : bs.length = i.val) (enc : Encoded s i bs) :
    answer s (packedEqual i) =
      outcome s i ((ReleaseEqualFields.width bs).bind (fun k => Wire.fixed k bs)) := by
  cases bs with
  | nil => simp [packedEqual,← len,answer,outcome,ReleaseEqualFields.width]
  | cons tag rest =>
    have one : 0 < i.val := by simp [← len]
    have first := Option.some.inj (enc 0 one)
    have bound := tag.toNat_lt
    simp only [packedEqual,dif_pos one,lookup_eq,byteAddr,← first,
      if_pos (by omega : tag.toNat ≤ 255),ReleaseEqualFields.width]
    clear first
    by_cases escape : tag = 255
    · subst tag
      simp only [show (255 : UInt8).toNat=255 by decide,if_true]
      cases rest with
      | nil =>
        have small : ¬1 < i.val := by simp [← len]
        simp [small,answer,outcome]
      | cons c xs =>
        have two : 1 < i.val := by simp [← len]
        have second := Option.some.inj (enc 1 two)
        have limit := c.toNat_lt
        simp only [dif_pos two,lookup_eq,byteAddr,← second,if_pos (by omega : c.toNat ≤ 255)]
        split
        · rfl
        · exact fixed_eq s i (2+c.toNat) (255::c::xs) len
    · have ne : tag.toNat ≠ 255 := fun eq => escape (UInt8.toNat_inj.mp eq)
      simp only [escape,ne,if_false,Option.bind_some]
      exact fixed_eq s i (1+(tag.toNat-128)) (tag::rest) len

/-- The main-program policy rules that are independent of directory state
and operand payloads. Other cases are returned to the contextual framer. -/
private def framedPolicy (s : File (2*n+1)) (i : Fin n) (h : UInt8) (bs : List UInt8) : UInt8 :=
  match bs with
  | [] => 0
  | k::_ =>
    match policyAction (decide (h.toNat%16 = 0)) k with
    | .invalid => 0
    | .marker => 2
    | .context => 3
    | .fixed bytes => outcome s i (Wire.fixed bytes bs)

private theorem policy_eq (s : File (2*n+1)) (i : Fin n) (bs : List UInt8)
    (len : bs.length = i.val) (enc : Encoded s i bs) :
    answer s (policy i) = framedPolicy s i (s (inRow n i)) bs := by
  cases bs with
  | nil =>
    have z : i.val = 0 := by simpa using len.symm
    simp [policy,framedPolicy,z,answer]
  | cons k rest =>
    have pos : 0 < i.val := by simp at len; omega
    have found := enc 0 pos
    have first : s (inRow n ⟨i.val-1,by omega⟩) = k := by simpa using found.symm
    have key := (tags (s (inRow n i))).2.1
    unfold tagMatch at key
    simp only [policy,pos,dif_pos, matchBits_eq,key,decide_eq_true_eq]
    by_cases zero : (s (inRow n i)).toNat%16 = 0 <;>
      simp only [zero,if_true,if_false,lookup_eq,byteAddr,first,if_pos (by have := k.toNat_lt; omega : k.toNat ≤ 255),
        policyDecision,framedPolicy,UInt8.ofNat_toNat]
    all_goals simp only [decide_false,decide_true]
    all_goals split <;> first | rfl | apply fixed_eq _ _ _ _ len

private def framed (s : File (2*n+1)) (i : Fin n) (h : UInt8) (bs : List UInt8) : UInt8 :=
  if h.toNat/16 = 11 then framedPolicy s i h bs else if h.toNat/16=2 ∨ controlHeader h then 3 else outcome s i (baseFrame h bs)

/-- Each emitted transition consults the same suffix as the wire framer.
A context-dependent header is handed back before any operand is consumed. -/
private theorem step_eq (s : File (2*n+1)) (i : Fin n) (bs : List UInt8)
    (len : bs.length = i.val) (enc : Encoded s i bs) :
    answer s (step i) = framed s i (s (inRow n i)) bs := by
  let h := s (inRow n i)
  have bound := h.toNat_lt
  rw [step, lookup_eq, familyAddr, if_pos (by omega : h.toNat /16 ≤ 15)]
  change answer s (action i (h.toNat/16)) = framed s i h bs
  have fixed := fun width => fixed_eq s i width bs len
  have ve := fun p => vector_eq s i p bs len enc
  have tag15 := (tags h).2.2
  have normal (v : Nat) (hv : v ≠ 5) (hh : h.toNat/16 = v) : ¬controlHeader h := by
    rintro (e|e|e|e|e|e) <;> rw [e] at hh <;> exact hv hh.symm
  have families : h.toNat/16=0 ∨ h.toNat/16=1 ∨ h.toNat/16=2 ∨ h.toNat/16=3 ∨
      h.toNat/16=4 ∨ h.toNat/16=5 ∨ h.toNat/16=6 ∨ h.toNat/16=7 ∨ h.toNat/16=8 ∨
      h.toNat/16=9 ∨ h.toNat/16=10 ∨ h.toNat/16=11 ∨ h.toNat/16=12 ∨
      h.toNat/16=13 ∨ h.toNat/16=14 ∨ h.toNat/16=15 := by omega
  rcases families with hf|hf|hf|hf|hf|hf|hf|hf|hf|hf|hf|hf|hf|hf|hf|hf
  all_goals first
    | (have hn := normal _ (by decide) hf
       simp [action, framed, baseFrame, reduction_eq s i bs len enc, shortSlice_eq s i bs len enc, packedHash_eq s i bs len enc, Wire.frame, hf, hn, answer, outcome, fixed, ve])
    | skip
  all_goals try (apply policy_eq _ _ _ len enc)
  · simp only [hf,action,lookup_eq,byteAddr,UInt8.ofNat_toNat]
    change (if h.toNat ≤ 255 then answer s (if controlHeader h then .value 3 else if scalarEffect h then next i 1 else .value 2) else 0) = _
    rw [if_pos (by omega)]
    by_cases ctl : controlHeader h
    · simp [framed,hf,ctl,answer]
    · have ne : h ≠ 80 := fun eq => ctl (.inl eq)
      cases e : scalarEffect h <;> simp [framed,baseFrame,Wire.frame,hf,ctl,ne,e,answer,outcome,fixed]
  · have low : h.toNat%16 = 15 ↔ h = 207 := by
      rw [← UInt8.toNat_inj]
      change h.toNat%16=15 ↔ h.toNat=207
      omega
    unfold tagMatch at tag15
    simp only [matchBits_eq]
    change (if (([3,2,1,0] : List (Fin 8)).all fun i => h.toBitVec.getLsbD i.val == (15 : UInt8).toBitVec.getLsbD i.val) then _ else _) = _
    rw [tag15]
    by_cases eq : h = 207
    · simp [eq,answer,ReleaseEqualFields.frame]
    · simp [eq,low,outcome,ReleaseEqualFields.width_eq,eqFrame s i bs len enc]

private def observed : Option ReleaseControl.Frame → UInt8
  | none => 0
  | some (.ordinary .success) => 2
  | some (.ordinary (.op _ _)) => 1
  | _ => 3

private def tagOf : Option Wire.Frame → UInt8
  | none => 0
  | some .success => 2
  | some (.op _ _) => 1
  | _ => 3

private def tagPolicy (h : UInt8) (bs : List UInt8) : UInt8 :=
  match bs with
  | [] => 0
  | k::_ => match policyAction (decide (h.toNat%16=0)) k with
    | .invalid => 0
    | .marker => 2
    | .context => 3
    | .fixed width => tagOf (Wire.fixed width bs)

private theorem policy_sound (d : ReleaseControl.Directory) (mode : Option Nat) (loops : Nat)
    (h : UInt8) (family : h.toNat/16=11) (bs : List UInt8) :
    tagPolicy h bs = 3 ∨ tagPolicy h bs = observed (ReleaseControl.frame d mode loops h bs) := by
  have nc : h ≠ 0x5c := by intro e; subst h; contradiction
  have nr : h ≠ 0x5e := by intro e; subst h; contradiction
  have nb : h ≠ 0x5d := by intro e; subst h; contradiction
  have ni : h ≠ 0x53 := by intro e; subst h; contradiction
  cases bs with
  | nil => simp [tagPolicy,ReleaseControl.frame,family,observed,nc,nr,or_self,nb,ni]
  | cons k rest =>
    have zero : (h.toNat%16=0) ↔ h = 176 := by rw [← UInt8.toNat_inj]; change _ ↔ h.toNat=176; omega
    have same (x : Option Wire.Frame) : tagOf x = observed (x.bind (fun f => some (.ordinary f))) := by
      cases x with
      | none => rfl
      | some f => cases f <;> rfl
    simp only [tagPolicy,policyAction,ReleaseControl.frame,nc,nr,or_self,nb,ni,if_false,ReleaseControl.policy,family,Wire.CPolicyFrame.frame_eq]
    by_cases invalid : ReleaseControl.policyMarker k.toNat = true
    · simp [invalid,observed]
    · by_cases extra : 64 ≤ k.toNat ∧ k.toNat ≤ 166
      · simp [invalid,extra]
      · cases form : ReleaseSliceFields.policyForm k
        case some => simp [extra,invalid]
        simp [extra,zero,invalid]
        by_cases product : ReleaseProduct.handles k
        · simp only [if_pos product]
          right; apply same
        simp only [if_neg product]
        by_cases ext : 42 ≤ k.toNat ∧ k.toNat ≤ 46
        · simp only [if_pos ext]
          right; apply same
        · simp only [ext,if_false]
          by_cases marker : ¬h = 176 ∧ Wire.CPolicyFrame.requiresZero k = true
          · simp [marker, observed]
          · simp only [marker,if_false]
            have fm : ∀ i : Fin 256, (Wire.CPolicyFrame.format i.val.toUInt8).toNat ≤ 8 := by decide +kernel
            have bound : (Wire.CPolicyFrame.format k).toNat ≤ 8 := by simpa using fm k.toFin
            generalize (Wire.CPolicyFrame.format k).toNat = fmt at *
            have legal : fmt=0 ∨ fmt=1 ∨ fmt=2 ∨ fmt=3 ∨ fmt=4 ∨ fmt=5 ∨ fmt=6 ∨ fmt=7 ∨ fmt=8 := by omega
            rcases legal with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
              first | left; rfl | right; rfl | right; apply same

private def headerTag (h : UInt8) (bs : List UInt8) : UInt8 :=
  if h.toNat/16=11 then tagPolicy h bs else if h.toNat/16=2 ∨ controlHeader h then 3 else tagOf (baseFrame h bs)

private theorem header_sound (d : ReleaseControl.Directory) (mode : Option Nat) (loops : Nat)
    (h : UInt8) (bs : List UInt8) :
    headerTag h bs = 3 ∨ headerTag h bs = observed (ReleaseControl.frame d mode loops h bs) := by
  by_cases pol : h.toNat/16 = 11
  · simpa [headerTag,pol] using policy_sound d mode loops h pol bs
  · by_cases constant : h.toNat/16=2
    · simp [headerTag,constant]
    by_cases nested : controlHeader h
    · simp [headerTag,nested,pol]
    · simp only [headerTag,pol,constant,if_false,nested,or_self]
      right
      unfold controlHeader at nested
      by_cases hash : h.toNat / 16 = 1
      · simp [baseFrame,ReleaseControl.frame,hash,show h ≠ 92 by grind,show h ≠ 93 by grind,show h ≠ 94 by grind,show h ≠ 83 by grind]
        cases ReleaseHashFields.frame bs with
        | none => rfl
        | some f => cases f <;> rfl
      by_cases digits : h.toNat / 16 = 9
      · simp [baseFrame,digits,ReleaseControl.frame,show h ≠ 92 by grind,show h ≠ 93 by grind,show h ≠ 94 by grind,show h ≠ 83 by grind]
        cases Wire.fixed 3 bs with
        | none => rfl
        | some f => cases f <;> rfl
      by_cases reduce : h.toNat / 16 = 10
      · simp [baseFrame,reduce,ReleaseControl.frame,show h ≠ 92 by grind,show h ≠ 93 by grind,show h ≠ 94 by grind,show h ≠ 83 by grind]
        cases ReleaseReductionFields.frame bs with
        | none => rfl
        | some f => cases f <;> rfl
      by_cases equal : h.toNat / 16 = 12
      · simp [baseFrame,equal,ReleaseControl.frame,show h ≠ 92 by grind,show h ≠ 93 by grind,show h ≠ 94 by grind,show h ≠ 83 by grind]
        cases ReleaseEqualFields.frame h bs with
        | none => rfl
        | some f => cases f <;> rfl
      by_cases slice : h.toNat / 16 = 3
      · simp [baseFrame,slice,ReleaseControl.frame,show h ≠ 92 by grind,show h ≠ 93 by grind,show h ≠ 94 by grind,show h ≠ 83 by grind]
        cases ReleaseSliceFields.frame .short [] bs with
        | none => rfl
        | some f => cases f <;> rfl
      by_cases effect : h.toNat/16 = 5
      · have ne : h ≠ 80 := by grind
        have curve : h ≠ 85 := by grind
        simp [baseFrame,ReleaseControl.frame,effect,ne,effect_frame h bs effect ne curve,
          show h ≠ 92 by grind,show h ≠ 93 by grind,show h ≠ 94 by grind,show h ≠ 83 by grind]
        cases scalarEffect h <;> simp [Wire.frame,effect,ne,observed,tagOf]
        cases Wire.fixed 1 bs with
        | none => rfl
        | some f => cases f <;> rfl
      simp [baseFrame,hash,constant,digits,reduce,equal,slice,effect,ReleaseControl.frame,pol,show h ≠ 92 by grind,show h ≠ 93 by grind,show h ≠ 94 by grind,show h ≠ 83 by grind]
      cases Wire.frame h bs with
      | none => rfl
      | some f => cases f <;> rfl

private def headIndex (len : Nat) : Fin (len+1) := ⟨len,by omega⟩

private def headFile (h : UInt8) (bs : List UInt8) : File (2*(bs.length+1)+1) := fun r =>
  if r.val = bs.length then h else
  if r.val < bs.length then bs[bs.length-r.val-1]?.getD 0 else 1

private theorem head_row (h : UInt8) (bs : List UInt8) :
    headFile h bs (inRow (bs.length+1) (headIndex bs.length)) = h := by simp [headFile,inRow,headIndex]

private theorem head_encoded (h : UInt8) (bs : List UInt8) :
    Encoded (headFile h bs) (headIndex bs.length) bs := by
  intro j p
  have valid : j < bs.length := p
  simp [headFile,headIndex,inRow,show bs.length-j-1 < bs.length by omega,
    show bs.length-j-1 ≠ bs.length by omega,show bs.length-(bs.length-j-1)-1 = j by omega,
    List.getElem?_eq_getElem valid]

private theorem outcome_at_head (h : UInt8) (bs : List UInt8) (f : Option Wire.Frame)
    (fits : ∀ a r, f = some (.op a r) → a.length ≤ bs.length) :
    outcome (headFile h bs) (headIndex bs.length) f = tagOf f := by
  cases f with
  | none => rfl
  | some f =>
    cases f with
    | success | loop | branch => rfl
    | op args rest =>
      have size := fits args rest rfl
      have addr : bs.length < bs.length+1+(bs.length-args.length) := by omega
      simp [outcome,tagOf,headIndex,outRow,headFile,size,show bs.length+1+(bs.length-args.length) ≠ bs.length by omega,
        show ¬bs.length+1+(bs.length-args.length)<bs.length by omega]

private theorem fixed_size (w : Nat) (bs a r : List UInt8) (p : Wire.fixed w bs = some (.op a r)) :
    a.length ≤ bs.length := by
  simp [Wire.fixed,Wire.span] at p
  split at p <;> simp_all
  obtain ⟨rfl,rfl⟩ := p
  simp [Nat.min_le_right]

private theorem framed_at_head (h : UInt8) (bs : List UInt8) :
    framed (headFile h bs) (headIndex bs.length) h bs = headerTag h bs := by
  simp only [framed,headerTag]
  split
  · cases bs with
    | nil => rfl
    | cons k rest =>
      simp only [framedPolicy,tagPolicy]
      split <;> first | rfl | apply outcome_at_head; apply fixed_size
  · split
    · rfl
    · apply outcome_at_head
      intro a r ok
      have geom := base_parts h bs a r ok
      change bs = a++r at geom
      simp [geom]

/-- A single compiled header transition. Successor rows start with the
complete code, so an instruction advancing within the span yields complete.
The terminal tags remain distinct from a successful in-bounds advance. -/
def headerBody (len : Nat) :=
  lower (emit (outRow (len+1) (len+1) (by omega)) (step (headIndex len)))

private def headerResult (f : Frame ((2*(k+1)+1)*8)) : UInt8 :=
  let dst := outRow (k+1) (k+1) (by omega)
  (f (wire dst (0 : Fin 8))).toNat.toUInt8 + 2 * (f (wire dst (1 : Fin 8))).toNat.toUInt8

def classify (h : UInt8) (bs : List UInt8) : UInt8 :=
  ((run (headerBody bs.length) (pack (bits (headFile h bs)))).map headerResult).getD 0

private theorem tag_bound (h : UInt8) (bs : List UInt8) : (headerTag h bs).toNat < 4 := by
  have valid (x : Option Wire.Frame) : (tagOf x).toNat < 4 := by
    cases x with
    | none => decide
    | some f => cases f <;> simp [tagOf]
  unfold headerTag
  split
  · cases bs with
    | nil => exact (by decide : (0 : UInt8).toNat < 4)
    | cons k rest =>
      simp only [tagPolicy]
      cases policyAction (decide (h.toNat%16=0)) k <;> first | apply valid | exact (by decide : (0 : UInt8).toNat < 4) | exact (by decide : (2 : UInt8).toNat < 4) | exact (by decide : (3 : UInt8).toNat < 4)
  · split <;> first | apply valid | decide

theorem classify_eq (h : UInt8) (bs : List UInt8) : classify h bs = headerTag h bs := by
  unfold classify headerBody
  rw [lower_correct,emit_eq,step_eq _ _ bs rfl (head_encoded h bs),head_row,framed_at_head]
  simp only [Option.map_some,Option.getD_some,headerResult]
  change (view (pack _) _ (0 : Fin 8)).toNat.toUInt8 + 2*(view (pack _) _ (1 : Fin 8)).toNat.toUInt8 = _
  simp only [view_pack,bits,put,if_true]
  have all : ∀ i : Fin 4, (i.val.toUInt8.toBitVec.getLsbD 0).toNat.toUInt8 +
      2*(i.val.toUInt8.toBitVec.getLsbD 1).toNat.toUInt8 = i.val.toUInt8 := by decide +kernel
  simpa using all ⟨(headerTag h bs).toNat,tag_bound h bs⟩

/-- Packed evaluator of one compiled decision. Length checks stop at the
requested prefix. Each comparison below discharges either a trie branch
or an in-bounds successor row in the scalar program. -/
private def advance (n : Nat) (bs : List UInt8) : UInt8 :=
  if Arithmetic.lt (bs.take n).length n then 0 else 1

private theorem advance_eq (n : Nat) (bs : List UInt8) :
    advance n bs = tagOf (Wire.fixed n bs) := by
  have bound : (bs.take n).length ≤ n := by simp [Nat.min_le_left]
  by_cases fit : (bs.take n).length = n
  · simp only [advance, Arithmetic.lt_eq, fit, Nat.lt_irrefl, decide_false, Bool.false_eq_true, if_false,
      Wire.fixed,Wire.span,if_true,bind,Option.bind_some,pure,tagOf]
  · have short : (bs.take n).length < n := by omega
    simp only [advance,Arithmetic.lt_eq,short,decide_true,if_true,Wire.fixed,Wire.span,fit,if_false,bind,Option.bind_none,tagOf]

private def vec (p : Nat) (bs : List UInt8) : UInt8 :=
  match bs[p]? with | none => 0 | some v => advance (p+1+v.toNat) bs

private theorem vec_eq (p : Nat) (bs : List UInt8) : vec p bs = tagOf (Wire.vector p bs) := by
  cases h : bs[p]? <;> simp [vec, Wire.vector,h,advance_eq,tagOf]

private def packedPolicy (h : UInt8) (bs : List UInt8) : UInt8 :=
  match bs with
  | [] => 0
  | k::_ => match policyAction (decide (h.toNat%16=0)) k with
    | .invalid => 0 | .marker => 2 | .context => 3 | .fixed n => advance n bs

private theorem packedPolicy_eq (h : UInt8) (bs : List UInt8) :
    packedPolicy h bs = tagPolicy h bs := by
  cases bs <;> simp [packedPolicy,tagPolicy,advance_eq]

def classifyPacked (h : UInt8) (bs : List UInt8) : UInt8 :=
  match h.toNat >>> 4 with
  | 0 | 13 => advance 1 bs
  | 1 => tagOf (ReleaseHashFields.frame bs)
  | 2 => 3
  | 8 | 15 => 2
  | 3 => tagOf (ReleaseSliceFields.frame .short [] bs)
  | 4 => advance 4 bs
  | 5 => if controlHeader h then 3 else if scalarEffect h then advance 1 bs else 2
  | 6 => vec 0 bs
  | 7 => advance 5 bs
  | 9 => advance 3 bs
  | 10 => tagOf (ReleaseReductionFields.frame bs)
  | 11 => packedPolicy h bs
  | 12 => tagOf (ReleaseEqualFields.frame h bs)
  | 14 => vec 4 bs
  | _ => 0

@[csimp] theorem classify_packed : classify = classifyPacked := by
  funext h bs
  rw [classify_eq]
  have bound := h.toNat_lt
  have normal (v : Nat) (hv : v ≠ 5) (hh : h.toNat/16 = v) : ¬controlHeader h := by
    rintro (e|e|e|e|e|e) <;> rw [e] at hh <;> exact hv hh.symm
  have families : h.toNat/16=0 ∨ h.toNat/16=1 ∨ h.toNat/16=2 ∨ h.toNat/16=3 ∨
      h.toNat/16=4 ∨ h.toNat/16=5 ∨ h.toNat/16=6 ∨ h.toNat/16=7 ∨ h.toNat/16=8 ∨
      h.toNat/16=9 ∨ h.toNat/16=10 ∨ h.toNat/16=11 ∨ h.toNat/16=12 ∨
      h.toNat/16=13 ∨ h.toNat/16=14 ∨ h.toNat/16=15 := by omega
  rcases families with hf|hf|hf|hf|hf|hf|hf|hf|hf|hf|hf|hf|hf|hf|hf|hf
  all_goals simp only [classifyPacked,Nat.shiftRight_eq_div_pow,show 2^4=16 by decide,hf,advance_eq,vec_eq,
    packedPolicy_eq,headerTag,baseFrame,Wire.frame]
  all_goals first | rfl | (have hn := normal _ (by decide) hf; simp [hn,tagOf]; done) | skip
  · by_cases ctl : controlHeader h
    · simp [ctl]
    · have ne : h ≠ 80 := fun eq => ctl (.inl eq)
      cases scalarEffect h <;> simp [ctl,ne,tagOf]

/-- REPEAT carries a count followed by a length-prefixed body. -/
private def repeatFrame (bs : List UInt8) : Option ReleaseControl.Frame := do
  let count::size::body := bs | none
  guard (classify 96 (size::body) = 1)
  return .ordinary (.loop count (body.take size.toNat) (body.drop size.toNat))

private theorem repeatFrame_eq (d : ReleaseControl.Directory) (mode : Option Nat) (loops : Nat) (bs : List UInt8) :
    repeatFrame bs = Scanner.frame d mode loops 80 bs := by
  rw [Scanner.frame_eq]
  cases bs with
  | nil => rfl
  | cons count rest =>
    cases rest with
    | nil => rfl
    | cons size body =>
      simp only [repeatFrame,classify_eq,headerTag,baseFrame,Wire.frame,Wire.vector,Wire.fixed,Wire.span,
        ReleaseControl.frame]
      dsimp
      by_cases fits : size.toNat ≤ body.length
      · have whole : 1 + size.toNat ≤ body.length + 1 := by omega
        simp [tagOf,controlHeader,Nat.min_eq_left fits,Nat.min_eq_left whole,guard,pure]
      · have less : body.length < size.toNat := by omega
        have short : body.length+1 < 1+size.toNat := by omega
        simp [tagOf,controlHeader,Nat.min_eq_right (Nat.le_of_lt less),Nat.min_eq_right (Nat.le_of_lt short),
          Nat.ne_of_lt less,Nat.ne_of_lt short,guard,failure]

/-- Terminal outcomes determine the actual parser result. A successful
advance needs the exact operands for execution; a contextual frame also
needs directory, callee and nesting state from the caller. -/
private def readHeader (d : ReleaseControl.Directory) (mode : Option Nat) (loops : Nat) (h : UInt8) (bs : List UInt8) :=
  if byteEq h 80 then repeatFrame bs else
  let result := classify h bs
  if result = 0 then none else if result = 2 then some (.ordinary .success : ReleaseControl.Frame)
  else Scanner.frame d mode loops h bs

private theorem readHeader_eq : readHeader = Scanner.frame := by
  funext d mode loops h bs
  unfold readHeader
  simp only [byteEq_eq,beq_iff_eq]
  by_cases isLoop : h = 80
  · subst h; simpa only [if_true] using repeatFrame_eq d mode loops bs
  simp only [isLoop,if_false]
  rw [classify_eq, Scanner.frame_eq]
  rcases header_sound d mode loops h bs with term | eq
  · simp [term]
  · rw [eq]
    cases ReleaseControl.frame d mode loops h bs with
    | none => rfl
    | some f => cases f with
      | special => rfl
      | ordinary f => cases f <;> rfl

private def stages (n : Nat) : (k : Nat) → k ≤ n → Program (2*n+1) 8
  | 0, _ => .set (outRow n 0 (by omega)) (.literal 1)
  | k+1,h => .seq (stages n k (by omega)) (emit (outRow n (k+1) h) (step ⟨k,by omega⟩))

private def reference (n : Nat) (s : File (2*n+1)) : (k : Nat) → k ≤ n → File (2*n+1)
  | 0, _ => put s (outRow n 0 (by omega)) 1
  | k+1,h =>
    let prev := reference n s k (by omega)
    put prev (outRow n (k+1) h) (answer prev (step ⟨k,by omega⟩))

private theorem stages_eq (n : Nat) (s : File (2*n+1)) (k : Nat) (h : k ≤ n) :
    eval (stages n k h) (pack (bits s)) = some (pack (bits (reference n s k h))) := by
  induction k with
  | zero => exact emit_eq _ s (.value 1)
  | succ k ih => simp only [stages,reference,eval,ih,Option.bind_some,emit_eq]

private def tail (s : File (2*n+1)) (i : Fin n) : List UInt8 :=
  List.ofFn fun j : Fin i.val => s (inRow n ⟨i.val-j.val-1,by omega⟩)

private theorem tail_encoded (s : File (2*n+1)) (i : Fin n) : Encoded s i (tail s i) := by
  intro j h
  simp [tail,h]

/-- Byte model for the compiled table. Each row uses the upstream wire
framer and a previously computed suffix observation for a complete op. -/
def wireTable (n : Nat) (s : File (2*n+1)) : (k : Nat) → k ≤ n → File (2*n+1)
  | 0, _ => put s (outRow n 0 (by omega)) 1
  | k+1,h =>
    let prev := wireTable n s k (by omega)
    let i : Fin n := ⟨k,by omega⟩
    put prev (outRow n (k+1) h) (framed prev i (prev (inRow n i)) (tail prev i))

private theorem reference_eq (n : Nat) (s : File (2*n+1)) (k : Nat) (h : k ≤ n) :
    reference n s k h = wireTable n s k h := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [reference,wireTable,ih]
    congr 1
    apply step_eq
    · simp [tail]
    · apply tail_encoded

def program (n : Nat) := lower (stages n n (Nat.le_refl _))

/-- Correct on arbitrary input bytes and arbitrary initial scratch rows.
The entire boundary table, including the result at wire offset zero, is
present in the single final scalar frame. -/
theorem program_eq (n : Nat) (s : File (2*n+1)) :
    run (program n) (pack (bits s)) = some (pack (bits (wireTable n s n (Nat.le_refl _)))) := by
  rw [program, lower_correct, stages_eq,reference_eq]

inductive Result where
  | invalid | complete | success | needsContext
  deriving DecidableEq, Repr

private def readResult (f : Frame ((2*n+1)*8)) : Result :=
  let row := outRow n n (Nat.le_refl n)
  if f (wire row (1 : Fin 8)) then
    if f (wire row (0 : Fin 8)) then .needsContext else .success
  else if f (wire row (0 : Fin 8)) then .complete else .invalid

private def inputs (bytes : List UInt8) : File (2*bytes.length+1) := fun r =>
  if r.val < bytes.length then bytes[bytes.length-1-r.val]?.getD 0 else 0

def scan (bytes : List UInt8) : Result :=
  ((run (program bytes.length) (pack (bits (inputs bytes)))).map readResult).getD .invalid

theorem scan_eq (bytes : List UInt8) :
    scan bytes = readResult (pack (bits (wireTable bytes.length (inputs bytes) bytes.length (Nat.le_refl _)))) := by
  simp only [scan,program_eq,Option.map_some,Option.getD_some]

#guard scan [0x00, 0x20] == .complete
#guard scan [0x90, 0xff, 0xff] == .invalid
#guard scan [0x90, 0xff, 0xff, 0xf0] == .complete
#guard scan [0x90, 0, 0, 0, 0xf0] == .success
#guard scan [0xc0, 127] == .complete
#guard scan [0xc0, 128] == .complete
#guard scan [0xc0, 129, 0xf0] == .complete
#guard scan [0xc0, 129, 0xf0, 0xf0] == .success
#guard scan [0xc0, 130, 0xf0] == .invalid
#guard scan [0xc0, 255, 1, 0xf0] == .invalid
#guard scan [0xcf] == .success
#guard scan [0x60, 2, 0x50, 0xb0, 0xf0, 0x00] == .success
#guard scan [0x50, 0, 1, 0xf0] == .needsContext
#guard scan [0xb0, 62] == .success
#guard scan [0xb0, 255, 0xb0] == .success
#guard scan [0xb0, 42] == .complete


namespace Interval

private abbrev Depth := ReleaseControl.Depth

/-! Each cell summarizes a finite byte interval at a remaining REPEAT
depth. The compiler visits intervals by increasing length. Both a nested
body and the enclosing continuation are strictly shorter than their source
interval, so they are available even when the input selects their bounds. -/

private def cells (n : Nat) (depth : Depth) := (n+1)*((n+1)*((depth.loops+1)*(depth.branches+1)))
def rows (n : Nat) (depth : Depth) := n+cells n depth

private def cell (n : Nat) (depth : Depth) (start len : Nat) (level : Depth) : Fin (rows n depth) :=
  Fin.natAdd n (wire ⟨min len n, by omega⟩
    (wire (⟨min start n, by omega⟩ : Fin (n+1)) (wire (⟨min level.loops depth.loops, by omega⟩ : Fin (depth.loops+1))
      (⟨min level.branches depth.branches, by omega⟩ : Fin (depth.branches+1)))))

private def source (n : Nat) (depth : Depth) (index : Nat) : Fin (rows n depth) :=
  if h : index < n then Fin.castAdd (cells n depth) ⟨index,h⟩ else cell n depth 0 0 ⟨0,0⟩

private def rename (f : Fin a → Fin b) : Decision a → Decision b
  | .value x => .value x
  | .follow r => .follow (f r)
  | .inspect r i y no => .inspect (f r) i (rename f y) (rename f no)

private theorem rename_eq (f : Fin a → Fin b) (s : File b) (d : Decision a) :
    answer s (rename f d) = answer (s ∘ f) d := by
  induction d <;> simp [rename,answer, *]

private def followComplete (first next : Fin r) : Decision r :=
  matchBits first (List.finRange 8) 1 (.follow next) (.follow first)

private theorem followComplete_eq (s : File r) (first next : Fin r) :
    answer s (followComplete first next) = if s first = 1 then s next else s first := by
  have all : ∀ b : Fin 256, tagMatch (List.finRange 8) b.val.toUInt8 1 = decide (b.val.toUInt8 = 1) := by decide +kernel
  unfold followComplete
  rw [matchBits_eq]
  have h := all (s first).toFin
  simpa [tagMatch,answer] using congrArg (fun p : Bool => if p then s next else s first) h

private def localRow (n : Nat) (depth : Depth) (start size : Nat) (level : Depth) (r : Fin (2*size+1)) : Fin (rows n depth) :=
  if r.val < size then source n depth (start+size-r.val-1)
  else cell n depth (start+size-(r.val-size)) (r.val-size) level

private def repeatBranch (n : Nat) (depth : Depth) (start len : Nat) (level : Depth) : Decision (rows n depth) :=
  if len < 3 || level.loops = 0 then .value 0 else
  lookup (source n depth (start+2)) (len-3)
    (fun size => followComplete (cell n depth (start+3) size {level with loops := level.loops-1})
      (cell n depth (start+3+size) (len-3-size) level)) (List.finRange 8).reverse 0

private def digits (s : File countRows) (initial : Nat) (xs : List (Fin countRows)) : Nat :=
  xs.foldl (fun x r => 256*x+(s r).toNat) initial

private theorem digits_lower (s : File countRows) (initial : Nat) (xs : List (Fin countRows)) :
    initial ≤ digits s initial xs := by
  induction xs generalizing initial with
  | nil => simp [digits]
  | cons r rs ih =>
    change initial ≤ digits s (256*initial+(s r).toNat) rs
    exact Nat.le_trans (by omega) (ih _)

/-- Inspect extended CompactSize fields most significant byte first. A
prefix over the enclosing interval bound prunes every suffix below it. -/
private def field (cap : Nat) (f : Nat → Decision countRows) : List (Fin countRows) → Nat → Decision countRows
  | [], pre => if pre ≤ cap then f pre else .value 0
  | r::rs, pre =>
    if 256*pre > cap then .value 0 else
    lookup r (cap-256*pre) (fun b => field cap f rs (256*pre+b)) (List.finRange 8).reverse 0

private theorem field_eq (s : File countRows) (cap : Nat) (f : Nat → Decision countRows) (xs : List (Fin countRows)) (pre : Nat) :
    answer s (field cap f xs pre) =
      if digits s pre xs ≤ cap then answer s (f (digits s pre xs)) else 0 := by
  induction xs generalizing pre with
  | nil => by_cases h : pre ≤ cap <;> simp [field,digits,h,answer]
  | cons r rs ih =>
    have floor := digits_lower s (256*pre+(s r).toNat) rs
    change _ = if digits s (256*pre+(s r).toNat) rs ≤ cap then _ else _
    by_cases past : 256*pre > cap
    · simp [field,past,answer,show ¬digits s (256*pre+(s r).toNat) rs ≤ cap by omega]
    · simp only [field,past,if_false,lookup_eq,byteAddr]
      by_cases fit : (s r).toNat ≤ cap-256*pre
      · simpa only [if_pos fit,digits,List.foldl_cons] using ih (256*pre+(s r).toNat)
      · simp [fit,show ¬digits s (256*pre+(s r).toNat) rs ≤ cap by omega]

private def extent (width : Nat) (atByte : Nat → Fin countRows) :=
  (List.range width).reverse.map (fun i => atByte (1+i))

private def fmt (tag : Nat) : Nat × Nat :=
  if tag = 253 then (2,253) else if tag = 254 then (4,65536) else (8,4294967296)

private def compact (atByte : Nat → Fin countRows) (available cap : Nat) (k : Nat → Nat → Decision countRows) : Decision countRows :=
  if available = 0 then .value 0 else
  lookup (atByte 0) 255 (fun tag =>
    if tag < 253 then (if tag ≤ cap then k tag 1 else .value 0) else
    let (width,minimum) := fmt tag
    if available ≤ width || cap < minimum then .value 0 else
    field cap (fun v => if minimum ≤ v then k v (1+width) else .value 0) (extent width atByte) 0)
    (List.finRange 8).reverse 0

private def parseCompact (s : File countRows) (atByte : Nat → Fin countRows) (available cap : Nat) : Option (Nat × Nat) := do
  guard (0 < available)
  let tag := (s (atByte 0)).toNat
  if tag < 253 then
    guard (tag ≤ cap)
    return (tag,1)
  let (width,minimum) := fmt tag
  guard (width < available)
  let v := digits s 0 (extent width atByte)
  guard (minimum ≤ v ∧ v ≤ cap)
  return (v,1+width)

private theorem compact_eq (s : File countRows) (atByte : Nat → Fin countRows) (available cap : Nat) (k : Nat → Nat → Decision countRows) :
    answer s (compact atByte available cap k) =
      ((parseCompact s atByte available cap).map (fun p => answer s (k p.1 p.2))).getD 0 := by
  by_cases empty : available = 0
  · simp [empty,compact,parseCompact,answer,guard,failure]
  have tagBound : (s (atByte 0)).toNat ≤ 255 := by have := (s (atByte 0)).toNat_lt; omega
  simp only [compact,empty,if_false,lookup_eq,byteAddr,if_pos tagBound]
  by_cases small : (s (atByte 0)).toNat < 253
  · by_cases fit : (s (atByte 0)).toNat ≤ cap <;>
      simp [parseCompact,small,fit,answer,guard,failure,Nat.pos_of_ne_zero empty]
  · simp only [small,if_false]
    generalize eq : fmt (s (atByte 0)).toNat = params
    obtain ⟨width,minimum⟩ := params
    by_cases room : width < available
    · by_cases minRoom : minimum ≤ cap
      · by_cases canonical : minimum ≤ digits s 0 (extent width atByte) <;>
          by_cases fits : digits s 0 (extent width atByte) ≤ cap <;>
          simp [parseCompact,small,eq,room,show ¬cap < minimum by omega,show ¬available ≤ width by omega,
            Nat.pos_of_ne_zero empty,field_eq,guard,pure,canonical,fits,answer,failure]
      · have outside : ¬(minimum ≤ digits s 0 (extent width atByte) ∧ digits s 0 (extent width atByte) ≤ cap) := by omega
        simp [parseCompact,small,eq,room,show cap < minimum by omega,Nat.pos_of_ne_zero empty,outside,answer,guard,failure]
    · simp [parseCompact,small,eq,room,show available ≤ width by omega,Nat.pos_of_ne_zero empty,answer,guard,failure]

private theorem digits_le (s : File countRows) (xs : List (Fin countRows)) :
    digits s 0 xs.reverse = VM.littleEndian (xs.map s) := by
  induction xs with
  | nil => rfl
  | cons r rs ih =>
    simp only [digits,List.reverse_cons,List.foldl_append,List.foldl_cons,List.foldl_nil,List.map_cons,
      VM.littleEndian,List.foldr_cons]
    change 256*digits s 0 rs.reverse+(s r).toNat = _
    rw [ih, Nat.add_comm]
    rfl

private def bytesAt (s : File countRows) (atByte : Nat → Fin countRows) (available : Nat) : List UInt8 :=
  (List.range available).map (fun j => s (atByte j))

private theorem bytesAt_cons (s : File countRows) (atByte : Nat → Fin countRows) (a : Nat) :
    bytesAt s atByte (a+1) = s (atByte 0)::bytesAt s (fun j => atByte (1+j)) a := by
  simp [bytesAt, List.range_succ_eq_map, List.map_map, Nat.add_comm]

private theorem digits_eq (s : File countRows) (atByte : Nat → Fin countRows) (w n : Nat) (fit : w ≤ n) :
    digits s 0 (extent w atByte) = VM.littleEndian ((bytesAt s (fun j => atByte (1+j)) n).take w) := by
  simp only [extent,List.map_reverse,digits_le,bytesAt,List.map_map,← List.map_take,List.take_range,Nat.min_eq_left fit]
  rfl

private def wireCompact (bs : List UInt8) (cap : Nat) : Option (Nat × Nat) := do
  let (v,rest) ← VM.readCompact bs
  guard (v ≤ cap)
  return (v,bs.length-rest.length)

/-- CompactSize is canonical under the same rule as the source framer.
The second component is the exact number of input bytes consumed. -/
private theorem parseCompact_source (s : File countRows) (atByte : Nat → Fin countRows) (available cap : Nat) :
    parseCompact s atByte available cap = wireCompact (bytesAt s atByte available) cap := by
  cases available with
  | zero => simp [parseCompact,wireCompact,bytesAt,VM.readCompact,guard,failure]
  | succ n =>
    let tag := s (atByte 0)
    let tail := bytesAt s (fun j => atByte (1+j)) n
    have len : tail.length = n := by simp [tail,bytesAt]
    rw [bytesAt_cons]
    change parseCompact s atByte (n+1) cap = wireCompact (tag::tail) cap
    by_cases tiny : tag < 253
    · have small : tag.toNat < 253 := tiny
      by_cases fits : tag.toNat ≤ cap <;>
        simp [parseCompact,wireCompact,VM.readCompact,tag,
          small,tiny,fits,guard,failure]
    · have big : ¬tag.toNat < 253 := tiny
      have tag_eq (b : UInt8) : tag.toNat = b.toNat ↔ tag = b := UInt8.toNat_inj
      have p : (tag.toNat = 253) ↔ tag = 253 := tag_eq 253
      have q : (tag.toNat = 254) ↔ tag = 254 := tag_eq 254
      let w := (fmt tag.toNat).1
      let minimum := (fmt tag.toNat).2
      have shape : fmt tag.toNat = (if tag = 253 then (2,253) else if tag = 254 then (4,65536) else (8,4294967296)) := by
        simp [fmt,p,q]
      have eqp : fmt tag.toNat = (w,minimum) := rfl
      simp only [wireCompact,VM.readCompact,tiny,if_false,← shape,eqp]
      simp only [parseCompact,show 0 < n+1 by omega,guard,if_true,pure,bind,Option.bind_some]
      change (if tag.toNat < 253 then _ else _) = _
      simp only [big,if_false]
      change (do
        guard (w < n+1)
        let value := digits s 0 (extent w atByte)
        guard (minimum ≤ value ∧ value ≤ cap)
        pure (value,1+w) : Option (Nat × Nat)) = _
      by_cases room : w ≤ n
      · have enough : (tail.take w).length = w := by simp [len,Nat.min_eq_left room]
        have little : digits s 0 (extent w atByte) = VM.littleEndian (tail.take w) := digits_eq s atByte w n room
        have used : n+1-(n-w) = 1+w := by omega
        by_cases canonical : minimum ≤ VM.littleEndian (tail.take w) <;>
          by_cases fits : VM.littleEndian (tail.take w) ≤ cap <;>
            simp [show w < n+1 by omega,little,enough,canonical,fits,len,used,guard,pure,failure]
      · have short : min w tail.length ≠ w := by rw [len]; omega
        simp [show ¬w < n+1 by omega,short,guard,failure]


private def probeRow (n i : Nat) : Fin (n+1) := ⟨min i n,by omega⟩

private def probeCode (kind : Option Nat) (v : Nat) : UInt8 :=
  match kind with
  | none => 1
  | some k => (v.testBit k).toNat.toUInt8

/-- One output wire of the bounded CompactSize decoder. Each selected
leaf writes either its validity bit or the requested numeric result bit. -/
private def probeBody (n cap : Nat) (kind : Option Nat) :=
  lower (emit (probeRow n n) (compact (probeRow n) n cap fun v _ => .value (probeCode kind v)))

private def probeFile (bs : List UInt8) : File (bs.length+1) := fun r => bs[r.val]?.getD 0

private def probe (bs : List UInt8) (cap : Nat) (kind : Option Nat) : Bool :=
  ((run (probeBody bs.length cap kind) (pack (bits (probeFile bs)))).map
    (fun f => f (wire (probeRow bs.length bs.length) (0 : Fin 8)))).getD false

private theorem bytes_input (bs : List UInt8) :
    bytesAt (probeFile bs) (probeRow bs.length) bs.length = bs := by
  apply List.ext_getElem (by simp [bytesAt])
  intro i hi h
  simp [bytesAt,probeFile,probeRow,Nat.min_eq_left (Nat.le_of_lt h),List.getElem?_eq_getElem h]

private theorem probe_eq (bs : List UInt8) (cap : Nat) (kind : Option Nat) :
    probe bs cap kind =
      ((wireCompact bs cap).map (fun p => (kind.map (fun k => p.1.testBit k)).getD true)).getD false := by
  unfold probe probeBody
  rw [lower_correct,emit_eq,compact_eq,parseCompact_source,bytes_input]
  simp only [Option.map_some,Option.getD_some]
  change view (pack _) _ (0 : Fin 8) = _
  rw [view_pack]
  simp only [bits,put,if_true]
  cases h : wireCompact bs cap with
  | none => simp [answer,probeCode]
  | some p =>
    obtain ⟨v,w⟩ := p
    cases kind with
    | none => simp [answer,probeCode]
    | some k => cases eq : v.testBit k <;> simp [answer,probeCode,eq]

private def readBits (b : Nat → Bool) : Nat → Nat
  | 0 => 0
  | k+1 => (b k).toNat * 2^k + readBits b k

private theorem readBits_eq (v k : Nat) : readBits v.testBit k = v%2^k := by
  induction k with
  | zero => simp [readBits,Nat.mod_one]
  | succ k ih =>
    rw [readBits,ih,Nat.mod_pow_succ,Nat.testBit_eq_decide_div_mod_eq]
    rcases Nat.mod_two_eq_zero_or_one (v/2^k) with even|odd
    · simp [even]
    · simp [odd,Nat.add_comm]

def readCompact (bs : List UInt8) (cap : Nat) : Option (Nat × List UInt8) :=
  if probe bs cap none then
    let v := readBits (fun k => probe bs cap (some k)) (cap.log2+1)
    some (v,bs.drop (Wire.compactWidth v))
  else none

private theorem parsed_suffix (bs rest : List UInt8) (v : Nat) (h : VM.readCompact bs = some (v,rest)) :
    bs.drop (Wire.compactWidth v) = rest := by
  cases bs with
  | nil => contradiction
  | cons tag tail =>
    obtain ⟨header,eq⟩ := Wire.CPolicyFrame.prefix_width tag tail rest v h
    simp [header,Nat.add_comm 1,eq]

theorem readCompact_eq (bs : List UInt8) (cap : Nat) : readCompact bs cap =
    (do let (v,rest) ← VM.readCompact bs; guard (v ≤ cap); return (v,rest)) := by
  cases h : VM.readCompact bs with
  | none => simp [readCompact,probe_eq,wireCompact,h]
  | some p =>
    obtain ⟨v,rest⟩ := p
    by_cases fit : v ≤ cap
    · have bound := Nat.lt_of_le_of_lt fit (@Nat.lt_log2_self cap)
      simp [readCompact,probe_eq,wireCompact,h,fit,guard,readBits_eq,Nat.mod_eq_of_lt bound,parsed_suffix bs rest v h]
    · simp [readCompact,probe_eq,wireCompact,h,fit,guard,failure]

private def readCompactPacked (bs : List UInt8) (cap : Nat) : Option (Nat × List UInt8) := do
  let (v,rest) ← Compact.read bs
  guard (!Arithmetic.lt cap v)
  return (v,rest)

@[csimp] theorem readCompact_packed : readCompact = readCompactPacked := by
  funext bs cap
  simp [readCompact_eq,readCompactPacked,Compact.read_eq,Arithmetic.lt_eq]

private def includeThen (src : Fin r) (next : Decision r) : Decision r :=
  matchBits src (List.finRange 8) 1 next (.follow src)

private theorem includeThen_eq (s : File r) (src : Fin r) (next : Decision r) :
    answer s (includeThen src next) = if s src = 1 then answer s next else s src := by
  have all : ∀ b : Fin 256, tagMatch (List.finRange 8) b.val.toUInt8 1 = decide (b.val.toUInt8 = 1) := by decide +kernel
  unfold includeThen
  rw [matchBits_eq]
  simpa [tagMatch,answer] using congrArg (fun p : Bool => if p then answer s next else s src) (all (s src).toFin)

private def ifBranch (n : Nat) (depth : Depth) (start len : Nat) (level : Depth) : Decision (rows n depth) :=
  if len < 2 || level.branches = 0 then .value 0 else
  let avail := len-2
  compact (fun j => source n depth (start+2+j)) avail avail fun yes yw =>
    compact (fun j => source n depth (start+2+yw+j)) (avail-yw) (avail-yw-yes) fun no nw =>
      if 2+yw+nw+yes+no > len then .value 0 else
      let body := start+2+yw+nw
      let inside := {level with branches := level.branches-1}
      includeThen (cell n depth body yes inside)
        (followComplete (cell n depth (body+yes) no inside)
          (cell n depth (body+yes+no) (len-2-yw-nw-yes-no) level))

private def ifValue (n : Nat) (depth : Depth) (start len : Nat) (level : Depth) (s : File (rows n depth)) : UInt8 :=
  if len < 2 || level.branches = 0 then 0 else Id.run do
  let avail := len-2
  let some (yes,yw) := parseCompact s (fun j => source n depth (start+2+j)) avail avail | return 0
  let some (no,nw) := parseCompact s (fun j => source n depth (start+2+yw+j)) (avail-yw) (avail-yw-yes) | return 0
  if 2+yw+nw+yes+no > len then return 0
  let body := start+2+yw+nw
  let inside := {level with branches := level.branches-1}
  let t := s (cell n depth body yes inside)
  if t ≠ 1 then return t
  let f := s (cell n depth (body+yes) no inside)
  if f ≠ 1 then return f
  return s (cell n depth (body+yes+no) (len-2-yw-nw-yes-no) level)

private theorem ifBranch_eq (n : Nat) (depth : Depth) (start len : Nat) (level : Depth) (s : File (rows n depth)) :
    answer s (ifBranch n depth start len level) = ifValue n depth start len level s := by
  simp only [ifBranch,ifValue,Id.run,pure]
  split
  · rfl
  · rw [compact_eq]
    cases first : parseCompact s (fun j => source n depth (start+2+j)) (len-2) (len-2) with
    | none => rfl
    | some p =>
      obtain ⟨yes,yw⟩ := p
      simp only [Option.map_some,Option.getD_some,compact_eq]
      cases second : parseCompact s (fun j => source n depth (start+2+yw+j)) (len-2-yw) (len-2-yw-yes) with
      | none => rfl
      | some p =>
        obtain ⟨no,nw⟩ := p
        simp only [Option.map_some,Option.getD_some]
        split <;> simp [answer,includeThen_eq,followComplete_eq,ite_not]

private def transition (n : Nat) (depth : Depth) (start len : Nat) (level : Depth) : Decision (rows n depth) :=
  if start+len > n then .value 0 else
  match len with
  | 0 => .value 1
  | j+1 =>
    let plain := rename (localRow n depth start (j+1) level) (step (headIndex j))
    matchBits (source n depth start) (List.finRange 8) 80 (repeatBranch n depth start (j+1) level)
      (matchBits (source n depth start) (List.finRange 8) 83 (ifBranch n depth start (j+1) level) plain)

private def repeatValue (n : Nat) (depth : Depth) (start len : Nat) (level : Depth) (s : File (rows n depth)) : UInt8 :=
  if len < 3 || level.loops = 0 then 0 else
  let count := (s (source n depth (start+2))).toNat
  if count ≤ len-3 then
    let inner := s (cell n depth (start+3) count {level with loops := level.loops-1})
    if inner = 1 then s (cell n depth (start+3+count) (len-3-count) level) else inner
  else 0

private theorem repeatBranch_eq (n : Nat) (depth : Depth) (start len : Nat) (level : Depth) (s : File (rows n depth)) :
    answer s (repeatBranch n depth start len level) = repeatValue n depth start len level s := by
  simp only [repeatBranch,repeatValue]
  split
  · rfl
  · rw [lookup_eq,byteAddr,followComplete_eq]

private def plainValue (n : Nat) (depth : Depth) (start j : Nat) (level : Depth) (s : File (rows n depth)) : UInt8 :=
  let localFile := s ∘ localRow n depth start (j+1) level
  let ix := headIndex j
  framed localFile ix (localFile (inRow (j+1) ix)) (tail localFile ix)

private def value (n : Nat) (depth : Depth) (start len : Nat) (level : Depth) (s : File (rows n depth)) : UInt8 :=
  if start+len > n then 0 else
  match len with
  | 0 => 1
  | j+1 => if s (source n depth start) = 80 then repeatValue n depth start (j+1) level s
    else if s (source n depth start) = 83 then
      ifValue n depth start (j+1) level s else plainValue n depth start j level s

private theorem transition_eq (n : Nat) (depth : Depth) (start len : Nat) (level : Depth) (s : File (rows n depth)) :
    answer s (transition n depth start len level) = value n depth start len level s := by
  unfold transition value
  split
  · rfl
  · cases len with
    | zero => rfl
    | succ j =>
      have matchByte (r : Fin (rows n depth)) (v : UInt8) (y no : Decision (rows n depth)) :
          answer s (matchBits r (List.finRange 8) v y no) = if s r = v then answer s y else answer s no := by
        have h : tagMatch (List.finRange 8) (s r) v = decide (s r = v) := by
          apply Bool.eq_iff_iff.mpr
          simp only [tagMatch,List.all_eq_true,beq_iff_eq,decide_eq_true_eq]
          constructor
          · intro h
            apply UInt8.toBitVec_inj.mp
            exact BitVec.eq_of_getLsbD_eq fun i hi => h ⟨i,hi⟩ (List.mem_finRange _)
          · intro eq i _
            rw [eq]
        rw [matchBits_eq]
        unfold tagMatch at h
        simp only [h,decide_eq_true_eq]
      have eqn : answer s (rename (localRow n depth start (j+1) level) (step (headIndex j))) =
          plainValue n depth start j level s := by
        rw [rename_eq]
        apply step_eq
        · simp [tail]
        · apply tail_encoded
      simp only [matchByte,repeatBranch_eq,ifBranch_eq,eqn]

private structure Coord where
  start : Nat
  len : Nat
  level : Depth

private def schedule (n : Nat) (depth : Depth) : List Coord :=
  (List.range (n+1)).flatMap fun len =>
    (List.range (n+1-len)).flatMap fun start =>
      (List.range (depth.loops+1)).flatMap fun loops =>
        (List.range (depth.branches+1)).map fun branches => ⟨start,len,⟨loops,branches⟩⟩

private def stages (n : Nat) (depth : Depth) : List Coord → Program (rows n depth) 8
  | [] => .skip
  | p::more => .seq
    (emit (cell n depth p.start p.len p.level) (transition n depth p.start p.len p.level))
    (stages n depth more)

private def table (n : Nat) (depth : Depth) (s : File (rows n depth)) : List Coord → File (rows n depth)
  | [] => s
  | p::more => table n depth (put s (cell n depth p.start p.len p.level) (value n depth p.start p.len p.level s)) more

private theorem stages_eq (n : Nat) (depth : Depth) (coords : List Coord) (s : File (rows n depth)) :
    eval (stages n depth coords) (pack (bits s)) = some (pack (bits (table n depth s coords))) := by
  induction coords generalizing s with
  | nil => rfl
  | cons p rest ih => simp only [stages,table,eval,emit_eq,transition_eq,Option.bind_some,ih]

def program (n : Nat) (depth : Depth) := lower (stages n depth (schedule n depth))

/-- One scalar invocation computes every subrange and depth at once, for
arbitrary wire bytes and arbitrary initial contents of the summary rows. -/
theorem program_eq (n : Nat) (depth : Depth) (s : File (rows n depth)) :
    run (program n depth) (pack (bits s)) = some (pack (bits (table n depth s (schedule n depth)))) := by
  rw [program,lower_correct,stages_eq]

private def inputs (bs : List UInt8) (depth : Depth) : File (rows bs.length depth) :=
  fun r => bs[r.val]?.getD 0

def read (n : Nat) (depth : Depth) (out : Frame (rows n depth * 8)) : Result :=
  let dst := cell n depth 0 n depth
  if out (wire dst (1 : Fin 8)) then
    if out (wire dst (0 : Fin 8)) then .needsContext else .success
  else if out (wire dst (0 : Fin 8)) then .complete else .invalid

def scan (bs : List UInt8) (depth : Depth) : Result :=
  ((run (program bs.length depth) (pack (bits (inputs bs depth)))).map (read bs.length depth)).getD .invalid

theorem scan_eq (bs : List UInt8) (depth : Depth) :
    scan bs depth = read bs.length depth (pack (bits (table bs.length depth (inputs bs depth) (schedule bs.length depth)))) := by
  simp only [scan,program_eq,Option.map_some,Option.getD_some]

theorem run_bytes (bs : Vector UInt8 n) (depth : Depth) :
    (run (program n depth) (pack (bits (fun r => bs.toArray[r.val]?.getD 0)))).map (read n depth) =
      some (scan bs.toList depth) := by
  obtain ⟨⟨xs⟩,rfl⟩ := bs
  rw [program_eq, Option.map_some, scan_eq]
  change some (read xs.length depth (pack (bits (table xs.length depth _ _)))) = _
  simp only [Vector.toList, ← Array.getElem?_toList]
  rfl

private def scanPacked (bs : List UInt8) (depth : Depth) : Result :=
  read bs.length depth (pack (bits (table bs.length depth (inputs bs depth) (schedule bs.length depth))))

@[csimp] theorem scan_packed : scan = scanPacked := by
  funext bs depth
  exact scan_eq bs depth

#guard scan [0x50, 255, 0] ⟨1,0⟩ == .complete
#guard scan [0x50, 0, 1, 0xf0, 0xb0] ⟨1,0⟩ == .success
#guard scan [0x50, 0, 2, 0x60, 1, 0x20] ⟨1,0⟩ == .invalid
#guard scan [0x50, 0, 3, 0x50, 0, 0] ⟨1,0⟩ == .invalid
#guard scan [0x50, 0, 3, 0x50, 0, 0] ⟨2,0⟩ == .complete
#guard scan [0x50, 0, 2, 0x5c, 0] ⟨1,0⟩ == .needsContext

#guard scan [0x53,0,1,1,0xf0,0] ⟨0,1⟩ == .success
#guard scan [0x53,0,0,1,0,0xf0] ⟨0,1⟩ == .invalid
#guard scan [0x53,0,0,0] ⟨0,0⟩ == .invalid
#guard scan [0x53,0,253,0,0,0] ⟨0,1⟩ == .invalid
#guard scan [0x53,0,0,0,0xf0] ⟨0,1⟩ == .success

end Interval

/-- Header geometry independent of directory state. Only the operand
constructor is used here. Markers and frames needing a context have
already been separated by the compiled header tag. -/
private def geometry (h : UInt8) (bs : List UInt8) : Option Wire.Frame :=
  if h.toNat/16=11 then
    match bs with
    | [] => none
    | k::_ => match policyAction (decide (h.toNat%16=0)) k with
      | .fixed w => Wire.fixed w bs
      | _ => none
  else baseFrame h bs

private theorem isOp {f : Option Wire.Frame} (eq : tagOf f = 1) :
    ∃ a r, f = some (.op a r) := by
  cases f with
  | none => contradiction
  | some f => cases f <;> simp_all [tagOf]

private theorem hasGeometry (h : UInt8) (bs : List UInt8) (tag : headerTag h bs = 1) :
    ∃ a r, geometry h bs = some (.op a r) := by
  unfold headerTag at tag
  unfold geometry
  split
  · rename_i family
    simp only [family,if_true] at tag
    cases bs with
    | nil => simp [tagPolicy] at tag
    | cons k rest =>
      cases act : policyAction (decide (h.toNat%16=0)) k <;>
        simp only [tagPolicy,act] at tag ⊢ <;> first | contradiction | exact isOp tag
  · rename_i family
    simp only [family,if_false] at tag
    split at tag <;> first | contradiction | exact isOp tag

private theorem parts (h : UInt8) (bs a r : List UInt8) (p : geometry h bs = some (.op a r)) :
    bs = a++r := by
  unfold geometry at p
  split at p
  · cases bs with
    | nil => contradiction
    | cons k rest =>
      dsimp only at p
      split at p <;> first | contradiction | skip
      rw [Wire.CPolicyFrame.fixed_prefix] at p
      split at p <;> first | contradiction | skip
      cases p
      exact (List.take_append_drop ..).symm
  · exact base_parts h bs a r p

private def maskFile (h : UInt8) (bs : List UInt8) (k : Nat) : File (2*(bs.length+1)+1) := fun r =>
  if r.val ≤ bs.length then headFile h bs r else
  ((bs.length - (r.val-(bs.length+1))).testBit k).toNat.toUInt8

private theorem mask_encoded (h : UInt8) (bs : List UInt8) (k : Nat) :
    Encoded (maskFile h bs k) (headIndex bs.length) bs := by
  intro j hj
  have first := head_encoded h bs j hj
  change bs[j]? = some (if bs.length-j-1 ≤ bs.length then _ else _)
  rw [if_pos (by omega)]
  exact first

private theorem mask_head (h : UInt8) (bs : List UInt8) (k : Nat) :
    maskFile h bs k (inRow (bs.length+1) (headIndex bs.length)) = h := by
  simp [maskFile,inRow,headIndex,headFile]

private theorem mask_value (h : UInt8) (bs a r : List UInt8) (k : Nat) (op : geometry h bs = some (.op a r)) :
    framed (maskFile h bs k) (headIndex bs.length) h bs = (a.length.testBit k).toNat.toUInt8 := by
  have shape := parts h bs a r op
  have fits : a.length ≤ bs.length := by simp [shape]
  have follow : outcome (maskFile h bs k) (headIndex bs.length) (some (.op a r)) =
      (a.length.testBit k).toNat.toUInt8 := by
    change (if h : a.length ≤ bs.length then maskFile _ _ _ (outRow _ (bs.length-a.length) _) else 0) = _
    rw [dif_pos fits]
    simp [maskFile,outRow,show ¬bs.length+1+(bs.length-a.length) ≤ bs.length by omega,show bs.length-(bs.length-a.length) = a.length by omega]
  unfold geometry at op
  unfold framed
  split
  · rename_i family
    simp only [family,if_true] at op
    cases bs with
    | nil => contradiction
    | cons kind rest =>
      dsimp only [framedPolicy] at *
      split at op <;> first | contradiction | skip
      rename_i act
      simpa only [act,op] using follow
  · rename_i family
    simp only [family,if_false] at op
    have constant : h.toNat/16 ≠ 2 := by intro eq; simp [baseFrame,eq,Wire.frame] at op
    by_cases nested : h = 80
    · subst h
      cases bs with
      | nil => contradiction
      | cons count left =>
        cases left with
        | nil => contradiction
        | cons size body =>
          change ((Wire.span size.toNat body).bind (fun p => some (Wire.Frame.loop count p.1 p.2))) = _ at op
          cases e : Wire.span size.toNat body <;> simp [e] at op
    · have normal : ¬controlHeader h := by
        rintro (rfl|rfl|rfl|rfl|rfl|rfl) <;> first | contradiction | cases op
      simp [constant,normal,op,follow]

private def widthBit (h : UInt8) (bs : List UInt8) (k : Nat) : Bool :=
  ((run (headerBody bs.length) (pack (bits (maskFile h bs k)))).map
    (fun f => f (wire (outRow (bs.length+1) (bs.length+1) (by omega)) (0 : Fin 8)))).getD false

private theorem widthBit_eq (h : UInt8) (bs a r : List UInt8) (k : Nat) (op : geometry h bs = some (.op a r)) :
    widthBit h bs k = a.length.testBit k := by
  unfold widthBit headerBody
  rw [lower_correct,emit_eq,step_eq _ _ bs rfl (mask_encoded h bs k),mask_head,mask_value h bs a r k op]
  simp only [Option.map_some,Option.getD_some]
  change view (pack _) _ (0 : Fin 8) = _
  rw [view_pack]
  simp only [bits,put,if_true]
  cases a.length.testBit k <;> decide

private def operandWidth (h : UInt8) (bs : List UInt8) : Nat :=
  if classify h bs = 1 then Interval.readBits (widthBit h bs) (bs.length.log2+1) else 0

private theorem operandWidth_eq (h : UInt8) (bs a r : List UInt8) (tag : headerTag h bs = 1)
    (op : geometry h bs = some (.op a r)) : operandWidth h bs = a.length := by
  have w : widthBit h bs = a.length.testBit := funext fun i => widthBit_eq h bs a r i op
  have fit : a.length ≤ bs.length := by simp [parts h bs a r op]
  simp [operandWidth,classify_eq,tag,w,Interval.readBits_eq,Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt fit Nat.lt_log2_self)]

private def selectedWidth (h : UInt8) (bs : List UInt8) : Nat :=
  if h.toNat/16 = 11 then
    match bs with
    | [] => 0
    | k::_ => match policyAction (decide (h.toNat%16=0)) k with
      | .fixed n => n
      | _ => 0
  else if h.toNat/16 = 1 then (hashWidth bs).getD 0
  else if h.toNat/16 = 9 then 3
  else if h.toNat/16 = 10 then 3
  else if h.toNat/16 = 12 then (ReleaseEqualFields.width bs).getD 0
  else if h.toNat/16 = 3 then 3
  else if h.toNat/16 = 5 ∧ scalarEffect h then 1
  else (Wire.CScanBase.operandWidth (h.toNat/16).toUInt8 (bs[0]?.getD 0) (bs[1]?.getD 0) (bs[4]?.getD 0)).toNat

private theorem fixedWidth (w : Nat) (bs a r : List UInt8) (op : Wire.fixed w bs = some (.op a r)) : w = a.length := by
  rw [Wire.CPolicyFrame.fixed_prefix] at op
  split at op <;> first | contradiction | skip
  rename_i fit
  cases op
  simp [Nat.min_eq_left fit]

private theorem selectedWidth_eq (h : UInt8) (bs a r : List UInt8) (op : geometry h bs = some (.op a r)) :
    selectedWidth h bs = a.length := by
  unfold geometry at op
  unfold selectedWidth
  split at op
  · rename_i pol
    simp only [pol,if_true]
    cases bs with
    | nil => contradiction
    | cons k rest =>
      cases act : policyAction (decide (h.toNat%16=0)) k <;>
        simp only [act] at op ⊢ <;> first | contradiction | exact fixedWidth _ _ _ _ op
  · rename_i ordinary
    by_cases hash : h.toNat/16 = 1
    · simp only [baseFrame,hash,if_true,hashWidth_eq] at op
      cases eq : hashWidth bs with
      | none => simp [eq] at op
      | some n =>
        simp only [eq,Option.bind_some] at op
        simpa [ordinary,hash,eq] using fixedWidth n bs a r op
    simp only [baseFrame,hash,if_false] at op
    by_cases digits : h.toNat/16 = 9
    · rw [if_pos digits] at op
      rw [if_neg ordinary,if_neg hash,if_pos digits]
      exact fixedWidth _ _ _ _ op
    rw [if_neg digits] at op
    by_cases reduce : h.toNat/16 = 10
    · rw [if_pos reduce] at op
      rw [if_neg ordinary,if_neg hash,if_neg digits,if_pos reduce]
      exact (ReleaseReductionFields.width op).symm
    rw [if_neg reduce] at op
    by_cases equal : h.toNat/16 = 12
    · rw [if_pos equal,ReleaseEqualFields.width_eq] at op
      by_cases marker : h = 207
      · rw [if_pos marker] at op; cases op
      rw [if_neg marker] at op
      cases eq : ReleaseEqualFields.width bs with
      | none => simp [eq] at op
      | some k =>
        simp only [eq,Option.bind_some] at op
        simpa [ordinary,equal,eq] using fixedWidth k bs a r op
    rw [if_neg equal] at op
    rw [if_neg ordinary,if_neg hash,if_neg digits,if_neg reduce,if_neg equal]
    by_cases slice : h.toNat/16 = 3
    · rw [if_pos slice] at op
      obtain ⟨_,_,_,eq,_,size,_⟩ := ReleaseSliceFields.operands op
      cases eq
      simp [slice,size,ReleaseSliceFields.size]
    rw [if_neg slice] at op
    by_cases scalar : h.toNat/16 = 5 ∧ scalarEffect h
    · rw [if_pos scalar] at op
      rw [if_neg slice,if_pos scalar]
      exact fixedWidth _ _ _ _ op
    rw [if_neg scalar] at op
    rw [← Wire.decodeFrame_eq] at op
    simp only [slice,scalar,if_false]
    have notMark : h ≠ 207 := by intro eq; subst h; cases op
    simp only [Wire.decodeFrame,notMark,if_false] at op
    have byteBound := h.toNat_lt
    have families : h.toNat/16=0 ∨ h.toNat/16=1 ∨ h.toNat/16=2 ∨ h.toNat/16=3 ∨
        h.toNat/16=4 ∨ h.toNat/16=5 ∨ h.toNat/16=6 ∨ h.toNat/16=7 ∨ h.toNat/16=8 ∨
        h.toNat/16=9 ∨ h.toNat/16=10 ∨ h.toNat/16=12 ∨ h.toNat/16=13 ∨ h.toNat/16=14 ∨ h.toNat/16=15 := by omega
    rcases families with hf|hf|hf|hf|hf|hf|hf|hf|hf|hf|hf|hf|hf|hf|hf
    all_goals rw [hf] at op ⊢
    all_goals first | (solve | cases op) | exact fixedWidth _ _ _ _ op | skip
    by_cases loop : h = 80
    · subst h
      cases bs with
      | nil => cases op
      | cons count rest =>
        cases rest with
        | nil => cases op
        | cons size body =>
          change ((Wire.span size.toNat body).bind (fun p => some (Wire.Frame.loop count p.1 p.2))) = _ at op
          cases e : Wire.span size.toNat body <;> simp [e] at op
    · simp [loop] at op

private def packedWidth (h : UInt8) (bs : List UInt8) : Nat :=
  if classifyPacked h bs = 1 then selectedWidth h bs else 0

@[csimp] theorem operandWidth_packed : operandWidth = packedWidth := by
  funext h bs
  by_cases tag : headerTag h bs = 1
  · obtain ⟨a,r,op⟩ := hasGeometry h bs tag
    simp [packedWidth,← classify_packed,classify_eq,tag,operandWidth_eq h bs a r tag op,selectedWidth_eq h bs a r op]
  · simp [packedWidth,operandWidth,← classify_packed,classify_eq,tag]

private theorem geometry_frame (d : ReleaseControl.Directory) (mode : Option Nat) (loops : Nat) (h : UInt8)
    (bs a r : List UInt8) (op : geometry h bs = some (.op a r)) :
    ReleaseControl.frame d mode loops h bs = some (.ordinary (.op a r)) := by
  by_cases pol : h.toNat/16 = 11
  · have call : h ≠ 92 := by intro e; subst h; contradiction
    have batch : h ≠ 93 := by intro e; subst h; contradiction
    have restore : h ≠ 94 := by intro e; subst h; contradiction
    have cond : h ≠ 83 := by intro e; subst h; contradiction
    cases bs with
    | nil => simp [geometry,pol] at op
    | cons k rest =>
      simp only [geometry,pol,if_true] at op
      split at op <;> first | contradiction | skip
      rename_i w act
      have zero : (h.toNat%16=0) ↔ h=176 := by rw [← UInt8.toNat_inj]; change _ ↔ h.toNat=176; omega
      by_cases invalid : ReleaseControl.policyMarker k.toNat = true
      · simp [policyAction,invalid] at act
      · by_cases extra : 64 ≤ k.toNat ∧ k.toNat ≤ 166
        · simp [policyAction,invalid,extra] at act
        · simp only [ReleaseControl.frame,call,restore,or_self,batch,cond,if_false,pol,ReleaseControl.policy,Wire.CPolicyFrame.frame_eq]
          cases form : ReleaseSliceFields.policyForm k
          case some => simp [policyAction,invalid,extra,form] at act
          simp [extra,invalid]
          by_cases product : ReleaseProduct.handles k
          · simp [policyAction,invalid,extra,form,product] at act
            subst w
            simp [product,op]
          rw [if_neg product]
          by_cases ext : 42 ≤ k.toNat ∧ k.toNat ≤ 46
          · simp [policyAction,invalid,extra,form,product,ext] at act
            subst w
            simp [ext,op]
          · simp [policyAction,invalid,extra,form,product,ext,zero] at act
            simp only [ext,if_false]
            by_cases mark : ¬h=176 ∧ Wire.CPolicyFrame.requiresZero k = true
            · simp [mark] at act
            · simp only [mark,if_false] at *
              have fmt : (Wire.CPolicyFrame.format k).toNat ≤ 8 := by
                have bound : ∀ b : Fin 256, (Wire.CPolicyFrame.format b.val.toUInt8).toNat ≤ 8 := by decide +kernel
                simpa using bound k.toFin
              generalize (Wire.CPolicyFrame.format k).toNat = v at *
              have values : v=0 ∨ v=1 ∨ v=2 ∨ v=3 ∨ v=4 ∨ v=5 ∨ v=6 ∨ v=7 ∨ v=8 := by omega
              rcases values with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
                first | contradiction | (simp at act; subst w; simp [Wire.CPolicyFrame.framed,op])
  · simp [geometry,pol] at op
    have constant : h.toNat/16 ≠ 2 := by intro eq; simp [baseFrame,eq,Wire.frame] at op
    have call : h ≠ 92 := by intro e; subst h; cases op
    have batch : h ≠ 93 := by intro e; subst h; cases op
    have restore : h ≠ 94 := by intro e; subst h; cases op
    have cond : h ≠ 83 := by intro e; subst h; cases op
    by_cases effect : h.toNat/16 = 5
    · have curve : h ≠ 85 := by intro e; subst h; cases op
      by_cases rep : h = 80
      · subst h
        change Wire.frame 80 bs = some (.op a r) at op
        simp [ReleaseControl.frame,op]
      simp [baseFrame,effect] at op
      simp [ReleaseControl.frame,call,restore,or_self,batch,cond,effect,rep,effect_frame h bs effect rep curve,op]
    by_cases hash : h.toNat/16 = 1 <;> by_cases digits : h.toNat/16 = 9 <;> by_cases reduce : h.toNat/16 = 10 <;> by_cases equal : h.toNat/16 = 12 <;> by_cases slice : h.toNat/16 = 3 <;>
      simp [baseFrame,hash,digits,reduce,equal,slice,effect] at op <;> simp [ReleaseControl.frame,pol,op,call,restore,or_self,batch,cond,hash,constant,digits,reduce,equal,slice,effect]

private def exactHeader (d : ReleaseControl.Directory) (mode : Option Nat) (loops : Nat) (h : UInt8) (bs : List UInt8) :=
  if classify h bs = 1 then
    let n := operandWidth h bs
    some (.ordinary (.op (bs.take n) (bs.drop n)) : ReleaseControl.Frame)
  else readHeader d mode loops h bs

private theorem exactHeader_eq : exactHeader = Scanner.frame := by
  funext d mode loops h bs
  by_cases tag : headerTag h bs = 1
  · obtain ⟨a,r,op⟩ := hasGeometry h bs tag
    simp only [exactHeader,classify_eq,tag,if_true,operandWidth_eq h bs a r tag op,
      Scanner.frame_eq,geometry_frame d mode loops h bs a r op]
    simp [parts h bs a r op]
  · simp [exactHeader,classify_eq,tag,readHeader_eq]

private def exactHeaderPacked (d : ReleaseControl.Directory) (mode : Option Nat) (loops : Nat) (h : UInt8) (bs : List UInt8) :=
  let result := classifyPacked h bs
  if result = 1 then
    let n := selectedWidth h bs
    some (.ordinary (.op (bs.take n) (bs.drop n)) : ReleaseControl.Frame)
  else if byteEq h 80 then repeatFrame bs
  else if result = 0 then none
  else if result = 2 then some (.ordinary .success)
  else Scanner.frame d mode loops h bs

@[csimp] theorem exactHeader_packed : exactHeader = exactHeaderPacked := by
  funext d mode loops h bs
  simp only [exactHeader,exactHeaderPacked,readHeader,operandWidth_packed,packedWidth,← classify_packed]
  split <;> rename_i tag <;> first | rfl | simp [tag]

private def ifFrame (cond : UInt8) (sizes : List UInt8) : Option ReleaseControl.Frame := do
  let (t,more) ← Interval.readCompact sizes sizes.length
  let (f,bodies) ← Interval.readCompact more more.length
  let (yes,afterYes) ← Framing.span t bodies
  let (no,rest) ← Framing.span f afterYes
  return .ordinary (.branch cond (2+Wire.compactWidth t+Wire.compactWidth f) yes no rest)

private theorem after_le (bs rest : List UInt8) (v : Nat) (p : VM.readCompact bs = some (v,rest)) :
    rest.length ≤ bs.length := by
  rw [← Interval.parsed_suffix bs rest v p]
  simp

private theorem ifFrame_eq (d : ReleaseControl.Directory) (mode : Option Nat) (loops : Nat) (cond : UInt8) (sizes : List UInt8) :
    ifFrame cond sizes = Scanner.frame d mode loops 83 (cond::sizes) := by
  rw [Scanner.frame_eq]
  have frame : ReleaseControl.frame d mode loops 83 (cond::sizes) =
      (do let (t,more) ← VM.readCompact sizes
          let (f,bodies) ← VM.readCompact more
          let (yes,afterYes) ← Wire.span t bodies
          let (no,rest) ← Wire.span f afterYes
          return ReleaseControl.Frame.ordinary (.branch cond (2+Wire.compactWidth t+Wire.compactWidth f) yes no rest)) := by
    cases mode <;> change (Option.bind (do
      let (t,more) ← VM.readCompact sizes
      let (f,bodies) ← VM.readCompact more
      let (yes,afterYes) ← Wire.span t bodies
      let (no,rest) ← Wire.span f afterYes
      pure (Wire.Frame.branch cond (2+Wire.compactWidth t+Wire.compactWidth f) yes no rest)) (fun f => some (ReleaseControl.Frame.ordinary f))) = _ <;>
      simp [bind, Option.bind_assoc]
  rw [frame]
  simp only [ifFrame,Interval.readCompact_eq,Framing.span_eq]
  cases a : VM.readCompact sizes with
  | none => rfl
  | some pair =>
    obtain ⟨t,more⟩ := pair
    cases b : VM.readCompact more with
    | none => by_cases h : t ≤ sizes.length <;> simp [b,h,guard,failure]
    | some pair =>
      obtain ⟨f,bodies⟩ := pair
      have hm := after_le sizes more t a
      have hb := after_le more bodies f b
      by_cases tfit : t ≤ sizes.length
      · by_cases ffit : f ≤ more.length
        · simp [b,tfit,ffit,guard]
        · have excessive (rest : List UInt8) (le : rest.length ≤ bodies.length) :
              Wire.span f rest = none := by
            have bad : min f rest.length ≠ f := by omega
            simp [Wire.span,bad]
          simp [b,guard,tfit,ffit,failure]
          cases sy : Wire.span t bodies with
          | none => rfl
          | some pair =>
            obtain ⟨yes,rest⟩ := pair
            have hrest : rest.length ≤ bodies.length := by
              simp [Wire.span] at sy
              obtain ⟨_,rfl,rfl⟩ := sy
              simp
            simp [excessive rest hrest]
      · have bad : min t bodies.length ≠ t := by omega
        simp [tfit,b,guard,failure,Wire.span,bad]


def read (d : ReleaseControl.Directory) (mode : Option Nat) (loops : Nat) (h : UInt8) (bs : List UInt8) :=
  if byteEq h 83 then
    match bs with
    | cond::sizes => ifFrame cond sizes
    | _ => exactHeader d mode loops h bs
  else exactHeader d mode loops h bs

theorem read_eq : read = Scanner.frame := by
  funext d mode loops h bs
  simp only [read,exactHeader_eq,byteEq_eq,beq_iff_eq]
  by_cases cond : h = 83
  · subst h
    cases bs with
    | nil => rfl
    | cons sel sizes => exact ifFrame_eq d mode loops sel sizes
  · simp [cond]

namespace HeaderChoice

/-- Read the transition's output pins directly from caller byte lanes.
Successor rows are constants for each queried bit, so no intermediate
copy of the opcode or its tail is required. -/
private def inspect (p : Source m) (yes no : Body m) : Body m :=
  match p with | .literal v => if v then yes else no | .pin i => .branch i yes no

private theorem inspected (p : Source m) (f : Frame m) (yes no : Body m) :
    run (inspect p yes no) f = if p.read f then run yes f else run no f := by
  cases p with
  | literal b => cases b <;> rfl
  | pin i => rfl

private def test (pins : Fin rows → Fin 8 → Source m) (bit : Fin 8) (yes no : Body m) : Decision rows → Body m
  | .value v => if v.toBitVec.getLsbD bit.val then yes else no
  | .follow r => inspect (pins r bit) yes no
  | .inspect r i y n => inspect (pins r i) (test pins bit yes no y) (test pins bit yes no n)

private theorem tested (pins : Fin rows → Fin 8 → Source m) (s : File rows) (f : Frame m)
    (encoded : ∀ r i, (pins r i).read f = (s r).toBitVec.getLsbD i.val) (bit : Fin 8) (yes no : Body m)
    (d : Decision rows) : run (test pins bit yes no d) f =
      if (answer s d).toBitVec.getLsbD bit.val then run yes f else run no f := by
  induction d with
  | value v => cases b : v.toBitVec.getLsbD bit.val <;> simp only [test,answer,b,Bool.false_eq_true,if_false,if_true]
  | follow r => rw [test,inspected,encoded]; rfl
  | inspect r i y n hy hn =>
    cases b : (s r).toBitVec.getLsbD i.val <;> simp only [test,inspected,encoded,b,answer,hy,hn,Bool.false_eq_true,if_false,if_true]

private def lanes (n : Nat) (bytes : UlebSelect.BytePins m) (mask : Option Nat)
    (r : Fin (2*(n+1)+1)) (i : Fin 8) : Source m :=
  if r.val≤n then .pin (bytes (n-r.val) i) else
  let v : UInt8 := match mask with | none => 1 | some k => ((n-(r.val-(n+1))).testBit k).toNat.toUInt8
  .literal (v.toBitVec.getLsbD i.val)

private theorem lanes_eq (bytes : UlebSelect.BytePins m) (h : UInt8) (bs : List UInt8) (f : Frame m)
    (enc : UlebSelect.Encoded bytes f (h::bs)) (mask : Option Nat) (r : Fin (2*(bs.length+1)+1)) (i : Fin 8) :
    (lanes bs.length bytes mask r i).read f =
      ((match mask with | none => headFile h bs r | some k => maskFile h bs k r)).toBitVec.getLsbD i.val := by
  by_cases atHead : r.val=bs.length
  · have at0 := enc 0 (by simp) i
    cases mask <;> simp [lanes,headFile,maskFile,Source.read,atHead,at0]
  · by_cases before : r.val<bs.length
    · have idx : bs.length-r.val=(bs.length-r.val-1)+1 := by omega
      have atByte := enc ((bs.length-r.val-1)+1) (by simp; omega) i
      simp only [List.getElem_cons_succ] at atByte
      have valid : bs.length-r.val-1<bs.length := by omega
      have readByte : f (bytes (bs.length-r.val) i) = bs[bs.length-r.val-1].toBitVec.getLsbD i.val :=
        (congrArg (fun j => f (bytes j i)) idx).trans atByte
      cases mask <;> simp only [lanes,headFile,maskFile,Source.read,Nat.le_of_lt before,atHead,before,
        if_true,if_false,readByte,List.getElem?_eq_getElem valid,Option.getD_some]
    · cases mask <;> simp [lanes,headFile,maskFile,Source.read,show ¬r.val≤bs.length by omega,atHead,before]

private def query (n : Nat) (bytes : UlebSelect.BytePins m) (mask : Option Nat) (bit : Fin 8) (yes no : Body m) :=
  test (lanes n bytes mask) bit yes no (step (headIndex n))

private theorem tag_eq (bytes : UlebSelect.BytePins m) (h : UInt8) (bs : List UInt8) (f : Frame m)
    (enc : UlebSelect.Encoded bytes f (h::bs)) (bit : Fin 8) (yes no : Body m) :
    run (query bs.length bytes none bit yes no) f =
      if (headerTag h bs).toBitVec.getLsbD bit.val then run yes f else run no f := by
  rw [query,tested _ (headFile h bs) _ (lanes_eq _ _ _ _ enc none),step_eq _ _ bs rfl (head_encoded h bs),head_row,framed_at_head]

private theorem extent_eq (bytes : UlebSelect.BytePins m) (h : UInt8) (bs a r : List UInt8) (f : Frame m)
    (enc : UlebSelect.Encoded bytes f (h::bs)) (op : geometry h bs=some (.op a r)) (k : Nat) (yes no : Body m) :
    run (query bs.length bytes (some k) 0 yes no) f =
      if a.length.testBit k then run yes f else run no f := by
  rw [query,tested _ (maskFile h bs k) _ (lanes_eq _ _ _ _ enc (some k)),step_eq _ _ bs rfl (mask_encoded h bs k),
    mask_head,mask_value _ _ _ _ k op]
  cases a.length.testBit k <;> rfl

private def width (n : Nat) (bytes : UlebSelect.BytePins m) (next : Nat → Body m) : Nat → Nat → Body m
  | 0,base => next base
  | k+1,base => query n bytes (some k) 0 (width n bytes next k (base+2^k)) (width n bytes next k base)

private theorem width_eq (bytes : UlebSelect.BytePins m) (h : UInt8) (bs a r : List UInt8) (f : Frame m)
    (enc : UlebSelect.Encoded bytes f (h::bs)) (op : geometry h bs=some (.op a r)) (next : Nat → Body m) (k base : Nat) :
    run (width bs.length bytes next k base) f = run (next (base+a.length%2^k)) f := by
  induction k generalizing base with
  | zero => simp [width,Nat.mod_one]
  | succ k ih =>
    rw [width,extent_eq _ _ _ _ _ _ enc op,Nat.mod_pow_succ]
    rcases Nat.mod_two_eq_zero_or_one (a.length/2^k) with h|h <;>
      simp [Nat.testBit_eq_decide_div_mod_eq,h,ih,Nat.add_assoc,Nat.add_comm (a.length%2^k) (2^k)]

/-- The ordinary continuation receives the number of bytes following its
header. Every contextual policy and REPEAT selects the fourth handler. -/
def body (n : Nat) (bytes : UlebSelect.BytePins m) (invalid marker : Body m) (ordinary : Nat → Body m)
    (context : Body m) : Body m :=
  query n bytes none 1 (query n bytes none 0 context marker)
    (query n bytes none 0 (width n bytes ordinary (n.log2+1) 0) invalid)

theorem body_eq (bytes : UlebSelect.BytePins m) (h : UInt8) (bs : List UInt8) (f : Frame m)
    (enc : UlebSelect.Encoded bytes f (h::bs)) (invalid marker : Body m) (ordinary : Nat → Body m) (context : Body m) :
    run (body bs.length bytes invalid marker ordinary context) f =
      run (match (classify h bs).toNat with
        | 0 => invalid | 1 => ordinary (operandWidth h bs) | 2 => marker | _ => context) f := by
  rw [body,tag_eq _ _ _ _ enc,tag_eq _ _ _ _ enc,tag_eq _ _ _ _ enc,classify_eq]
  have bound := tag_bound h bs
  have casesTag : headerTag h bs=0 ∨ headerTag h bs=1 ∨ headerTag h bs=2 ∨ headerTag h bs=3 := by
    simp only [← UInt8.toNat_inj,UInt8.reduceToNat]; omega
  rcases casesTag with tag|tag|tag|tag
  · rw [tag]; rfl
  · obtain ⟨a,r,op⟩ := hasGeometry _ _ tag
    have fit : a.length ≤ bs.length := by simp [parts h bs a r op]
    rw [tag,operandWidth_eq _ _ _ _ tag op]
    change run (width bs.length bytes ordinary (bs.length.log2+1) 0) f = run (ordinary a.length) f
    rw [width_eq _ _ _ _ _ _ enc op, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt fit Nat.lt_log2_self),Nat.zero_add]
  · rw [tag]; rfl
  · rw [tag]; rfl

inductive Action where
  | invalid | marker | ordinary (operands : Nat) | context

def action (h : UInt8) (bs : List UInt8) : Action :=
  match (classify h bs).toNat with
  | 0 => .invalid | 1 => .ordinary (operandWidth h bs) | 2 => .marker | _ => .context

theorem run_action (bytes : UlebSelect.BytePins m) (h : UInt8) (bs : List UInt8) (f : Frame m)
    (enc : UlebSelect.Encoded bytes f (h::bs)) (k : Action → Body m) :
    run (body bs.length bytes (k .invalid) (k .marker) (fun w => k (.ordinary w)) (k .context)) f =
      run (k (action h bs)) f := by
  rw [body_eq _ _ _ _ enc]
  unfold action
  split <;> rfl

private theorem context_family (h : UInt8) (bs : List UInt8) (tag : classify h bs=3) :
    (h.toNat/16=2 ∨ controlHeader h) ∨ h.toNat/16=11 := by
  have fixed (n : Nat) : advance n bs ≠ 3 := by unfold advance; split <;> decide
  have vector (n : Nat) : vec n bs ≠ 3 := by
    unfold vec; split <;> first | decide | apply fixed
  simp only [classify_packed,classifyPacked,Nat.shiftRight_eq_div_pow,show 2^4=16 by decide] at tag
  have hash : tagOf (ReleaseHashFields.frame bs) ≠ 3 := by
    rw [hashWidth_eq]
    cases hashWidth bs with
    | none => exact (by decide : (0 : UInt8) ≠ 3)
    | some n => simpa only [advance_eq,Option.bind_some] using fixed n
  have red : tagOf (ReleaseReductionFields.frame bs) ≠ 3 := by
    unfold ReleaseReductionFields.frame
    split <;> first | solve | simp [tagOf] | split <;> simp [tagOf]
  have slice : tagOf (ReleaseSliceFields.frame .short [] bs) ≠ 3 := by
    rw [ReleaseSliceFields.scan_eq]
    split <;> first | solve | simp [tagOf] | split <;> simp [tagOf]
  split at tag <;> first | exact False.elim (fixed _ tag) | exact False.elim (vector _ tag) | exact False.elim (hash tag) | exact False.elim (slice tag) | exact False.elim (red tag) | contradiction | (right; assumption) | (left; left; assumption) | skip
  · split at tag
    · left; right; assumption
    · split at tag <;> first | exact False.elim (fixed _ tag) | contradiction
  · rw [ReleaseEqualFields.width_eq] at tag
    split at tag
    · contradiction
    cases eq : ReleaseEqualFields.width bs with
    | none => simp [eq,tagOf] at tag
    | some k =>
      simp only [eq,Option.bind_some] at tag
      rw [← advance_eq] at tag
      exact False.elim (fixed k tag)

/-- All data-independent framing classes are exact. Only constants, control headers and
the contextual policy family can reach the remaining continuation. -/
theorem action_source (h : UInt8) (bs : List UInt8) (d : ReleaseControl.Directory) (mode : Option Nat) (loops : Nat) :
    match action h bs with
    | .invalid => ReleaseControl.frame d mode loops h bs = none
    | .marker => ReleaseControl.frame d mode loops h bs = some (.ordinary .success)
    | .ordinary w => ReleaseControl.frame d mode loops h bs = some (.ordinary (.op (bs.take w) (bs.drop w)))
    | .context => (h.toNat/16=2 ∨ controlHeader h) ∨ h.toNat/16=11 := by
  have bounds := tag_bound h bs
  have casesTag : headerTag h bs=0 ∨ headerTag h bs=1 ∨ headerTag h bs=2 ∨ headerTag h bs=3 := by
    simp only [← UInt8.toNat_inj,UInt8.reduceToNat]; omega
  have correct := header_sound d mode loops h bs
  simp only [action,classify_eq]
  rcases casesTag with tag|tag|tag|tag
  · rw [tag]; rw [tag] at correct
    rcases correct with bad|obs; · contradiction
    cases got : ReleaseControl.frame d mode loops h bs with
    | none => rfl
    | some x => rw [got] at obs; cases x with
      | special _ _ => simp [observed] at obs
      | ordinary w => cases w <;> simp [observed] at obs
  · obtain ⟨a,r,op⟩ := hasGeometry _ _ tag
    rw [tag,operandWidth_eq _ _ _ _ tag op,geometry_frame d mode loops h bs a r op]
    simp [parts h bs a r op]
  · rw [tag]; rw [tag] at correct
    rcases correct with bad|obs; · contradiction
    cases got : ReleaseControl.frame d mode loops h bs with
    | none => rw [got] at obs; contradiction
    | some x => rw [got] at obs; cases x with
      | special _ _ => simp [observed] at obs
      | ordinary w => cases w <;> first | rfl | simp [observed] at obs
  · rw [tag]; exact context_family h bs (by rwa [classify_eq])

end HeaderChoice
end RegScript.NanoBase.CompiledScan

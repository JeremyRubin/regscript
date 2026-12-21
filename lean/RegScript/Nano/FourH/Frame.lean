import RegScript.Nano.FourH.Stream

namespace RegScript.NanoBase.Auth.DecodedFrame
open Compile BankProgram WordFrame RegScript.NanoBase.Auth.Stream

def maximum := 4000000
private def words (n : Nat) := rows n*64
private def recentAt := words maximum
private def headerAt := recentAt + words 0
private def literalAt := headerAt + words (Groups.capacity 19 7)
private def distanceAt := literalAt + words (Groups.capacity 400 15)
private def physicalAt := distanceAt + words (Groups.capacity 37 15)
private def rawAt := physicalAt + 22
def size (bytes : Nat) := rawAt + 8*bytes

local macro "extent" : tactic => `(tactic|
  (simp only [size,rawAt,physicalAt,distanceAt,literalAt,headerAt,recentAt,words,rows,Groups.capacity,maximum] at *; omega))

private theorem fitsHistory (n : Nat) (fit : n ≤ maximum) : words n ≤ recentAt := by
  unfold recentAt words rows; omega

private theorem off (a b n m all : Nat) (ha : a+n ≤ all) (hb : b+m ≤ all)
    (apart : a+n ≤ b ∨ b+m ≤ a) (i : Fin m) :
    (Layout.slice a ha).localPin ((Layout.slice b hb).pin i) = none := by
  have := i.isLt
  simp [Layout.slice]; omega

private def history (bytes n : Nat) (fit : n ≤ maximum) : Layout (words n) (size bytes) :=
  Layout.slice 0 (by have := fitsHistory n fit; unfold size rawAt physicalAt distanceAt literalAt headerAt; omega)
private def recent (bytes : Nat) : Layout (words 0) (size bytes) :=
  Layout.slice recentAt (by unfold size rawAt physicalAt distanceAt literalAt headerAt; omega)
private def header (bytes : Nat) : Region 19 7 (size bytes) :=
  Layout.slice headerAt (by change headerAt + words _ ≤ _; unfold size rawAt physicalAt distanceAt literalAt; omega)
private def literal (bytes : Nat) : Region 400 15 (size bytes) :=
  Layout.slice literalAt (by change literalAt + words _ ≤ _; unfold size rawAt physicalAt distanceAt; omega)
private def distance (bytes : Nat) : Region 37 15 (size bytes) :=
  Layout.slice distanceAt (by change distanceAt + words _ ≤ _; unfold size rawAt physicalAt; omega)

/-- The serialized physical witness size is a separate little-endian
22-bit scalar. Values above four million may all be encoded as 4000001. -/
def physical (bytes : Nat) : Layout 22 (size bytes) :=
  Layout.slice physicalAt (by unfold size rawAt; omega)

def raw (bytes : Nat) : Layout (8*bytes) (size bytes) := Layout.slice rawAt (by exact Nat.le_refl _)

def lengthPin (bytes : Nat) (i : Fin 64) : Fin (size bytes) := (history bytes maximum (by exact Nat.le_refl _)).pin (wire (inp maximum) i)

def bytePin (bytes : Nat) (idx : Fin maximum) (j : Fin 8) : Fin (size bytes) :=
  (history bytes maximum (by exact Nat.le_refl _)).pin (wire (slot idx) ⟨j.val, by have := j.isLt; omega⟩)

@[simp] theorem lengthPin_val (i : Fin 64) : (lengthPin bytes i).val = i.val := by simp [lengthPin,history,inp,wire,Layout.slice]

@[simp] theorem bytePin_val (idx : Fin maximum) (j : Fin 8) :
    (bytePin bytes idx j).val = (3+idx.val)*64+j.val := by simp [bytePin,history,BankProgram.slot,wire,Layout.slice]

theorem raw_above (i : Fin (8*bytes)) : (3+maximum)*64 ≤ ((raw bytes).pin i).val := by
  change (3+maximum)*64 ≤ rawAt+i.val
  extent

private def books (bytes : Nat) : Tables (size bytes) bytes where
  raw := (raw bytes).pin
  header := header bytes
  literal := literal bytes
  distance := distance bytes
  rawHeader := off _ _ _ _ _ (by extent) (by extent) (.inl (by change headerAt+words _ ≤ rawAt; unfold rawAt physicalAt distanceAt literalAt; omega))
  rawLiteral := off _ _ _ _ _ (by extent) (by extent) (.inl (by change literalAt+words _ ≤ rawAt; unfold rawAt physicalAt distanceAt; omega))
  rawDistance := off _ _ _ _ _ (by extent) (by extent) (.inl (by change distanceAt+words _ ≤ rawAt; unfold rawAt physicalAt; omega))
  apart := off _ _ _ _ _ (by extent) (by extent) (.inr (by change literalAt+words _ ≤ distanceAt; exact Nat.le_refl _))

private def decoder (bytes n : Nat) (fit : n ≤ maximum) : Decoder (size bytes) n bytes where
  books := books bytes
  window := {
    history := history bytes n fit
    recent := recent bytes
    offHistory := off _ _ _ _ _ (by extent) (by extent) (.inr (by change 0+words n ≤ recentAt; simpa using fitsHistory n fit))
    offRecent := off _ _ _ _ _ (by extent) (by extent) (.inl (by change 0+words n ≤ recentAt; simpa using fitsHistory n fit)) }
  rawH := off _ _ _ _ _ (by extent) (by extent) (.inl (by change 0+words n ≤ rawAt; have := fitsHistory n fit; unfold rawAt physicalAt distanceAt literalAt headerAt; omega))
  rawR := off _ _ _ _ _ (by extent) (by extent) (.inl (by change recentAt+words 0 ≤ rawAt; unfold rawAt physicalAt distanceAt literalAt headerAt; omega))
  litH := off _ _ _ _ _ (by extent) (by extent) (.inl (by change 0+words n ≤ literalAt; have := fitsHistory n fit; unfold literalAt headerAt; omega))
  litR := off _ _ _ _ _ (by extent) (by extent) (.inl (by change recentAt+words 0 ≤ literalAt; unfold literalAt headerAt; omega))
  distH := off _ _ _ _ _ (by extent) (by extent) (.inl (by change 0+words n ≤ distanceAt; have := fitsHistory n fit; unfold distanceAt literalAt headerAt; omega))
  distR := off _ _ _ _ _ (by extent) (by extent) (.inl (by change recentAt+words 0 ≤ distanceAt; unfold distanceAt literalAt headerAt; omega))

/-- Output rows start at pin zero for every declared output length.
The same length and chronological byte addresses serve all size branches. -/
def length (bytes : Nat) (f : Frame (size bytes)) := number (fun i => f (lengthPin bytes i))

def byte (bytes : Nat) (f : Frame (size bytes)) (idx : Fin maximum) : UInt8 :=
  ⟨(BitVec.ofBoolListLE (List.ofFn (fun j : Fin 8 => f (bytePin bytes idx j)))).cast (by simp)⟩

theorem byte_bit (f : Frame (size bytes)) (idx : Fin maximum) (j : Fin 8) :
    (byte bytes f idx).toBitVec.getLsbD j.val = f (bytePin bytes idx j) := by
  simp only [byte,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,
    List.getElem?_ofFn,j.isLt,dite_true,Option.getD_some]

def output (bytes : Nat) (f : Frame (size bytes)) : Bytes :=
  List.ofFn fun i : Fin (length bytes f) => if h : i.val < maximum then byte bytes f ⟨i.val,h⟩ else 0

theorem output_length (bytes : Nat) (f : Frame (size bytes)) : (output bytes f).length = length bytes f := by simp [output]

theorem output_byte (bytes : Nat) (f : Frame (size bytes)) (i : Fin maximum) (live : i.val < length bytes f) :
    (output bytes f)[i.val]! = byte bytes f i := by simp [output,live,i.isLt]

private theorem output_eq {bytes n : Nat} {fit : n ≤ maximum} (f : Frame (size bytes)) (xs : Bytes)
    (ok : History.Live n xs ((history bytes n fit).get f)) : output bytes f = xs.reverse := by
  have actual : length bytes f = xs.length := ok.position
  apply List.ext_getElem
  · simp [output,actual]
  · intro j _ inside
    have live : j < xs.length := by simpa using inside
    have small : j < maximum := Nat.lt_of_lt_of_le live (Nat.le_trans ok.room fit)
    simp only [output,List.getElem_ofFn,dif_pos small]
    apply UInt8.toBitVec_inj.mp
    apply BitVec.eq_of_getLsbD_eq
    intro bit hbit
    rw [byte_bit f ⟨j,small⟩ ⟨bit,hbit⟩]
    have same := congrFun (ok.byte ⟨j,live⟩) (⟨bit,by omega⟩ : Fin 64)
    change f (bytePin bytes ⟨j,small⟩ ⟨bit,hbit⟩) = _
    change f (bytePin bytes ⟨j,small⟩ ⟨bit,hbit⟩) = xs.reverse[j]!.toNat.testBit bit at same
    rw [getElem!_pos xs.reverse j inside] at same
    exact same

def encode (bs : ByteArray) (amount : Nat) : Frame (size bs.size) :=
  (raw bs.size).put ((physical bs.size).put (fun _ => false) (fun i => (min amount 4000001).testBit i.val)) (Symbol.bitAt bs ·.val)

theorem encode_raw (bs : ByteArray) (amount : Nat) (i : Fin (8*bs.size)) :
    encode bs amount ((raw bs.size).pin i) = Symbol.bitAt bs i.val := by
  simp [encode,Layout.put,Layout.read_pin]

def amount (bytes : Nat) (f : Frame (size bytes)) : Nat :=
  address ((List.finRange 22).reverse.map (physical bytes).pin) 0 f

theorem encode_amount (bs : ByteArray) (paid : Nat) : amount bs.size (encode bs paid) = min paid 4000001 := by
  let v := min paid 4000001
  have sep (i : Fin 22) : (raw bs.size).localPin ((physical bs.size).pin i) = none :=
    off _ _ _ _ _ (by extent) (by extent) (.inr (by change physicalAt+22 ≤ rawAt; exact Nat.le_refl _)) i
  have pins (i : Fin 22) : encode bs paid ((physical bs.size).pin i) = v.testBit i.val := by
    simp [encode,Layout.put,sep,Layout.read_pin,v]
  have same : (List.finRange 22).reverse.map Fin.val = (List.range 22).reverse := by decide +kernel
  have word := readRange v 22 0
  rw [←same,List.foldl_map] at word
  have fits : v < 2^22 := by dsimp [v]; omega
  unfold amount address
  rw [List.foldl_map]
  simp only [pins]
  simpa only [Nat.zero_mul,Nat.zero_add,Nat.mod_eq_of_lt fits] using word

private theorem tagValue (bs : ByteArray) : FourHNative.peek ⟨bs,0⟩ 8 = (bs[0]?.getD 0).toNat := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases low : i < 8
  · rw [FourHNative.peek_bit _ (by decide) low]; simp [Nat.div_eq_of_lt low,Nat.mod_eq_of_lt low]
  · have pow := Nat.pow_le_pow_right (by decide : 0 < 2) (show 8 ≤ i by omega)
    have val : FourHNative.peek ⟨bs,0⟩ 8 < 2^8 := Nat.mod_lt _ (Nat.two_pow_pos 8)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le val pow),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (UInt8.toNat_lt _) pow)]

private def readSize (bytes : Nat) (next : Nat → Body (size bytes)) : Body (size bytes) :=
  if 4 ≤ bytes then RawField.take (raw bytes).pin 0 8 fun tag _ =>
    if tag=4 then RawField.take (raw bytes).pin 8 22 (fun n _ => next n) else .reject
  else .reject

private theorem readSize_eq (bs : ByteArray) (f : Frame (size bs.size)) (next : Nat → Body (size bs.size))
    (input : ∀ i, f ((raw bs.size).pin i) = Symbol.bitAt bs i.val) :
    run (readSize bs.size next) f = (FourHWire.declaredSize bs).bind (fun n => run (next n) f) := by
  have tag : (bs[0]?.getD 0).toNat = 4 ↔ bs[0]? = some 4 := by
    cases bs[0]? with
    | none => decide
    | some b => simp only [Option.getD_some,Option.some.injEq]; change b.toNat = (4 : UInt8).toNat ↔ _; rw [UInt8.toNat_inj]
  by_cases backed : 4 ≤ bs.size
  · have enough8 : 0+8 ≤ bs.size*8 := by omega
    have enough22 : 8+22 ≤ bs.size*8 := by omega
    rw [readSize,if_pos backed,RawField.take_eq bs _ 0 8 (by decide) _ f input,
      FourHNative.bits_eq_peek _ (by decide),if_pos enough8,Option.bind_some,tagValue]
    by_cases valid : bs[0]? = some 4
    · simp only [if_pos (tag.mpr valid)]
      rw [RawField.take_eq bs _ 8 22 (by decide) _ f input,FourHNative.bits_eq_peek _ (by decide),if_pos enough22]
      simp [FourHWire.declaredSize,guard,valid,FourHNative.bits_eq_peek _ (by decide : 22 ≤ 25),enough22]
    · simp [tag,valid,FourHWire.declaredSize,guard,run,failure]
  · have short : ¬8+22 ≤ bs.size*8 := by omega
    by_cases valid : bs[0]? = some 4 <;>
      simp [readSize,backed,FourHWire.declaredSize,guard,valid,failure,FourHNative.bits_eq_peek _ (by decide : 22 ≤ 25),short,run]

/-- Only the raw stream extent enters compilation. Physical witness
size and the declared output length are both read from frame pins. -/
def body (bytes : Nat) : Body (size bytes) :=
  selectRows (maximum+1) (fun paid =>
    if bytes ≤ paid then readSize bytes fun n =>
      if ok : n ≤ maximum ∧ n ≤ 16*paid then (decoder bytes n ok.1).start 30 else .reject
    else .reject) ((List.finRange 22).reverse.map (physical bytes).pin) 0

theorem body_eq (bs : ByteArray) (paid : Nat) (f : Frame (size bs.size))
    (input : ∀ i, f ((raw bs.size).pin i) = Symbol.bitAt bs i.val)
    (budget : amount bs.size f = min paid 4000001) :
    (run (body bs.size) f).map (output bs.size) = FourHWire.decode bs paid := by
  rw [←FourHNative.bufferedDecode_eq bs paid (fun _ => 0),body,selectRows_eq]
  unfold amount at budget
  rw [budget]
  unfold FourHNative.bufferedDecode
  by_cases allowed : bs.size ≤ paid ∧ paid ≤ maximum
  · have charge : min paid 4000001 = paid := Nat.min_eq_left (by unfold maximum at allowed; omega)
    rw [charge,if_pos (show paid < maximum+1 by omega),if_pos allowed.1,readSize_eq bs _ _ input]
    cases hd : FourHWire.declaredSize bs with
    | none => rfl
    | some n =>
      simp only [Option.bind_some,bind]
      by_cases cap : n ≤ maximum ∧ n ≤ 16*paid
      · have yes : bs.size ≤ paid ∧ paid ≤ 4000000 ∧ n ≤ min 4000000 (16*paid) := by
          change bs.size ≤ paid ∧ paid ≤ maximum ∧ n ≤ min maximum (16*paid); omega
        rw [dif_pos cap,if_pos yes]
        have stream := (decoder bs.size n cap.1).start_eq bs (by unfold maximum at cap; omega) 30 f input (output bs.size)
          (fun g st _ good => output_eq (fit := cap.1) g _ good.history)
        rw [stream]
        cases ht : FourHWire.tables ⟨bs,30⟩ with
        | none => rfl
        | some q =>
          obtain ⟨⟨lc,dc⟩,cur⟩ := q
          simp only [Option.bind_some]
          cases FourHNative.produce lc dc n n ⟨fun _ => 0,0,{}⟩ cur <;> rfl
      · have no : ¬(bs.size ≤ paid ∧ paid ≤ 4000000 ∧ n ≤ min 4000000 (16*paid)) := by
          change ¬(bs.size ≤ paid ∧ paid ≤ maximum ∧ n ≤ min maximum (16*paid)); omega
        simp [cap,no,run]
  · have reject (n : Nat) : ¬(bs.size ≤ paid ∧ paid ≤ 4000000 ∧ n ≤ min 4000000 (16*paid)) := by
      change ¬(bs.size ≤ paid ∧ paid ≤ maximum ∧ n ≤ min maximum (16*paid)); omega
    by_cases high : paid ≤ maximum
    · have charge : min paid 4000001 = paid := Nat.min_eq_left (by unfold maximum at high; omega)
      have tooShort : ¬bs.size ≤ paid := by omega
      cases FourHWire.declaredSize bs <;> simp [charge,show paid < maximum+1 by omega,tooShort,run]
    · have over : ¬min paid 4000001 < maximum+1 := by unfold maximum at *; omega
      cases FourHWire.declaredSize bs <;> simp [over,reject]

def decode (bs : ByteArray) (paid : Nat) : Option Bytes :=
  (run (body bs.size) (encode bs paid)).map (output bs.size)

theorem decode_eq (bs : ByteArray) (paid : Nat) : decode bs paid = FourHWire.decode bs paid :=
  body_eq bs paid _ (encode_raw bs paid) (encode_amount bs paid)

end RegScript.NanoBase.Auth.DecodedFrame

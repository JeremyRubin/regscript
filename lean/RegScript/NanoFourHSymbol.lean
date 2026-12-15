import RegScript.NanoFourHWordFrame
import RegScript.FourHNativeBits

namespace RegScript.NanoBase.Auth.Symbol
open Compile BankProgram WordFrame

private def first (code : FourHWire.Code) : Nat → Nat
  | 0 | 1 => 0
  | w+2 => 2*(first code (w+1) + code[w+1]!.size)

private def entry (code : FourHWire.Code) (w p : Nat) : Option Nat :=
  let f := first code w
  if f ≤ p then (code[w]!)[p-f]? else none

private def keys (lim : Nat) := (lim+1)*2^lim*2
private def capacity (bytes lim : Nat) := bytes + keys lim
private def addr (bytes : Nat) (w : Fin (lim+1)) (p : Fin (2^lim)) (field : Fin 2) : Fin (capacity bytes lim) :=
  let k := wire (wire w p) field
  ⟨bytes+k.val,by have := k.isLt; unfold capacity keys; omega⟩

private theorem pack_at (s : Compile.State r w) (row : Fin r) (i : Fin w) :
    pack s (wire row i) = s row i := by
  change view (pack s) row i = _; rw [view_pack]

private def book (code : FourHWire.Code) (lim : Nat) (bit : Fin 64) : Frame (keys lim) :=
  pack fun key (field : Fin 2) =>
    (pack (rows := lim+1) (width := 2^lim) (fun w p =>
      let value := entry code w.val p.val
      if field.val = 0 then value.isSome else word (value.getD 0) bit)) key

private def input (code : FourHWire.Code) (lim : Nat) (bytes : ByteArray) (cursor : Nat) :
    Store (capacity bytes.size lim) := pack fun r j =>
  if r = inp _ then word cursor j else
    let at_ := r.val-3
    if at_ < bytes.size then word (bytes[at_]?.getD 0).toNat j
    else if h : at_-bytes.size < keys lim then book code lim j ⟨at_-bytes.size,h⟩ else false

private theorem slot_ne_in (i : Fin c) : slot i ≠ inp c := by
  intro h; have := congrArg Fin.val h; simp [inp,slot] at this

private theorem readEntry (code : FourHWire.Code) (bs : ByteArray) (ptr : Nat) (w : Fin (lim+1))
    (p : Fin (2^lim)) (field : Fin 2) :
    view (input code lim bs ptr) (slot (addr bs.size w p field)) = fun j =>
      if field.val = 0 then (entry code w p).isSome else word ((entry code w p).getD 0) j := by
  funext j
  simp only [input,view_pack,if_neg (slot_ne_in _)]
  let k := wire (wire w p) field
  have hk : k.val < keys lim := k.isLt
  have loc : (slot (addr bs.size w p field)).val - 3 = bs.size+k.val := by simp [slot,addr,k]
  rw [loc, if_neg (by omega), dif_pos (by omega)]
  rw [show (⟨bs.size+k.val-bs.size,by omega⟩ : Fin (keys lim)) = k by apply Fin.ext; simp]
  change book code lim j (wire (wire w p) field) = _
  simp only [book,pack_at]

private def raw (bytes lim p : Nat) (h : p < 8*bytes) : Fin (rows (capacity bytes lim) * 64) :=
  wire (slot ⟨p/8,by unfold capacity; omega⟩) ⟨p%8,by omega⟩

private def bitAt (bs : ByteArray) (p : Nat) := (bs[p/8]?.getD 0).toNat.testBit (p%8)

private theorem readRaw (code : FourHWire.Code) (bs : ByteArray) (ptr lim p : Nat) (ok : p < 8*bs.size) :
    input code lim bs ptr (raw bs.size lim p ok) = bitAt bs p := by
  let r : Fin (capacity bs.size lim) := ⟨p/8, by unfold capacity; omega⟩
  change view (input code lim bs ptr) (slot r) _ = _
  simp only [input, view_pack, if_neg (slot_ne_in r)]
  simp [bitAt,word,slot,r,show p/8 < bs.size by omega]

private theorem oneBit (bs : ByteArray) (p : Nat) : FourHWire.bits 1 ⟨bs,p⟩ =
    if p < 8*bs.size then some ((bitAt bs p).toNat, ⟨bs,p+1⟩) else none := by
  rw [FourHNative.bits_eq_peek _ (by decide)]
  have lsb := FourHNative.peek_bit (⟨bs,p⟩ : FourHWire.Cursor) (w := 1) (i := 0) (by decide) (by decide)
  let v := FourHNative.peek ⟨bs,p⟩ 1
  have small : v < 2 := Nat.mod_lt _ (by decide : 0 < 2^1)
  change v.testBit 0 = (bs[(p+0)/8]?.getD 0).toNat.testBit ((p+0)%8) at lsb
  have val : v = (bitAt bs p).toNat := by
    simp only [Nat.add_zero] at lsb
    change v.testBit 0 = bitAt bs p at lsb
    cases h : bitAt bs p <;> rcases (show v = 0 ∨ v = 1 by omega) with eq | eq <;> simp_all
  simp [v] at val
  simp [val,show (p+1 ≤ bs.size*8) ↔ p < 8*bs.size by omega]

private def found (bytes lim pos : Nat) (w : Fin (lim+1)) (p : Fin (2^lim)) :
    Body (rows (capacity bytes lim)*64) :=
  .seq (lower (.set (out _) (.copy (slot (addr bytes w p 1)))))
    (lower (.set (inp _) (.literal (BitVec.ofNat _ (pos+1)))))

/-- Canonical prefix nodes refer to the live flag and symbol stored in
their codebook cell. A missing cell consumes the next raw bit. -/
def walk (bytes lim : Nat) (pos w prefixVal : Nat) : Nat → Body (rows (capacity bytes lim)*64)
  | 0 => .reject
  | left+1 =>
    if ok : pos < 8*bytes ∧ w < lim+1 then
      let path := fun b : Bool =>
        let next := 2*prefixVal+b.toNat
        if valid : next < 2^lim then
          let wi := (⟨w,ok.2⟩ : Fin (lim+1))
          let pi := (⟨next,valid⟩ : Fin (2^lim))
          .branch (wire (slot (addr bytes wi pi 0)) 0) (found bytes lim pos wi pi)
            (walk bytes lim (pos+1) (w+1) next left)
        else .reject
      .branch (raw bytes lim pos ok.1) (path true) (path false)
    else .reject

def body (bytes lim : Nat) : Body (rows (capacity bytes lim)*64) :=
  selectRows (8*bytes+1) (fun p => walk bytes lim p 1 0 lim) (pins (inp _)) 0

private def output (bytes : ByteArray) (lim : Nat) (f : Store (capacity bytes.size lim)) :
    Nat × FourHWire.Cursor :=
  (number (view f (out _)), ⟨bytes,number (view f (inp _))⟩)

private theorem found_eq (code : FourHWire.Code) (bs : ByteArray) (ptr pos : Nat)
    (w : Fin (lim+1)) (p : Fin (2^lim)) (sym : Nat) (hit : entry code w p = some sym)
    (size : sym < 2^64) (backed : pos+1 < 2^64) :
    (run (found bs.size lim pos w p) (input code lim bs ptr)).map (output bs lim) =
      some (sym, ⟨bs,pos+1⟩) := by
  have diff : out (capacity bs.size lim) ≠ inp _ := by intro h; have := congrArg Fin.val h; simp [inp,out] at this
  simp [found,run,lower_correct,copy_eq,putNat,output,read_write,diff,readEntry,hit,
    number_word _ size,number_word _ backed]

def small (code : FourHWire.Code) := code.all fun group => group.all fun s => s < 2^64

private theorem bounded (code : FourHWire.Code) (ready : small code) (w p s : Nat)
    (existsRow : w < code.size) (found_ : (code[w]!)[p]? = some s) : s < 2^64 := by
  have group := Array.all_eq_true.mp ready w existsRow
  have value : s ∈ code[w] := by
    simp [existsRow] at found_
    exact Array.mem_of_getElem? found_
  obtain ⟨i,hi,rfl⟩ := Array.getElem_of_mem value
  exact of_decide_eq_true (Array.all_eq_true.mp group i hi)

private theorem walk_eq (code : FourHWire.Code) (bs : ByteArray) (ptr lim left w prefixVal pos : Nat)
    (smallCode : small code) (boundedInput : 8*bs.size < 2^64)
    (depth : w+left ≤ lim+1) (groups : w+left ≤ code.size)
    (nonzero : 0 < w) (prefixBound : prefixVal < 2^(w-1)) (reached : first code w ≤ 2*prefixVal) :
    (run (walk bs.size lim pos w prefixVal left) (input code lim bs ptr)).map (output bs lim) =
      FourHWire.walkSymbol code w prefixVal (first code w) left ⟨bs,pos⟩ := by
  induction left generalizing pos w prefixVal with
  | zero => rfl
  | succ left ih =>
    have wh : w < lim+1 := by omega
    have row : w < code.size := by omega
    rw [FourHWire.walkSymbol]
    simp only [bind, StateT.bind]
    rw [oneBit,walk]
    by_cases has : pos < 8*bs.size
    · let b := bitAt bs pos
      let q := 2*prefixVal+b.toNat
      have low : first code w ≤ q := by dsimp [q]; omega
      have bitBound : b.toNat ≤ 1 := by cases b <;> decide
      have within : q < 2^w := by
        have eqn : 2^w = 2^(w-1)*2 := by cases w <;> simp_all [Nat.pow_succ]
        dsimp [q]; omega
      have qbound : q < 2^lim := Nat.lt_of_lt_of_le within (Nat.pow_le_pow_right (by decide) (by omega))
      let wi : Fin (lim+1) := ⟨w,wh⟩
      let pi : Fin (2^lim) := ⟨q,qbound⟩
      rw [dif_pos ⟨has,wh⟩,run,readRaw,if_pos has]
      have choose (path : Bool → Body (rows (capacity bs.size lim)*64)) :
          (if b then run (path true) (input code lim bs ptr) else run (path false) (input code lim bs ptr)) =
          run (path b) (input code lim bs ptr) := by cases b <;> rfl
      let path : Bool → Body (rows (capacity bs.size lim)*64) := fun val =>
        let next := 2*prefixVal+val.toNat
        if h : next < 2^lim then
          let col : Fin (2^lim) := ⟨next,h⟩
          .branch (wire (slot (addr bs.size wi col 0)) 0) (found bs.size lim pos wi col)
            (walk bs.size lim (pos+1) (w+1) next left)
        else .reject
      change (if b then run (path true) _ else run (path false) _).map (output bs lim) = _
      rw [choose path]
      change (run (if valid : q < 2^lim then .branch (wire (slot (addr bs.size wi ⟨q,valid⟩ 0)) 0)
          (found bs.size lim pos wi ⟨q,valid⟩) (walk bs.size lim (pos+1) (w+1) q left) else .reject) _).map _ = _
      rw [dif_pos qbound,run]
      have look : input code lim bs ptr (wire (slot (addr bs.size wi pi 0)) 0) = (entry code w q).isSome := by
        change view (input code lim bs ptr) (slot (addr bs.size wi pi 0)) 0 = _
        rw [readEntry]; rfl
      rw [look]
      change _ = (if q < first code w + code[w]!.size then pure ((code[w]!)[q-first code w]!)
        else FourHWire.walkSymbol code (w+1) q (2*(first code w+code[w]!.size)) left) ⟨bs,pos+1⟩
      by_cases match_ : q < first code w + code[w]!.size
      · have idx : q-first code w < code[w]!.size := by omega
        have hit : entry code w q = some ((code[w]!)[q-first code w]) := by simp [entry,low,idx]
        simp only [hit,Option.isSome_some,↓reduceIte,match_]
        change _ = some ((code[w]!)[q-first code w]!, (⟨bs,pos+1⟩ : FourHWire.Cursor))
        rw [getElem!_pos (code[w]!) (q-first code w) idx]
        exact found_eq code bs ptr pos wi pi _ hit (bounded code smallCode _ _ _ row (Array.getElem?_eq_getElem idx)) (by omega)
      · have miss : entry code w q = none := by
          simp [entry, low, Array.getElem?_eq_none (show code[w]!.size ≤ q-first code w by omega)]
        simp only [miss, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, match_]
        have nextFirst : first code (w+1) = 2*(first code w+code[w]!.size) := by cases w <;> simp_all [first]
        rw [←nextFirst]
        apply ih _ _ _ (by omega) (by omega) (by omega) (by simpa using within)
        rw [nextFirst]; omega
    · simp [has,run]

def read (code : FourHWire.Code) (cur : FourHWire.Cursor) : Option (Nat × FourHWire.Cursor) :=
  let lim := code.size-1
  (run (body cur.bytes.size lim) (input code lim cur.bytes cur.bit)).map (output cur.bytes lim)

private theorem short (f : Store (capacity bytes lim)) (w p left : Nat) (no_ : ¬pos < 8*bytes) :
    run (walk bytes lim pos w p left) f = none := by
  cases left <;> simp [walk,no_,run]

theorem read_eq (code : FourHWire.Code) (cur : FourHWire.Cursor) (ready : small code)
    (rawSize : 8*cur.bytes.size < 2^64) (cursor : cur.bit < 2^64) :
    read code cur = FourHWire.symbol code cur := by
  let lim := code.size-1
  let f := input code lim cur.bytes cur.bit
  have pos : number (view f (inp _)) = cur.bit := by simp [f,input,view_pack,number_word _ cursor]
  change (run (body cur.bytes.size lim) f).map (output cur.bytes lim) = FourHWire.walkSymbol code 1 0 0 lim cur
  rw [body,selectRows_eq,address_eq,pos]
  by_cases empty : code.size = 0
  · have z : lim = 0 := by simp [lim,empty]
    by_cases enough : cur.bit < 8*cur.bytes.size+1 <;> simp [enough,z,walk,run,FourHWire.walkSymbol, failure] <;> rfl
  · have general := walk_eq code cur.bytes cur.bit lim lim 1 0 cur.bit ready rawSize (by omega)
      (by dsimp [lim]; omega) (by decide) (by decide) (by simp [first])
    change (run (walk cur.bytes.size lim cur.bit 1 0 lim) f).map (output cur.bytes lim) = FourHWire.walkSymbol code 1 0 0 lim cur at general
    by_cases inside : cur.bit < 8*cur.bytes.size+1
    · rw [if_pos inside]; exact general
    · rw [if_neg inside, ←general]
      rw [short f 1 0 lim (by omega)]

end RegScript.NanoBase.Auth.Symbol

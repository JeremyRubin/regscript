import RegScript.Nano.FourH.WordFrame
import RegScript.FourHNativeBits

namespace RegScript.NanoBase.Auth.Fields
open Compile BankProgram WordFrame

private def rawPin (c p : Nat) (backed : p < 8*c) : Fin (rows c) × Fin 64 :=
  (slot ⟨p/8,by omega⟩, ⟨p%8,by omega⟩)

private theorem rawNotOut (c p : Nat) (backed) : (rawPin c p backed).1 ≠ out c := by
  intro h; have := congrArg Fin.val h; simp [rawPin,slot,out] at this; omega

private def lanes (p w : Nat) (fits : p+w ≤ 8*c) (narrow : w ≤ 64) : List (Fin w) → Body (rows c * 64)
  | [] => .skip
  | i::is =>
    let src := rawPin c (p+i.val) (by have := i.isLt; omega)
    .seq (copyBit (wire (out c) ⟨i.val,Nat.lt_of_lt_of_le i.isLt narrow⟩) (wire src.1 src.2))
      (lanes p w fits narrow is)

private theorem lanes_eq (p w : Nat) (fits : p+w ≤ 8*c) (narrow : w ≤ 64) (is : List (Fin w)) (f : Store c) :
    ∃ g, run (lanes p w fits narrow is) f = some g ∧ ∀ row bit,
      view g row bit = if h : row = out c ∧ ∃ i ∈ is, i.val = bit.val then
        let src := rawPin c (p+bit.val) (by obtain ⟨i,_,h⟩ := h.2; have := i.isLt; omega)
        view f src.1 src.2 else view f row bit := by
  induction is generalizing f with
  | nil => exact ⟨f,rfl,by simp⟩
  | cons i is ih =>
    let src := rawPin c (p+i.val) (by have := i.isLt; omega)
    let dst : Fin 64 := ⟨i.val,Nat.lt_of_lt_of_le i.isLt narrow⟩
    let mid : Store c := fun j => if j = wire (out c) dst then view f src.1 src.2 else f j
    obtain ⟨g,ok,acts⟩ := ih mid
    refine ⟨g, ?_, ?_⟩
    · rw [lanes, run, copyBit_eq]; exact ok
    · intro row bit
      rw [acts]
      have midSource (q : Nat) (hq : q < 8*c) : let at_ := rawPin c q hq
          view mid at_.1 at_.2 = view f at_.1 at_.2 := by
        simp [view, mid, wire_inj, rawNotOut]
      have midResult : view mid row bit = if row = out c ∧ bit = dst then view f src.1 src.2 else view f row bit := by
        simp only [view,mid,wire_inj]
      by_cases a : row = out c
      · subst row
        by_cases t : ∃ k ∈ is, k.val = bit.val
        · have all_ : ∃ k ∈ i::is, k.val = bit.val := by obtain ⟨k,m,e⟩ := t; exact ⟨k,.tail _ m,e⟩
          rw [dif_pos ⟨rfl,t⟩, dif_pos ⟨rfl,all_⟩]; apply midSource
        · by_cases eq : i.val = bit.val
          · have all_ : ∃ k ∈ i::is, k.val = bit.val := ⟨i,.head _,eq⟩
            have same : bit = dst := Fin.ext eq.symm
            rw [dif_neg (fun h => t h.2), dif_pos ⟨rfl,all_⟩, midResult, if_pos ⟨rfl,same⟩]
            simp [src, eq]
          · have none : ¬∃ k ∈ i::is, k.val = bit.val := by
              rintro ⟨k,mem,e⟩; rcases List.mem_cons.mp mem with rfl | tail
              · exact eq e
              · exact t ⟨_,tail,e⟩
            have no : bit ≠ dst := fun e => eq (congrArg Fin.val e).symm
            rw [dif_neg (fun h => t h.2), dif_neg (fun h => none h.2), midResult, if_neg (fun h => no h.2)]
      · simp [a,midResult]

def fixed (p w : Nat) (fits : p+w ≤ 8*c) (narrow : w ≤ 64) : Body (rows c * 64) :=
  .seq (lower (.set (out c) (.literal 0))) (.seq (lanes p w fits narrow (List.finRange w))
    (lower (.set (inp c) (.literal (BitVec.ofNat _ (p+w))))))

def body (bytes w : Nat) : Body (rows bytes * 64) :=
  selectRows (8*bytes+1) (fun p => if h : p+w ≤ 8*bytes ∧ w ≤ 64 then fixed p w h.1 h.2 else .reject)
    (pins (inp bytes)) 0

private def input (cur : FourHWire.Cursor) : Store cur.bytes.size := pack fun row =>
  if row = inp cur.bytes.size then word cur.bit else word ((cur.bytes[row.val-3]?).getD 0).toNat

private theorem raw_eq (cur : FourHWire.Cursor) (p : Nat) (fits : p < 8*cur.bytes.size) :
    let src := rawPin cur.bytes.size p fits
    view (input cur) src.1 src.2 = ((cur.bytes[p/8]?.getD 0).toNat.testBit (p%8)) := by
  have ne : (rawPin cur.bytes.size p fits).1 ≠ inp cur.bytes.size := by
    intro h; have := congrArg Fin.val h; simp [rawPin,slot,inp] at this
  simp only [input, view_pack, if_neg ne]; simp [word,rawPin,slot]

private theorem fixed_eq (cur : FourHWire.Cursor) (w : Nat) (narrow : w ≤ 25)
    (fits : cur.bit+w ≤ 8*cur.bytes.size) (bound : cur.bit+w < 2^64) :
    (run (fixed cur.bit w fits (by omega)) (input cur)).map (fun f =>
      (number (view f (out cur.bytes.size)), number (view f (inp cur.bytes.size)))) =
      some (FourHNative.peek cur w, cur.bit+w) := by
  let c := cur.bytes.size
  let f := input cur
  let cleared := writeRow f (out c) (fun _ => false)
  obtain ⟨g,ok,lane⟩ := lanes_eq cur.bit w fits (by omega) (List.finRange w) cleared
  have execute : run (fixed cur.bit w fits (by omega)) f = some (writeRow g (inp c) (word (cur.bit+w))) := by
    simp only [fixed,run,lower_correct,clear_eq,Option.bind_some]
    change (run (lanes cur.bit w fits _ (List.finRange w)) cleared).bind _ = _
    rw [ok]; exact putNat g (inp c) _
  rw [execute, Option.map_some]
  have diff : out c ≠ inp c := by intro h; have := congrArg Fin.val h; simp [inp,out] at this
  have result : view g (out c) = word (FourHNative.peek cur w) := by
    funext j
    rw [lane]
    by_cases inside : j.val < w
    · have used : out c = out c ∧ ∃ i ∈ List.finRange w, i.val = j.val := ⟨rfl,⟨⟨j.val,inside⟩,by simp,rfl⟩⟩
      rw [dif_pos used]
      let raw := rawPin c (cur.bit+j.val) (by omega)
      have unchanged : view cleared raw.1 = view f raw.1 :=
        (read_write f (out c) raw.1 _).trans (if_neg (rawNotOut c _ _))
      change view cleared raw.1 raw.2 = _
      rw [unchanged]
      exact (raw_eq cur _ _).trans (FourHNative.peek_bit cur narrow inside).symm
    · have missing : ¬(out c = out c ∧ ∃ i ∈ List.finRange w, i.val = j.val) := by
        rintro ⟨_,i,_,eq⟩; have := i.isLt; omega
      rw [dif_neg missing]
      have cap : FourHNative.peek cur w < 2^w := Nat.mod_lt _ (Nat.two_pow_pos _)
      have low : FourHNative.peek cur w < 2^j.val := Nat.lt_of_lt_of_le cap (Nat.pow_le_pow_right (by decide) (by omega))
      simp [cleared, read_write, word, Nat.testBit_lt_two_pow low]
  have tiny : FourHNative.peek cur w < 2^64 := Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _))
    (Nat.pow_le_pow_right (by decide) (show w ≤ 64 by omega))
  change some (number (view (writeRow g (inp c) (word (cur.bit+w))) (out c)),
    number (view (writeRow g (inp c) (word (cur.bit+w))) (inp c))) = _
  simp [read_write,diff,result,number_word _ tiny,number_word _ bound]

def read (w : Nat) (cur : FourHWire.Cursor) : Option (Nat × FourHWire.Cursor) :=
  (run (body cur.bytes.size w) (input cur)).map fun f =>
    (number (view f (out cur.bytes.size)), {cur with bit := number (view f (inp cur.bytes.size))})

theorem read_eq (w : Nat) (cur : FourHWire.Cursor) (width : w ≤ 25) (bound : 8*cur.bytes.size < 2^64)
    (cursor : cur.bit < 2^64) : read w cur = FourHWire.bits w cur := by
  have pos : number (view (input cur) (inp cur.bytes.size)) = cur.bit := by
    simp [input, view_pack, number_word _ cursor]
  rw [read,body, selectRows_eq, address_eq, pos, FourHNative.bits_eq_peek cur width]
  by_cases backed : cur.bit+w ≤ 8*cur.bytes.size
  · have valid : cur.bit+w ≤ 8*cur.bytes.size ∧ w ≤ 64 := ⟨backed,by omega⟩
    rw [if_pos (by omega), dif_pos valid, if_pos (by omega)]
    have done_ := fixed_eq cur w width backed (by omega)
    cases h : run (fixed cur.bit w backed (by omega)) (input cur) with
    | none => simp [h] at done_
    | some f =>
      simp only [h, Option.map_some, Option.some.injEq, Prod.mk.injEq] at done_
      simp [done_.1,done_.2]
  · have fail : ¬cur.bit+w ≤ cur.bytes.size*8 := by omega
    by_cases posOk : cur.bit < 8*cur.bytes.size+1 <;> simp [posOk,backed,fail,run]

end RegScript.NanoBase.Auth.Fields

import RegScript.Nano.FourH.WordFrame
import RegScript.FourHCanonical

namespace RegScript.NanoBase.Auth.Kraft
open Compile BankProgram WordFrame

/-- Consume a row count at each depth, rejecting oversubscription before
advancing and requiring an exactly full prefix tree at the last depth. -/
def levels (scratch : Fin (rows c)) : List (Fin (rows c)) → Nat → Body (rows c * 64)
  | [], room => selectRows (room+1) (fun p =>
      if p = room then lower (.set scratch (.literal (BitVec.ofNat _ room))) else .reject) (pins scratch) 0
  | r :: rs, room =>
    let advance := selectRows (room+1) (fun p =>
      selectRows (room+1) (fun n => if p+n ≤ room then
        lower (.set scratch (.literal (BitVec.ofNat _ (2*(p+n))))) else .reject) (pins r) 0)
        (pins scratch) 0
    .seq advance (levels scratch rs (2*room))

private theorem write_twice (f : Store c) (r : Fin (rows c)) (a b : Fin 64 → Bool) :
    writeRow (writeRow f r a) r b = writeRow f r b := by
  unfold writeRow; rw [view_pack]
  congr 1; funext q; by_cases h : q = r <;> simp [h]

open Classical in
theorem levels_eq (scratch : Fin (rows c)) (rs : List (Fin (rows c))) (room : Nat) (f : Store c)
    (distinct : scratch ∉ rs) (bound : room * 2^rs.length < 2^64) :
    run (levels scratch rs room) f =
      if FourHCanonical.fits (number (view f scratch)) room (rs.map (fun r => number (view f r)))
      then some (writeRow f scratch (word (room*2^rs.length))) else none := by
  induction rs generalizing room f with
  | nil =>
    simp only [levels,selectRows_eq,address_eq,List.map_nil,FourHCanonical.fits,
      List.length_nil,Nat.pow_zero,Nat.mul_one]
    by_cases same : number (view f scratch) = room
    · simp [same,lower_correct,putNat]
    · by_cases h : number (view f scratch) < room+1 <;> simp [same,h,run]
  | cons r rs ih =>
    let p := number (view f scratch)
    let n := number (view f r)
    have newBound : 2*room * 2^rs.length = room * 2^(r::rs).length := by
      simp only [List.length_cons,Nat.pow_succ]; ac_rfl
    simp only [levels, run, selectRows_eq, address_eq, List.map_cons, FourHCanonical.fits]
    by_cases valid : p+n ≤ room
    · have pBound : p < room+1 := by omega
      have nBound : n < room+1 := by omega
      change ((if p < room+1 then (if n < room+1 then run (if p+n ≤ room then _ else _) f else _) else _).bind _) = _
      rw [if_pos pBound, if_pos nBound, if_pos valid, lower_correct, putNat]
      let mid := writeRow f scratch (word (2*(p+n)))
      have tailNot : scratch ∉ rs := fun h => distinct (.tail _ h)
      change run (levels scratch rs (2*room)) mid = _
      rw [ih _ mid tailNot (newBound ▸ bound)]
      have vBound : 2*(p+n) < 2^64 := Nat.lt_of_le_of_lt
        (Nat.le_trans (by omega : 2*(p+n) ≤ 2*room) (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos rs.length)))
        (newBound ▸ bound)
      have readP : number (view mid scratch) = 2*(p+n) := by simp [mid, read_write, number_word _ vBound]
      have kept : rs.map (fun r => number (view mid r)) = rs.map (fun r => number (view f r)) := by
        apply List.map_congr_left; intro q h
        have ne : q ≠ scratch := fun eq => tailNot (eq ▸ h)
        simp [mid,read_write,ne]
      rw [readP,kept,newBound]
      change (if FourHCanonical.fits (2*(p+n)) (2*room) _ then _ else _) =
        (if p+n ≤ room ∧ FourHCanonical.fits (2*(p+n)) (2*room) _ then _ else _)
      simp [valid, mid, write_twice]
    · have invalid : ¬number (view f scratch)+number (view f r) ≤ room := valid
      by_cases lowP : number (view f scratch) < room+1 <;> by_cases lowN : number (view f r) < room+1 <;>
        simp [lowP,lowN,invalid,run]

private def source (limit : Nat) (i : Fin limit) := slot i
private def table (code : FourHWire.Code) (limit : Nat) : Store limit := pack fun r =>
  if r.val < 3 then word 0 else word code[r.val-3+1]!.size

theorem complete_eq (code : FourHWire.Code) (limit : Nat) (room : 2*2^limit < 2^64)
    (countsFit : ∀ i : Fin limit, code[i.val+1]!.size < 2^64) :
    (run (levels (inp limit) ((List.finRange limit).map (source limit)) 2) (table code limit)).isSome =
      decide (FourHWire.kraftSlots code limit = 2^limit) := by
  classical
  let rs := (List.finRange limit).map (source limit)
  let f := table code limit
  have nd : inp limit ∉ rs := (List.nodup_cons.mp (inputDistinct limit)).1
  have len : rs.length = limit := by simp [rs]
  have zero : number (view f (inp limit)) = 0 := by simp [f,table,view_pack,inp,number_word]
  have counts : rs.map (fun r => number (view f r)) = FourHCanonical.counts code 1 limit := by
    apply List.ext_getElem
    · simp [len, FourHCanonical.counts]
    · intro i h _
      have inside : i < limit := by simpa [len] using h
      simp [rs,f,table,source,slot,view_pack,FourHCanonical.counts, show ¬3+i < 3 by omega, Nat.add_comm 1 i]
      exact number_word _ (countsFit ⟨i,inside⟩)
  change (run (levels (inp limit) rs 2) f).isSome = _
  rw [levels_eq _ _ _ _ nd (by simpa [len] using room), zero, counts, FourHCanonical.native_complete_iff]
  split <;> simp_all

def check (code : FourHWire.Code) (limit : Nat) :=
  (run (levels (inp limit) ((List.finRange limit).map (source limit)) 2) (table code limit)).isSome

end RegScript.NanoBase.Auth.Kraft

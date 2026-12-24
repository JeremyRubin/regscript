import RegScript.Nano.Directory.Compare
import RegScript.ReleaseDirectory

namespace RegScript.NanoBase.DirectoryBindings
open ReleaseDirectory

abbrev Word (m : Nat) := Fin 32 → Fin m

theorem word_address (pins : Word m) (f : Frame m) :
    address ((List.finRange 32).reverse.map pins) 0 f = (PinnedWord.value pins f).toNat := by
  let v := PinnedWord.value pins f
  have lane (i : Fin 32) : f (pins i) = v.toNat.testBit i.val :=
    (CandidateProbe.bits_at (fun k => f (pins k)) i).symm
  have indices : (List.finRange 32).reverse.map Fin.val = (List.range 32).reverse := by decide +kernel
  have fold := BankProgram.readRange v.toNat 32 0
  rw [←indices,List.foldl_map] at fold
  simpa only [address,List.foldl_map,lane,Nat.zero_mul,Nat.zero_add,Nat.mod_eq_of_lt v.isLt] using fold

/-- A state is the cursor index still to skip. Each bank contributes one
interval. Share continuations so the generated tree does not expand every
partition of the index across earlier banks. -/
private def stages (count : Word m) (counts : Fin 64 → Word m)
    (found : Nat → Body m) (absent : Body m) (limit : Nat) :
    Nat → Nat → Array (Body m)
  | _,0 => Array.ofFn fun _ : Fin (limit+1) => absent
  | i,n+1 =>
    let rest := stages count counts found absent limit (i+1) n
    Array.ofFn fun j : Fin (limit+1) => if hi : i<64 then
      let idx := j.val
      let pins := counts ⟨i,hi⟩
      let advance := Compile.selectRows (idx+1) (fun step => rest[idx-step]?.getD .reject)
        ((List.finRange 32).reverse.map pins) 0
      DirectoryCode.greater count i (DirectoryCode.greater pins idx (found i) advance 32 (Nat.le_refl _))
        absent 32 (Nat.le_refl _)
    else absent

private def bindings (bs : List Bank) (first : Nat) :=
  (bs.zipIdx first).flatMap fun (b,id) => List.replicate b.cursorCount id.toUInt8

private theorem stages_eq (count : Word m) (counts : Fin 64 → Word m)
    (found : Nat → Body m) (absent : Body m) (limit : Nat) (f : Frame m)
    (small : limit<2^32) (i n idx : Nat) (bs : List Bank) (bounded : idx≤limit)
    (room : i+n≤64) (fit : bs.length≤n)
    (live : (PinnedWord.value count f).toNat=i+bs.length)
    (declared : ∀ j : Fin 64, i≤j.val → ∀ b, bs[j.val-i]?=some b →
      (PinnedWord.value (counts j) f).toNat=b.cursorCount) :
    run ((stages count counts found absent limit i n)[idx]?.getD .reject) f =
      run (((bindings bs i)[idx]?).elim absent fun id => found id.toNat) f := by
  induction n generalizing i idx bs with
  | zero =>
    have empty : bs=[] := List.eq_nil_of_length_eq_zero (by omega)
    subst bs
    simp only [stages,Array.getElem?_ofFn,dif_pos (show idx<limit+1 by omega),Option.getD_some]
    rfl
  | succ n ih =>
    have hi : i<64 := by omega
    rw [stages]; simp only [Array.getElem?_ofFn,dif_pos (show idx<limit+1 by omega),Option.getD_some,dif_pos hi]; rw [DirectoryCode.greater_word _ _ (by omega),live]
    cases bs with
    | nil => simp [bindings]
    | cons b bs =>
      have current := declared ⟨i,hi⟩ (Nat.le_refl _) b (by simp)
      have block : bindings (b::bs) i =
          List.replicate b.cursorCount i.toUInt8 ++ bindings bs (i+1) := by
        simp [bindings,List.zipIdx_cons]
      rw [if_pos (by simp),DirectoryCode.greater_word _ _ (by omega),current,block]
      by_cases yes : idx < b.cursorCount
      · rw [if_pos yes,List.getElem?_append_left (by simpa using yes)]
        simp [yes,Nat.mod_eq_of_lt (by omega : i<256)]
      rw [if_neg yes,List.getElem?_append_right (by simpa using Nat.le_of_not_gt yes),
        List.length_replicate,Compile.selectRows_eq,word_address,current,if_pos (by omega)]
      apply ih (i+1) (idx-b.cursorCount) bs (by omega) (by omega)
        (by simp at fit;omega) (by simp at live;omega)
      intro j hj row ok
      apply declared j (by omega)
      rw [show j.val-i=j.val-(i+1)+1 by omega,List.getElem?_cons_succ]
      exact ok

def select (count : Word m) (counts : Fin 64 → Word m) (selector : Nat) (k : Nat → Body m) : Body m :=
  let idx := (selector-1)/2
  if idx < 255 then (stages count counts k .reject idx 0 64)[idx]?.getD .reject else .reject

theorem select_eq (count : Word m) (counts : Fin 64 → Word m) (selector : Nat) (k : Nat → Body m)
    (f : Frame m) (d : Directory) (len : d.banks.length ≤ 64)
    (live : (PinnedWord.value count f).toNat = d.banks.length)
    (declared : ∀ i : Fin 64, ∀ b, d.banks[i.val]?=some b → (PinnedWord.value (counts i) f).toNat = b.cursorCount)
    (bound : d.cursorBanks.length≤255) :
    run (select count counts selector k) f =
      d.cursorBanks[(selector-1)/2]?.bind (fun id => run (k id.toNat) f) := by
  let idx := (selector-1)/2
  by_cases within : idx<255
  · have eq := stages_eq count counts k .reject idx f (by omega) 0 64 idx d.banks
      (Nat.le_refl _) (by decide) len (by simpa using live) (fun i _ => declared i)
    change run ((stages count counts k .reject idx 0 64)[idx]?.getD .reject) f =
      run (d.cursorBanks[idx]?.elim .reject fun id => k id.toNat) f at eq
    unfold select
    rw [if_pos within,eq]
    cases d.cursorBanks[idx]? <;> rfl
  · unfold select
    rw [if_neg within,List.getElem?_eq_none (by change d.cursorBanks.length≤idx;omega)]
    rfl

/-- Reject a directory if the first unavailable cursor ID has a binding. -/
def check (count : Word m) (counts : Fin 64 → Word m) : Body m :=
  (stages count counts (fun _ => .reject) .skip 255 0 64)[255]?.getD .reject

theorem check_eq (count : Word m) (counts : Fin 64 → Word m) (f : Frame m) (bs : List Bank)
    (len : bs.length ≤ 64) (live : (PinnedWord.value count f).toNat = bs.length)
    (declared : ∀ i : Fin 64, ∀ b, bs[i.val]?=some b → (PinnedWord.value (counts i) f).toNat = b.cursorCount) :
    run (check count counts) f = if (bs.map Bank.cursorCount).sum ≤ 255 then some f else none := by
  have eq := stages_eq count counts (fun _ => .reject) .skip 255 f (by decide) 0 64 255 bs
    (Nat.le_refl _) (by decide) len (by simpa using live) (fun i _ => declared i)
  have length (xs : List Bank) (i : Nat) : (bindings xs i).length = (xs.map Bank.cursorCount).sum := by
    induction xs generalizing i with
    | nil => rfl
    | cons b xs ih =>
      change (List.replicate b.cursorCount i.toUInt8 ++ bindings xs (i+1)).length = _
      simp [ih]
  rw [check,eq,←length bs 0]
  split
  · rename_i h; rw [List.getElem?_eq_none h]; rfl
  · rename_i h; rw [List.getElem?_eq_getElem (Nat.lt_of_not_ge h)]; rfl

end RegScript.NanoBase.DirectoryBindings

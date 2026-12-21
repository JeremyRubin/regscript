import RegScript.Nano.Encoding.UlebSelect
import RegScript.Nano.Circuit.Compile
import RegScript.Nano.Circuit.Product

namespace RegScript.NanoBase.BatchFrame
open ReleaseBatch Compile

/-! The enclosing byte count fixes all pins. The two canonical uint32s
select the arity, bank-id and payload spans inside one physical frame. -/

structure Fields where
  size : Nat
  sizeWidth : Nat
  count : Nat
  countWidth : Nat
deriving DecidableEq, Repr

def plan (routines : Nat) (bs : Bytes) : Option Fields := do
  guard (0<bs.length)
  let (size,w) ← UlebSelect.bounded (bs.drop 1) bs.length
  guard (0<size)
  guard (1+w+routines ≤ bs.length)
  let (c,k) ← UlebSelect.bounded (bs.drop (1+w+routines)) (min bs.length 255)
  guard (1+w+routines+k+c+size ≤ bs.length)
  return ⟨size,w,c,k⟩

def unpack (routines : Nat) (bs : Bytes) (v : Fields) : Raw × Bytes :=
  let tail := bs.drop (1+v.sizeWidth)
  let rest := (tail.drop routines).drop v.countWidth
  let payload := rest.drop v.count
  (⟨(bs.headD 0).toNat+1,tail.take routines,rest.take v.count,payload.take v.size⟩,payload.drop v.size)

private theorem drop_suffix {a b : Bytes} (h : a <:+ b) : b.drop (b.length-a.length) = a := by
  obtain ⟨p,rfl⟩ := h
  simp

private def span (n : Nat) (bs : Bytes) :=
  if n≤bs.length then some (bs.take n,bs.drop n) else none

private def sourceRaw (routines : Nat) (last : UInt8) (bs : Bytes) : Option (Raw × Bytes) := do
  let (v,bs) ← u32 bs
  guard (0<v)
  let (arities,bs) ← span routines bs
  let (c,bs) ← u32 bs
  guard (c≤255)
  let (ids,bs) ← span c bs
  let (payload,bs) ← span v bs
  return (⟨last.toNat+1,arities,ids,payload⟩,bs)

theorem source (routines : Nat) (bs : Bytes) :
    (plan routines bs).map (unpack routines bs) = readRaw routines bs := by
  cases bs with
  | nil => rfl
  | cons last bs =>
    change _ = sourceRaw routines last bs
    simp only [plan,sourceRaw,List.length_cons,Nat.zero_lt_succ,guard,if_true,pure,bind,
      Option.bind_some,List.drop_succ_cons,List.drop_zero,UlebSelect.bounded]
    cases sz : u32 bs with
    | none => rfl
    | some p =>
      obtain ⟨v,t⟩ := p
      have len := (u32_suffix sz).length_le
      have tail := drop_suffix (u32_suffix sz)
      by_cases positive : 0<v
      · by_cases arities : routines≤t.length
        · have enough : 1+(bs.length-t.length)+routines ≤ bs.length+1 := by omega
          have off : (last::bs).drop (1+(bs.length-t.length)+routines) = t.drop routines := by
            rw [← List.drop_drop, Nat.add_comm 1, List.drop_succ_cons,tail]
          cases cs : u32 (t.drop routines) with
          | none =>
            by_cases sizeFits : v ≤ bs.length+1 <;>
              simp [sizeFits,positive,arities,enough,off,cs,span,failure]
          | some pair =>
            obtain ⟨c,ids⟩ := pair
            have lc := (u32_suffix cs).length_le
            have rc := drop_suffix (u32_suffix cs)
            simp only [List.length_drop] at lc rc
            have used : bs.length+1-(1+(bs.length-t.length)+routines) = t.length-routines := by omega
            have room : 1+(bs.length-t.length)+routines+(t.length-routines-ids.length)+c+v ≤ bs.length+1 ↔
                c≤ids.length ∧ v≤ids.length-c := by omega
            have off' : (last::bs).drop (1+(bs.length-t.length)) = t := by
              rw [Nat.add_comm 1,List.drop_succ_cons,tail]
            by_cases canonical : c≤255 <;> by_cases sizeFits : v ≤ bs.length+1 <;>
              by_cases countFits : c≤bs.length+1 <;> by_cases idsFit : c≤ids.length <;>
              by_cases payloadFits : v≤ids.length-c
            all_goals first | (exfalso; omega) | skip
            all_goals simp [positive,arities,enough,off,cs,span,failure,Nat.le_min,
              sizeFits,countFits,canonical,used,room,idsFit,payloadFits,unpack,off',rc,-List.drop_drop]
        · have enough : ¬1+(bs.length-t.length)+routines ≤ bs.length+1 := by omega
          by_cases sizeFits : v ≤ bs.length+1 <;>
            simp [sizeFits,positive,arities,enough,span,failure]
      · by_cases sizeFits : v ≤ bs.length+1 <;> simp [sizeFits,positive,failure]

private abbrev ins (n : Nat) := (n+1)*8 + (n+1)
private abbrev outs (n : Nat) := 4*(n+1)
private abbrev width (n : Nat) := ins n + outs n
private def physical (n j : Nat) (i : Fin 8) : Fin (width n) :=
  (Product.left _ (outs n)).pin ((Product.left _ (n+1)).pin (wire ⟨min j n,by omega⟩ i))
private def countPin (n : Nat) (j : Fin (n+1)) : Fin (width n) :=
  (Product.left _ (outs n)).pin ((Product.right ((n+1)*8) _).pin j)

def inputFrame (routines : Nat) (bs : Bytes) : Frame (width bs.length) :=
  Product.pack (Product.pack (pack fun r i => (bs[r.val]?.getD 0).toBitVec.getLsbD i.val)
    (fun r => decide (r.val=routines))) (fun _ => false)

private theorem enc (routines : Nat) (bs : Bytes) (atByte : Nat) :
    UlebSelect.Encoded (fun j => physical bs.length (atByte+j)) (inputFrame routines bs) (bs.drop atByte) := by
  intro j hj i
  have hlt : atByte+j<bs.length := by simp at hj; omega
  simp only [physical,inputFrame,ins,Product.pack_left]
  change view (pack _) _ _ = _
  rw [view_pack,List.getElem_drop]
  simp [Nat.min_eq_left (Nat.le_of_lt hlt),List.getElem?_eq_getElem hlt]

private def counter (n : Nat) (f : Nat → Body (width n)) : List (Fin (n+1)) → Body (width n)
  | [] => .reject
  | i::is => .branch (countPin n i) (f i.val) (counter n f is)

private theorem counter_part (routines : Nat) (bs : Bytes) (f : Nat → Body (width bs.length))
    (xs : List (Fin (bs.length+1))) :
    run (counter bs.length f xs) (inputFrame routines bs) =
      if routines ∈ xs.map Fin.val then run (f routines) (inputFrame routines bs) else none := by
  induction xs with
  | nil => simp [counter,run]
  | cons x xs ih =>
    have pin : inputFrame routines bs (countPin bs.length x) = decide (x.val=routines) := by
      simp [inputFrame,countPin,ins]
    by_cases eqn : x.val=routines
    · simp [counter,pin,run,eqn]
    · simp [counter,run,pin,eqn,Ne.symm eqn,ih]

private theorem counter_eq (routines : Nat) (bs : Bytes) (f : Nat → Body (width bs.length)) :
    run (counter bs.length f (List.finRange (bs.length+1))) (inputFrame routines bs) =
      if routines≤bs.length then run (f routines) (inputFrame routines bs) else none := by
  rw [counter_part]
  have h : routines ∈ (List.finRange (bs.length+1)).map Fin.val ↔ routines≤bs.length := by
    simp [List.mem_map,Fin.exists_iff]; omega
  simp only [h]

/-- Family-count selection and raw byte lanes can belong to any caller.
The continuation receives the selected routine count as well as both
canonical values and cursor widths. -/
def parseAt (n : Nat) (pins : UlebSelect.BytePins m)
    (selectRoutines : (Nat → Body m) → Body m) (next : Nat → Fields → Body m) : Body m :=
  if n=0 then .reject else
  UlebSelect.compile (fun j => pins (1+j)) (n-1) (min n (2^32-1)) true (fun size w =>
    if size=0 then .reject else
    selectRoutines (fun routines =>
      let atByte := 1+w+routines
      if atByte>n then .reject else
      UlebSelect.compile (fun j => pins (atByte+j)) (n-atByte) (min (min n 255) (2^32-1)) true
        (fun c k => if atByte+k+c+size ≤ n then next routines ⟨size,w,c,k⟩ else .reject) 5)) 5

theorem parseAt_eq (routines : Nat) (bs : Bytes) (pins : UlebSelect.BytePins m)
    (selectRoutines : (Nat → Body m) → Body m) (f : Frame m)
    (encoding : ∀ off, UlebSelect.Encoded (fun j => pins (off+j)) f (bs.drop off))
    (selection : ∀ g, run (selectRoutines g) f = if routines≤bs.length then run (g routines) f else none)
    (next : Nat → Fields → Body m) :
    run (parseAt bs.length pins selectRoutines next) f =
      (plan routines bs).bind (fun v => run (next routines v) f) := by
  unfold parseAt plan
  by_cases empty : bs.length=0
  · simp [empty,run,guard,failure]
  have pos : 0<bs.length := by omega
  simp only [empty,if_false,pos,guard,if_true,pure,bind,Option.bind_some]
  rw [← List.length_drop, UlebSelect.bounded_eq _ _ _ _ _ (encoding 1)]
  cases sz : UlebSelect.bounded (bs.drop 1) bs.length with
  | none => rfl
  | some p =>
    obtain ⟨v,w⟩ := p
    by_cases nonzero : v=0
    · simp [nonzero,run,failure]
    have positive : 0<v := by omega
    simp only [nonzero,if_false,positive,if_true,Option.bind_some,selection]
    by_cases enough : 1+w+routines ≤ bs.length
    · simp only [Nat.le_of_lt (show routines<bs.length by omega),if_true,
        show ¬1+w+routines>bs.length by omega,if_false,enough]
      rw [← List.length_drop, UlebSelect.bounded_eq _ _ _ _ _ (encoding (1+w+routines))]
      cases hcursor : UlebSelect.bounded (bs.drop (1+w+routines)) (min bs.length 255) with
      | none => rfl
      | some p =>
        obtain ⟨c,k⟩ := p
        by_cases ok : 1+w+routines+k+c+v ≤ bs.length <;> simp [ok,run,failure]
    · by_cases count : routines≤bs.length <;> simp [count,enough,show 1+w+routines>bs.length by omega,run,failure]

private def parse (n : Nat) (next : Fields → Body (width n)) : Body (width n) :=
  parseAt n (physical n) (fun g => counter n g (List.finRange (n+1))) (fun _ => next)

private theorem parse_eq (routines : Nat) (bs : Bytes) (next : Fields → Body (width bs.length)) :
    run (parse bs.length next) (inputFrame routines bs) =
      (plan routines bs).bind (fun v => run (next v) (inputFrame routines bs)) :=
  parseAt_eq routines bs _ _ _ (enc routines bs) (counter_eq routines bs) (fun _ => next)

private def Fields.field (v : Fields) : Fin 4 → Nat 
  | 0 => v.size
  | 1 => v.sizeWidth
  | 2 => v.count
  | _ => v.countWidth
private def encode (n : Nat) (v : Fields) : Frame (outs n) :=
  pack fun k i => decide (v.field k = i.val)

private def emit (n : Nat) (v : Fields) : Body (width n) :=
  (Product.right (ins n) (outs n)).link (Product.constant (encode n v))

private def decode (n : Nat) (f : Frame (width n)) : Fields :=
  let read (k : Fin 4) := (((List.finRange (n+1)).find? (view ((Product.right (ins n) (outs n)).get f) k)).map Fin.val).getD 0
  ⟨read 0,read 1,read 2,read 3⟩

private theorem findVal (n v : Nat) (h : v≤n) :
    (((List.finRange (n+1)).find? (fun i => decide (v = i.val))).map Fin.val).getD 0 = v := by
  cases q : (List.finRange (n+1)).find? (fun i => decide (v=i.val)) with
  | none => exact False.elim ((List.find?_eq_none.mp q ⟨v,by omega⟩ (List.mem_finRange _)) (by simp))
  | some x =>
    have eqn := List.find?_some q
    simpa [eq_comm] using eqn

private theorem emit_eq (routines : Nat) (bs : Bytes) (v : Fields)
    (bounds : v.size≤bs.length ∧ v.sizeWidth≤bs.length ∧ v.count≤bs.length ∧ v.countWidth≤bs.length) :
    (run (emit bs.length v) (inputFrame routines bs)).map (decode bs.length) = some v := by
  simp only [emit,inputFrame,Product.run_right,Product.constant_eq,Option.map_some,
    decode,Product.right_get,encode,view_pack]
  obtain ⟨x,y,z,t⟩ := bounds
  rw [findVal _ (v.field 0) x,findVal _ (v.field 1) y,findVal _ (v.field 2) z,findVal _ (v.field 3) t]
  rfl

theorem fits (routines : Nat) (bs : Bytes) (v : Fields) (h : plan routines bs = some v) :
    v.size≤bs.length ∧ v.sizeWidth≤bs.length ∧ v.count≤bs.length ∧ v.countWidth≤bs.length := by
  simp only [plan,bind,guard,Option.bind_eq_some_iff,Prod.exists] at h
  obtain ⟨_,_,s,w,_,_,_,_,_,c,k,_,_,ok,e⟩ := h
  have bound : 1+w+routines+k+c+s≤bs.length := by
    split at ok <;> simp_all
  cases e
  dsimp only
  exact ⟨by omega,by omega,by omega,by omega⟩

def body (n : Nat) := parse n (emit n)

def read (routines : Nat) (bs : Bytes) : Option (Raw × Bytes) :=
  (run (body bs.length) (inputFrame routines bs)).map (unpack routines bs ∘ decode bs.length)

private theorem packet_eq (routines : Nat) (bs : Bytes) :
    (run (body bs.length) (inputFrame routines bs)).map (decode bs.length) = plan routines bs := by
  unfold body
  rw [parse_eq]
  cases h : plan routines bs with
  | none => rfl
  | some v => exact emit_eq routines bs v (fits _ _ _ h)

private def packed (routines : Nat) (bs : Bytes) :=
  (plan routines bs).map (unpack routines bs)

@[csimp] private theorem packed_eq : read = packed := by
  funext routines bs
  unfold read packed
  rw [← Option.map_map,packet_eq]

theorem read_eq (routines : Nat) (bs : Bytes) : read routines bs = readRaw routines bs := by
  rw [packed_eq,packed,source]

#guard ((run (body 6) (inputFrame 1 [0,1,2,0,42,99])).map (decode 6)) == some ⟨1,1,0,1⟩
#guard ((run (body 4) (inputFrame 0 [0,1,0,99])).map (decode 4)) == some ⟨1,1,0,1⟩
#guard (run (body 4) (inputFrame 1 [0,1,0,99])).isNone
#guard (run (body 4) (inputFrame 0 [0,129,0,42])).isNone

end RegScript.NanoBase.BatchFrame

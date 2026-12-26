import RegScript.Zstd.Build.Layout

namespace RegScript.Zstd.BuildFse

def store (writes : List (Nat × Nat)) (a : Array Nat) :=
  writes.foldl (fun buf p => buf.setIfInBounds p.1 p.2) a

def symbol (p : Nat × Nat) (a : Array Nat) : Option (ForInStep (Array Nat)) :=
  some (.yield (a.setIfInBounds p.1 p.2))

theorem store_eq (writes : List (Nat × Nat)) (a : Array Nat) :
    forIn writes a symbol = some (store writes a) := by
  induction writes generalizing a with
  | nil => rfl
  | cons p rest ih =>
    rw [List.forIn_cons]
    exact ih _

theorem store_size (writes : List (Nat × Nat)) (a : Array Nat) :
    (store writes a).size = a.size := by
  induction writes generalizing a with
  | nil => rfl
  | cons p rest ih =>
    change (store rest (a.setIfInBounds p.1 p.2)).size = _
    simp [ih]

private theorem untouched {i : Nat} {writes : List (Nat × Nat)}
    (miss : i ∉ writes.map Prod.fst) (a : Array Nat) :
    (store writes a)[i]? = a[i]? := by
  induction writes generalizing a with
  | nil => rfl
  | cons p rest ih =>
    simp only [List.map_cons,List.mem_cons,not_or] at miss
    change (store rest (a.setIfInBounds p.1 p.2))[i]? = _
    rw [ih miss.2,Array.getElem?_setIfInBounds,if_neg (Ne.symm miss.1)]

private theorem covered {i : Nat} {writes : List (Nat × Nat)}
    (hit : i ∈ writes.map Prod.fst) :
    ∃ s ∈ writes.map Prod.snd, ∀ a : Array Nat, i < a.size → (store writes a)[i]? = some s := by
  induction writes with
  | nil => simp at hit
  | cons p rest ih =>
    simp only [List.map_cons,List.mem_cons] at hit ⊢
    by_cases later : i ∈ rest.map Prod.fst
    · obtain ⟨s,member,same⟩ := ih later
      exact ⟨s,Or.inr member,fun a inside => same (a.setIfInBounds p.1 p.2) (by simpa)⟩
    · have eq := hit.resolve_right later
      refine ⟨p.2,Or.inl rfl,?_⟩
      intro a inside
      change (store rest (a.setIfInBounds p.1 p.2))[i]? = _
      rw [untouched later,Array.getElem?_setIfInBounds,eq,if_pos rfl,if_pos (eq ▸ inside)]

/-- A covering set of stores overwrites every initial symbol.
In particular the native model's zero-filled prefix is arbitrary. -/
theorem store_independent {a b : Array Nat} {slots symbols : List Nat}
    (shape : a.size = symbols.length) (other : b.size = symbols.length)
    (perm : slots.Perm (List.range symbols.length)) :
    store (slots.zip symbols) a = store (slots.zip symbols) b ∧
      ∀ s ∈ store (slots.zip symbols) b, s ∈ symbols := by
  have same : slots.length = symbols.length := by simpa using perm.length_eq
  have access (i : Nat) (inside : i < symbols.length) :
      ∃ s ∈ symbols, (store (slots.zip symbols) a)[i]? = some s ∧
        (store (slots.zip symbols) b)[i]? = some s := by
    have hit : i ∈ (slots.zip symbols).map Prod.fst := by
      rw [List.map_fst_zip (by omega)]
      exact perm.mem_iff.mpr (List.mem_range.mpr inside)
    obtain ⟨s,mem,read⟩ := covered hit
    rw [List.map_snd_zip (by omega)] at mem
    exact ⟨s,mem,read a (by omega),read b (by omega)⟩
  constructor
  · apply Array.ext (by simp [store_size,shape,other])
    intro i ia ib
    obtain ⟨s,_,left,right⟩ := access i (by simpa [store_size,shape] using ia)
    rw [Array.getElem?_eq_getElem ia] at left
    rw [Array.getElem?_eq_getElem ib] at right
    exact Option.some.inj (left.trans right.symm)
  · intro s mem
    obtain ⟨i,read⟩ := Array.mem_iff_getElem?.mp mem
    have inside := (Array.getElem?_eq_some_iff.mp read).choose
    obtain ⟨_,hit,_,eq⟩ := access i (by simpa [store_size,other] using inside)
    rw [Option.some.inj (read.symm.trans eq)]
    exact hit

private theorem live_symbol {log s : Nat} {freq : List Int}
    (range : Fits freq (2^log)) (used : s ∈ positive freq ∨ s ∈ rare freq) :
    ∃ n, (freq.map Int.natAbs).toArray[s]? = some n ∧ 0 < n ∧ n ≤ 2^log := by
  have live : ∃ f, freq[s]? = some f ∧ f ≠ 0 := by
    rcases used with active | tail
    · obtain ⟨⟨f,i⟩,mem,hit⟩ := List.mem_flatMap.mp active
      obtain ⟨nonzero,rfl⟩ := List.mem_replicate.mp hit
      exact ⟨f,List.mem_zipIdx_iff_getElem?.mp mem,by omega⟩
    · obtain ⟨⟨f,i⟩,mem,hit⟩ := List.mem_filterMap.mp (List.mem_reverse.mp tail)
      change (if f = -1 then some i else none) = some s at hit
      split at hit
      · obtain rfl := Option.some.inj hit
        exact ⟨f,List.mem_zipIdx_iff_getElem?.mp mem,by omega⟩
      · contradiction
  obtain ⟨f,read,ne⟩ := live
  have bound := range f (List.mem_of_getElem? read)
  have := Nat.two_pow_pos log
  exact ⟨f.natAbs,by simp [read],by omega,by omega⟩

theorem live_table {log : Nat} {freq : List Int} {a : Array Nat}
    (range : Fits freq (2^log)) (total : (positive freq).length + (rare freq).length = 2^log)
    (shape : a.size = (positive freq).length)
    (active : ∀ s ∈ a, s ∈ positive freq) :
    (a ++ (rare freq).toArray).size = 2^log ∧
      Live log (freq.map Int.natAbs).toArray (a ++ (rare freq).toArray).toList := by
  have size : (a ++ (rare freq).toArray).size = 2^log := by simp [shape,total]
  refine ⟨size,?_⟩
  intro s mem
  simp only [Array.length_toList,size]
  simp at mem
  obtain ⟨n,read,pos,hi⟩ := live_symbol range (mem.imp_left (active s))
  exact ⟨n,read,pos,by omega⟩

def placed (log : Nat) (freq : List Int) :=
  store ((ZstdFse.spread log (positive freq).length).zip (positive freq))
    (Array.replicate (positive freq).length 0)

theorem Valid.build {log : Nat} {freq : List Int} (valid : Valid log freq) :
    buildFse log freq = (do
      let result ← forIn (placed log freq ++ (rare freq).toArray)
        ((freq.map Int.natAbs).toArray,#[]) (reference log)
      return ⟨log,result.2⟩) := by
  have range : freq.all (fun f => -1 ≤ f && f ≤ ZstdFse.size log) = true := by
    simp only [List.all_eq_true,Bool.and_eq_true,decide_eq_true_eq]
    exact valid.range
  have total := valid.total
  unfold positive rare at total
  rw [buildFse_eq,wireBuildFse,buildWith]
  simp only [guard,range,valid.lo,valid.hi,valid.active,↓reduceIte,and_self,bind,pure,Option.bind_some]
  simp only [ZstdFse.size,total,↓reduceIte,Option.bind_some]
  change (do
    let symbols ← forIn ((ZstdFse.spread log (positive freq).length).zip (positive freq))
        (Array.replicate (positive freq).length 0) symbol
    let result ← forIn (symbols ++ (rare freq).toArray)
        ((freq.map Int.natAbs).toArray,#[]) (reference log)
    return Table.mk log result.2) = _
  rw [store_eq]
  rfl

end RegScript.Zstd.BuildFse

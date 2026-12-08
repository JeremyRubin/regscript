import RegScript.SLHPathBinding
import RegScript.SLHChainBinding
import RegScript.SLHDigits

namespace RegScript.SLH128s
open VM (bigEndian unsigned unsigned_bigEndian)

private theorem chainWidth (pre : Bytes) (first rounds : Nat) (s : Bytes) (hs : s.length = 16) :
    (chainFrom pre first rounds s).length = 16 := by
  induction rounds generalizing first s with
  | zero => exact hs
  | succ n ih => exact ih _ _ (hash16_length _)

private theorem recoverAddress (pad : Bytes) (layer kind a b i j : Nat)
    (ha : a < 256^8) (hb : b < 256^8) (hi : i < 256^4) (hj : j < 256^4)
    (eq : addressPrefix pad layer a kind i = addressPrefix pad layer b kind j) : a = b ∧ i = j := by
  unfold addressPrefix at eq
  have separated := splitAppend (by simp) eq
  have tree := List.append_cancel_left (List.append_cancel_right separated.1)
  have keypair := separated.2
  have ht := congrArg unsigned tree
  have hl := congrArg unsigned keypair
  exact ⟨by simpa only [unsigned_bigEndian _ _ ha, unsigned_bigEndian _ _ hb] using ht,
    by simpa only [unsigned_bigEndian _ _ hi, unsigned_bigEndian _ _ hj] using hl⟩

/-- A WOTS compression collision, or a collision/return in an individual
chain computed at the same address in both replays. -/
def WotsMerge (pad x y sig : Bytes) (layer a b i j first : Nat) : Prop :=
  HashMerge (wotsPkInput pad x sig layer a i first) (wotsPkInput pad y sig layer b j first) ∨
  (a = b ∧ i = j ∧ ∃ k < 35,
    ChainMerge (addressPrefix pad layer a 0 i ++ bigEndian k 4)
      (wotsDigits x)[k]! (wotsDigits y)[k]! 15 (element sig (first+k)))

/-- For the same serialized signature, equal WOTS keys recover the address
and original signed node, or witness a specific merge in the two replays. -/
theorem wotsPk_eq_or_merge (pad x y sig : Bytes) (layer a b i j first : Nat)
    (ha : a < 256^8) (hb : b < 256^8) (hi : i < 256^4) (hj : j < 256^4)
    (hx : x.length = 16) (hy : y.length = 16) (hs : 16 * (first + 35) ≤ sig.length)
    (eq : wotsPk pad x sig layer a i first = wotsPk pad y sig layer b j first) :
    (a = b ∧ i = j ∧ x = y) ∨ WotsMerge pad x y sig layer a b i j first := by
  by_cases same : wotsPkInput pad x sig layer a i first = wotsPkInput pad y sig layer b j first
  case neg => exact .inr (.inl ⟨same, eq⟩)
  unfold wotsPkInput at same
  have preSize : (addressPrefix pad layer a 1 i ++ List.replicate 8 0).length =
      (addressPrefix pad layer b 1 j ++ List.replicate 8 0).length := by simp [addressPrefix]
  obtain ⟨preEq, ends⟩ := splitAppend preSize same
  obtain ⟨rfl, rfl⟩ := recoverAddress pad layer 1 a b i j ha hb hi hj (List.append_cancel_right preEq)
  let pre := addressPrefix pad layer a 0 i
  have width (w : Bytes) (k : Nat) (hk : k ∈ List.range 35) :
      (wotsEndpoint pre sig first k (wotsDigits w)[k]!).length = 16 := by
    have := List.mem_range.mp hk
    exact chainWidth _ _ _ _ (element_width sig _ (by omega))
  have each := flatMap_eq_blocks (List.range 35) _ _
    (fun k hk => (width x k hk).trans (width y k hk).symm) ends
  by_cases merge : ∃ k < 35, ChainMerge (pre ++ bigEndian k 4) (wotsDigits x)[k]!
      (wotsDigits y)[k]! 15 (element sig (first+k))
  · exact .inr (.inr ⟨rfl, rfl, merge⟩)
  left
  refine ⟨rfl, rfl, wotsDigits_injective hx hy ?_⟩
  apply List.ext_getElem (by rw [wotsDigits_length, wotsDigits_length])
  intro k hkA hkB
  have hk : k < 35 := (wotsDigits_length x) ▸ hkA
  have d := wotsDigits_lt x _ (List.getElem_mem hkA)
  have e := wotsDigits_lt y _ (List.getElem_mem hkB)
  have inv := chainFrom_first_eq_or_merge (pre ++ bigEndian k 4)
    (wotsDigits x)[k]! (wotsDigits y)[k]! 15 (element sig (first+k))
    (by rw [getElem!_pos (wotsDigits x) k hkA]; omega)
    (by rw [getElem!_pos (wotsDigits y) k hkB]; omega)
    (each k (List.mem_range.mpr hk))
  simpa only [getElem!_pos (wotsDigits x) k hkA, getElem!_pos (wotsDigits y) k hkB]
    using inv.resolve_right (fun h => merge ⟨k,hk,h⟩)

/-- The two XMSS verifications collide along the shared authentication
path, or at the WOTS+ verification that supplied its leaf. -/
def XmssMerge (pad x y sig : Bytes) (layer a b i j : Nat) : Prop :=
  let first := 1 + 14 * 13 + layer * 44
  PathMerge (addressPrefix pad layer a 2 0) (addressPrefix pad layer b 2 0) 0 i j
    (wotsPk pad x sig layer a i first) (wotsPk pad y sig layer b j first)
    (authPath sig (first+35) 9) ∨ WotsMerge pad x y sig layer a b i j first

theorem xmss_eq_or_merge (pad x y sig : Bytes) (layer a b i j : Nat)
    (ha : a < 256^8) (hb : b < 256^8) (hi : i < 256^4) (hj : j < 256^4)
    (hx : x.length = 16) (hy : y.length = 16) (hs : sig.length = 7856) (hl : layer < 7)
    (eq : xmssRoot pad x sig layer a i = xmssRoot pad y sig layer b j) :
    (a = b ∧ i = j ∧ x = y) ∨ XmssMerge pad x y sig layer a b i j := by
  let first := 1 + 14 * 13 + layer * 44
  have width := authPath_widths sig (first+35) 9 (by dsimp [first]; omega)
  have h := pathFrom_eq_or_merge _ _ 0 i j
    (wotsPk pad x sig layer a i first) (wotsPk pad y sig layer b j first) _
    (by simp [addressPrefix]) (hash16_length _) (hash16_length _) width eq
  rcases h with pk | collision
  · rcases wotsPk_eq_or_merge pad x y sig layer a b i j first ha hb hi hj hx hy
      (by dsimp [first]; omega) pk with same | bad
    · exact .inl same
    · exact .inr (.inr bad)
  · exact .inr (.inl collision)

/-- Follow both concrete hypertree replays. A merge records the XMSS layer
in which a collision or chain return is witnessed. -/
def HypertreeMerge (pad sig : Bytes) (layer count : Nat) (x y : Bytes) (a b i j : Nat) : Prop :=
  match count with
  | 0 => False
  | n+1 => XmssMerge pad x y sig layer a b i j ∨
      HypertreeMerge pad sig (layer+1) n (xmssRoot pad x sig layer a i)
        (xmssRoot pad y sig layer b j) (a/512) (b/512) (a%512) (b%512)

theorem hypertree_eq_or_merge (pad sig : Bytes) (layer count : Nat)
    (x y : Bytes) (a b i j : Nat)
    (ha : a < 256^8) (hb : b < 256^8) (hi : i < 256^4) (hj : j < 256^4)
    (hx : x.length = 16) (hy : y.length = 16) (hs : sig.length = 7856) (hl : layer+count ≤ 7)
    (eq : hypertreeLayers pad sig layer count x a i = hypertreeLayers pad sig layer count y b j) :
    (x = y ∧ (0 < count → a = b ∧ i = j)) ∨ HypertreeMerge pad sig layer count x y a b i j := by
  induction count generalizing layer x y a b i j with
  | zero => exact .inl ⟨eq, by omega⟩
  | succ n ih =>
    have size (w : Bytes) (t k : Nat) : (xmssRoot pad w sig layer t k).length = 16 :=
      pathFrom_length _ _ _ _ _ (hash16_length _)
    rcases ih (layer+1) _ _ (a/512) (b/512) (a%512) (b%512)
      (by omega) (by omega) (by omega) (by omega) (size x a i) (size y b j) (by omega) eq with
      ⟨same,_⟩ | later
    · rcases xmss_eq_or_merge pad x y sig layer a b i j ha hb hi hj hx hy hs (by omega) same with
        ⟨rfl,rfl,rfl⟩ | bad
      · exact .inl ⟨rfl, fun _ => ⟨rfl,rfl⟩⟩
      · exact .inr (.inl bad)
    · exact .inr (.inr later)

end RegScript.SLH128s

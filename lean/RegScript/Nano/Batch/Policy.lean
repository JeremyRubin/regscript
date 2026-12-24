import RegScript.Nano.Batch.Context
import RegScript.Nano.Directory.Bindings

namespace RegScript.NanoBase.BatchPolicy
open ReleaseControl DirectoryBindings

/-- A parsed directory fixes the number of records and the argument
count of each routine, including aliases with their own arity. -/
structure Valid (d : Directory) : Prop where
  banks : d.banks.length ≤ 64
  cursors : d.cursorBanks.length ≤ 255
  routines : d.routines.length ≤ 255
  arities : d.arities.length = d.routines.length
  returns : d.returns.length = d.routines.length
  starts : d.starts.2.length = d.routines.length
  arity : ∀ n, n ∈ d.arities → n ≤ 15

/-- The order comparison is shared by all calls from the same body.
Only declared rows may be selected. -/
structure Pins (m : Nat) where
  banks : Word m
  counts : Fin 64 → Word m
  routines : Word m
  arity : Fin 255 → Word m
  marker : Fin 255 → Fin m
  definition : Fin m

def ports (p : Pins m) : BatchContext.Ports m where
  lookup := DirectoryBindings.select p.banks p.counts
  arity id next := if h : id.toNat<255 then
    DirectoryCode.greater p.routines id.toNat
      (Compile.selectRows 16 next ((List.finRange 32).reverse.map (p.arity ⟨id.toNat,h⟩)) 0)
      .reject 32 (Nat.le_refl _)
    else .reject
  marker id yes no := if h : id.toNat<255 then .branch (p.marker ⟨id.toNat,h⟩) yes no else no
  definition := p.definition

structure Loaded (p : Pins m) (f : Frame m) (d : Directory) (mode : Option Nat) : Prop where
  banks : (PinnedWord.value p.banks f).toNat = d.banks.length
  counts : ∀ i : Fin 64, ∀ b, d.banks[i.val]?=some b → (PinnedWord.value (p.counts i) f).toNat = b.cursorCount
  routines : (PinnedWord.value p.routines f).toNat = d.routines.length
  arity : ∀ i : Fin 255, ∀ a, d.arities[i.val]?=some a → (PinnedWord.value (p.arity i) f).toNat = a
  marker : ∀ i : Fin 255, f (p.marker i) = callMarker d mode i.val
  definition : f p.definition = mode.isSome

theorem ready (p : Pins m) (f : Frame m) (d : Directory) (mode : Option Nat)
    (ok : Valid d) (live : Loaded p f d mode) : BatchContext.Ready (ports p) f d mode where
  lookup sel next := DirectoryBindings.select_eq p.banks p.counts sel next f d ok.banks live.banks live.counts ok.cursors
  small := ok.cursors
  arity := by
    intro id next
    have len := ok.arities
    have lim := ok.routines
    by_cases h : id.toNat<255
    · simp only [ports,dif_pos h,DirectoryCode.greater_word _ _ (by omega : id.toNat<2^32),
        live.routines,arities,List.getElem?_map]
      by_cases active : id.toNat<d.routines.length
      · have present : id.toNat<d.arities.length := by omega
        have fit := ok.arity d.arities[id.toNat] (List.getElem_mem present)
        have stored := live.arity ⟨id.toNat,h⟩ _ (List.getElem?_eq_getElem present)
        simp only [active,if_true,Compile.selectRows_eq,word_address,stored,
          if_pos (show d.arities[id.toNat]<16 by omega),List.getElem?_eq_getElem present,Option.map_some,Option.bind_some]
        congr 2
        exact (Nat.mod_eq_of_lt (by omega : d.arities[id.toNat]<256)).symm
      · rw [if_neg active,List.getElem?_eq_none (by omega)]
        rfl
    · simp [ports,h,arities,List.getElem?_eq_none (by omega : d.arities.length≤id.toNat),run]
  marker := by
    intro id yes no
    by_cases h : id.toNat<255
    · simp [ports,h,run,live.marker]
    · have lim := ok.routines
      have len := ok.starts
      cases mode <;> simp [ports,h,callMarker,List.getElem?_eq_none (by omega : d.starts.2.length≤id.toNat)]
  definition := live.definition
  routines := ok.arities
  returns := ok.arities.trans ok.returns.symm

end RegScript.NanoBase.BatchPolicy

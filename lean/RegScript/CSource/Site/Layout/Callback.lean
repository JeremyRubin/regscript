import RegScript.CSource.Site.Layout.Driver
import RegScript.ReleaseSiteFocus

namespace RegScript.CSource.ReleaseLayout
open ReleaseControl ReleaseSite

/-- Materialize just the view borrowed by signature_site from the executing
main walker. The local layout scan takes an independent scratch allocation. -/
def caller (scratch : Driver.Scratch) (ords : List Nat) (pc : Nat) : Step.State Unit :=
  {Walk.start [] scratch () with
    pos := pc.toUInt64
    loops := ords.length.toUInt32
    slots.ordinals := fun j => ords.reverse[j.val]?.map Nat.toUInt8
    inLoop := !ords.isEmpty
    ordinal := (ords.headD 0).toUInt8}

noncomputable def callback (d : Directory) (scratch : Driver.Scratch) (ords : List Nat) (pc : Nat) : Option Nat :=
  (returned d scratch (caller scratch ords pc)).join

theorem focus_depth {d : Directory} {depth pc bs code t ords}
    (shape : Shape d depth pc bs code) (room : depth.loops ≤ 4) (focus : Focus t ords code) :
    depth.loops + ords.length ≤ 4 := by
  induction shape generalizing t ords with
  | nil => cases focus
  | op read suffix ih => cases focus with
    | here => simpa using room
    | tail _ f => exact ih room f
  | branch read ok left right suffix il ir is =>
    cases focus with
    | left _ _ _ f => exact il room f
    | right _ _ _ f => exact ir room f
    | tail _ f => exact is room f
  | loop read ok child suffix ic is =>
    cases focus with
    | tail _ f => exact is room f
    | loop _ _ _ _ f =>
      have bound : _ + _ ≤ 4 := ic (by change _+1 ≤ 4; change _ < 4 at ok; omega) f
      dsimp only at bound
      simp only [List.length_cons]; omega

theorem callback_defined (d : Directory) (scratch : Driver.Scratch) (code : List Instr)
    (parsed : scan d false d.main = .code code) (size : d.main.length ≤ 4000000)
    (ords : List Nat) (pc : Nat) (hit : Focus pc ords.reverse code) (bytes : ∀ o ∈ ords, o < 256) :
    returned d scratch (caller scratch ords pc) = some (siteAt d ords pc) := by
  have shape := mainShape d parsed
  have inside := shape.focus_inside hit
  have limited := focus_depth shape (by decide) hit
  have small : ords.length ≤ 4 := by simpa using limited
  let c := caller scratch ords pc
  have position : c.pos.toNat = pc := UInt64.toNat_ofNat_of_lt' (by change pc < 2^64; omega)
  have len : c.loops.toNat = ords.length := UInt32.toNat_ofNat_of_lt' (by change _ < 2^32; omega)
  have active : ReleaseExecHeader.activeOrds [] c = some ords := by
    apply ReleaseExecHeader.activeOrds_of_slots c ords len small
    intro j n at_
    have member := List.mem_of_getElem? at_
    exact ⟨by simp [c,caller,at_],bytes n (by simpa using member)⟩
  have measured := query_eq d scratch c code parsed size ords active len.symm
    (len ▸ small) (position ▸ hit)
  rw [position] at measured
  obtain ⟨idx,found⟩ := Focus.siteAt parsed hit
  rw [found]
  exact returned_eq (measured.trans found)

theorem callback_eq (d : Directory) (scratch : Driver.Scratch) (code : List Instr)
    (parsed : scan d false d.main = .code code) (size : d.main.length ≤ 4000000)
    (ords : List Nat) (pc : Nat) (hit : Focus pc ords.reverse code) (bytes : ∀ o ∈ ords, o < 256) :
    callback d scratch ords pc = siteAt d ords pc := by
  rw [callback,callback_defined d scratch code parsed size ords pc hit bytes]
  rfl

/-- At a reached main atom, the logical callback and the original source
query may even start with different uninitialized scratch contents. -/
theorem callback_borrowed (d : Directory) (scratch other : Driver.Scratch) (c : Step.State μ)
    (code : List Instr) (parsed : scan d false d.main = .code code) (size : d.main.length ≤ 4000000)
    (ords : List Nat) (active : ReleaseExecHeader.activeOrds [] c = some ords)
    (length : ords.length = c.loops.toNat) (small : c.loops.toNat ≤ 4)
    (hit : Focus c.pos.toNat ords.reverse code) :
    callback d other ords c.pos.toNat = query d scratch c := by
  rw [query_eq d scratch c code parsed size ords active length small hit]
  apply callback_eq d other code parsed size ords c.pos.toNat hit
  intro n member
  have inside : n ∈ ords.reverse := by simpa using member
  obtain ⟨i,at_⟩ := List.mem_iff_getElem?.mp inside
  have bound := (List.getElem?_eq_some_iff.mp at_).choose
  simp only [List.length_reverse,length] at bound
  let j : Fin 4 := ⟨i,by omega⟩
  obtain ⟨v,_,eq⟩ := ReleaseExecHeader.activeOrds_main_slot active j bound
  have same := Option.some.inj (eq.symm.trans at_)
  have byte := v.toNat_lt
  omega

end RegScript.CSource.ReleaseLayout

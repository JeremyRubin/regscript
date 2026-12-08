import RegScript.NativeLayout
import RegScript.WalkerStep

namespace RegScript.Native
open VM Wire

/-- A physical execution interval is a suffix or arm of the original code.
Only traversing a REPEAT introduces a supplied ordinal. -/
inductive Interval (root : List Instr) : List Instr → List Nat → Prop
  | top : Interval root root []
  | rest (p : Interval root (i :: tail) ords) : Interval root tail ords
  | yes (p : Interval root (.branch sel yesCode noCode :: tail) ords) : Interval root yesCode ords
  | no (p : Interval root (.branch sel yesCode noCode :: tail) ords) : Interval root noCode ords
  | body (p : Interval root (.loop count len code :: tail) ords) (j : Nat) (fits : j < 256) :
      Interval root code (j :: ords)

private theorem hasLeft (x y : SiteLayout) (hit : x.index.isSome) : (x.append y).index.isSome := by
  cases h : x.index <;> simp_all [SiteLayout.append]

private theorem hasRight (x y : SiteLayout) (hit : y.index.isSome) : (x.append y).index.isSome := by
  cases h : x.index <;> simp_all [SiteLayout.append]

private theorem Interval.lift (p : Interval root code ords) (target : Nat) (inner : List Nat)
    (hit : (codeLayout target inner code).index.isSome) :
    (codeLayout target (ords.reverse ++ inner) root).index.isSome := by
  induction p generalizing inner with
  | top => exact hit
  | rest _ ih => exact ih _ (hasRight _ _ hit)
  | yes _ ih => exact ih _ (hasLeft _ _ (hasRight _ _ (hasLeft _ _ hit)))
  | no _ ih => exact ih _ (hasLeft _ _ (hasRight _ _ (hasRight _ _ hit)))
  | body p j fits ih =>
    rw [List.reverse_cons, List.append_assoc]
    apply ih (j :: inner)
    apply hasLeft
    simp only [instrLayout, List.tail_cons, List.head?_cons]
    cases h : (codeLayout target inner _).index <;> simp_all

/-- Every ordinary opcode reached with its enclosing ordinals has a site.
This includes either IF arm and every visit of every nested REPEAT. -/
theorem Interval.site (p : Interval root (.op pc h args :: suffix) ords) (len : Nat) :
    ∃ idx, (ExecFrame.mk root len ords).siteAt pc = some idx := by
  have head : (codeLayout pc [] (.op pc h args :: suffix)).index.isSome := by
    apply hasLeft
    simp [instrLayout]
  have contains := p.lift pc [] head
  simp only [List.append_nil] at contains
  exact Option.isSome_iff_exists.mp contains

private theorem Interval.bytes (p : Interval root code ords) :
    (ords.map Nat.toUInt8).map UInt8.toNat = ords := by
  induction p with
  | top => rfl
  | rest _ ih | yes _ ih | no _ ih => exact ih
  | body _ j fits ih => simp only [List.map_cons, ih, Nat.toUInt8, UInt8.toNat_ofNat', Nat.mod_eq_of_lt fits]

/-- Native HERE debits before a full physical layout walk and checks the
uint32 sentinel before installing the selected site. -/
def selectAt (wire : Bytes) (ords : List Nat) (pc : Nat) (st : Machine) : Option Machine := do
  let paid ← st.debit (units wire.length)
  let active := ords.map Nat.toUInt8
  let after ← Layout.runWord wire pc (fun i => active.reverse[i]?.getD 0)
  guard (after.selected.toNat < 0xffffffff)
  return {paid with site := after.selected.toNat}

theorem selectAt_eq (wire : Bytes) (root : List Instr) (parsed : scan wire = .program root)
    (size : wire.length ≤ 4000000) (p : Interval root (.op pc h args :: suffix) ords) :
    selectAt wire ords pc = VM.selectHere ⟨root,wire.length,ords⟩ pc := by
  obtain ⟨index, hit⟩ := p.site wire.length
  obtain ⟨after, run, _, found⟩ := Layout.runWord_exact wire root parsed size pc (ords.map Nat.toUInt8)
    (fun i => (ords.map Nat.toUInt8).reverse[i]?.getD 0) (fun i v hv => by simp [hv])
  rw [p.bytes] at found
  funext st
  simp [selectAt, selectHere, run, hit, found _ hit]

end RegScript.Native

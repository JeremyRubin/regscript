import RegScript.FourHFastRead
import RegScript.FourHReversedCodes
import RegScript.FourHCodeLayout

namespace RegScript.FourHNative
open FourHQuickPrefix (Entry start reverse)

private abbrev Quick := Nat → Option Entry

/-- Effect at one address of the C++ strided loop, including its upper bound. -/
private def install (w code symbol : Nat) (q : Quick) : Quick := fun key =>
  let reversed := reversedAt code >>> (9-w)
  if key < 512 ∧ key % 2^w = reversed then some ⟨w,code,symbol⟩ else q key

private theorem install_sound (f : FlatCode) (q : Quick) (sound : QuickSound f 15 q)
    (w j : Nat) (depth : 0 < w ∧ w ≤ 9) (rank : j < f.count w)
    (room : start f.count w + f.count w ≤ 2^w) :
    QuickSound f 15 (install w (start f.count w + j)
        (f.symbols (symbolOffset f.count w + j)) q) := by
  intro key e he
  dsimp only [install] at he
  split at he
  · rename_i write
    have valid : start f.count w+j < 2^w := by omega
    rw [reversedCode_eq _ _ depth.2] at write
    have hit := (FourHQuickPrefix.match_iff key
      ⟨w, start f.count w+j, f.symbols (symbolOffset f.count w+j)⟩ valid).mp write.2
    simp only [Option.some.injEq] at he
    subst e
    change reverse w key = start f.count w+j at hit
    refine ⟨depth.1,depth.2,by dsimp; omega,?_,?_⟩
    · dsimp [FourHQuickPrefix.hits]; omega
    · dsimp; simp [hit]
  · exact sound _ _ he

private def fillRow (f : FlatCode) (first off w : Nat) (q : Quick) : Quick :=
  (List.range (f.count w)).foldl (fun old j => install w (first+j) (f.symbols (off+j)) old) q

private theorem fill_sound (f : FlatCode) (w : Nat) (depth : 0 < w ∧ w ≤ 9)
    (room : start f.count w + f.count w ≤ 2^w) (q : Quick) (sound : QuickSound f 15 q) :
    QuickSound f 15 (fillRow f (start f.count w) (symbolOffset f.count w) w q) := by
  unfold fillRow
  suffices loop : ∀ js : List Nat, (∀ j ∈ js, j < f.count w) → ∀ q : Quick,
      QuickSound f 15 q → QuickSound f 15 (js.foldl
        (fun old j => install w (start f.count w+j) (f.symbols (symbolOffset f.count w+j)) old) q) by
    exact loop _ (by simp) q sound
  intro js
  induction js with
  | nil => intro _ old good; exact good
  | cons j js ih =>
    intro bounded q h
    apply ih (fun k hk => bounded k (.tail _ hk))
    exact install_sound _ _ h _ _ depth (bounded j (.head _)) room

def fillQuick (f : FlatCode) (pairs : List (Nat × Nat)) : Nat → Option Entry :=
  (List.range' 1 9).foldl (fun q w =>
    let (first,off) := pairs[w-1]!
    fillRow f first off w q) (fun _ => none)

theorem fillQuick_sound (f : FlatCode) (zero : f.count 0 = 0)
    (fit : FourHCanonical.fits 0 2 (sizesAt f.count 1 15)) :
    QuickSound f 15 (fillQuick f (firstCodes 0 0 (sizesAt f.count 1 15))) := by
  let pairs := firstCodes 0 0 (sizesAt f.count 1 15)
  have fit' : FourHCanonical.fits (start f.count 1) (2^1) (sizesAt f.count 1 15) := by
    simpa [start, zero] using fit
  have coords (w : Nat) (pos : 0 < w) (short : w ≤ 9) :
      pairs[w-1]! = (start f.count w, symbolOffset f.count w) := by
    have pair := firstCodes_at f.count 1 15 (w-1) (by omega)
    simp [show 1+(w-1) = w by omega] at pair
    have z : start f.count 1 = 0 := by simp [start, zero]
    have zo : symbolOffset f.count 1 = 0 := by simp [symbolOffset, zero]
    rw [z,zo] at pair
    obtain ⟨hw,h⟩ := List.getElem_of_getElem? pair
    exact (getElem!_pos pairs (w-1) hw).trans h
  unfold fillQuick
  change QuickSound f 15 ((List.range' 1 9).foldl _ (fun _ => none))
  suffices loop : ∀ ws : List Nat, (∀ w ∈ ws, 0 < w ∧ w ≤ 9) → ∀ q : Quick,
      QuickSound f 15 q → QuickSound f 15 (ws.foldl
        (fun old w => fillRow f pairs[w-1]!.1 pairs[w-1]!.2 w old) q) by
    apply loop (List.range' 1 9) (fun w hw => ?_) _ (by intro key e h; simp at h)
    obtain ⟨i,hi,eq⟩ := List.mem_range'.mp hw; simp at eq; omega
  intro ws
  induction ws with
  | nil => intro _ old good; exact good
  | cons w ws ih =>
    intro bounded old sound
    have depth := bounded w (.head _)
    apply ih (fun j hj => bounded j (.tail _ hj))
    change QuickSound f 15 (fillRow f pairs[w-1]!.1 pairs[w-1]!.2 w old)
    rw [coords w depth.1 depth.2]
    apply fill_sound _ _ depth _ _ sound
    simpa [show 1+(w-1) = w by omega] using fit_row f.count 1 15 (w-1) (by omega) fit'

end RegScript.FourHNative

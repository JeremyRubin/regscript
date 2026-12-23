import RegScript.RV.Reserve.Return

namespace RegScript.RVReserve
open RV64 Compute

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def badArgs (r : Registers) : Prop :=
  r 10 = 0 ∨ r 13 = 0 ∨ (r 11 = 0 ∧ r 12 ≠ 0)

theorem signed_cap (n : Nat) : rv.signed 32 n ≤ blockLimit ↔ n ≤ blockLimit := by
  change sx 32 n ≤ 4000000 ↔ n ≤ 4000000
  unfold sx
  split <;> omega

theorem signed_small {n : Nat} (ok : n ≤ blockLimit) : rv.signed 32 n = n := by
  unfold blockLimit at ok
  exact if_pos (by omega : n < 2^(32-1))

def savedRam (r : Registers) (f : Nat) (m : RAM) := applyStores (Spill.saves r f spills) m

theorem savedFrame {r : Registers} {f : Nat} (stack : Stack r f) (m : RAM) :
    Frame r m f (savedRam r f m) := by
  have inside : ∀ x ∈ spills, x.2+8 ≤ 160 := by decide +kernel
  constructor
  · intro p outside
    apply Spill.untouched_byte
    intro x hx
    have := inside x hx
    omega
  · exact Spill.restore_fields stack.fits inside (by decide +kernel) (fun _ _ _ => rfl)

private theorem prologue (a : Alu) (s : Registers) (k : Nat) :
    execute a code (k+14) 0 s =
      let f := a.plus (s 2) (2^64-160)
      Spill.save a s f (execute a code k 14 (put s 2 f)) spills := by rfl

theorem allocate {r : Registers} {f : Nat} (stack : Stack r f) (k : Nat) (m : RAM) :
    (linked reserveBytes (k+14) r).drive m =
      (execute rv code k 14 (put r 2 f)).drive (savedRam r f m) := by
  change (execute rv code (k+14) 0 r).drive m = _
  rw [prologue]
  have room := stack.room
  have sub : rv.plus (r 2) (2^64-160) = f := by
    change (r 2 + (2^64-160)) % 2^64 = f
    rw [stack.stack]; omega
  have plus (x : Nat) (hx : x ≤ 152) : rv.plus f x = f+x :=
    Nat.mod_eq_of_lt (by omega : f+x < 2^64)
  dsimp only
  rw [sub]
  simp (disch := decide) only [Spill.save, spills, Trace.drive, savedRam,
    Spill.saves, List.map_cons, List.map_nil, applyStores, plus]

private theorem start (a : Alu) (s : Registers) (k : Nat) :
    execute a code (k+8) 14 s =
      let t := put (put s 9 (a.plus (s 10) 0)) 10 (a.plus 0 0)
      if t 9 = 0 then execute a code (k+5) 27 t else
      let u := put t 8 (a.plus (s 13) 0)
      if s 13 = 0 then execute a code (k+3) 27 u else
      let v := put u 18 (a.plus (s 12) 0)
      if s 11 ≠ 0 then execute a code (k+1) 22 v else
      if v 18 ≠ 0 then execute a code k 26 v else execute a code k 22 v := by rfl

private theorem active_sp (r : Registers) (f : Nat) : Active r (put r 2 f) f :=
  ⟨rfl, fun i h _ => if_neg (by unfold fixed at h; omega)⟩

private def firstArgs (r : Registers) (f : Nat) :=
  put (put (put r 2 f) 9 (r 10)) 10 (rv.plus 0 0)

private def args (r : Registers) (f : Nat) := put (put (firstArgs r f) 8 (r 13)) 18 (r 12)

private theorem branches {r : Registers} {f : Nat} (stack : Stack r f) (k : Nat) :
    execute rv code (k+8) 14 (put r 2 f) =
      (if r 10 = 0 then execute rv code (k+5) 27 (firstArgs r f) else
       if r 13 = 0 then execute rv code (k+3) 27 (put (firstArgs r f) 8 (r 13)) else
       if r 11 ≠ 0 then execute rv code (k+1) 22 (args r f) else
       if r 12 ≠ 0 then execute rv code k 26 (args r f) else
         execute rv code k 22 (args r f)) := by
  rw [start rv _ k]
  dsimp only
  have plus (i : Nat) : rv.plus (r i) 0 = r i := (Nat.mod_eq_of_lt (by simpa using stack.fits i :
    r i+0 < 2^64)).trans (Nat.add_zero _)
  rw [show put r 2 f 10 = r 10 from rfl, show put r 2 f 13 = r 13 from rfl,
    show put r 2 f 11 = r 11 from rfl, show put r 2 f 12 = r 12 from rfl,
    plus 10,plus 12,plus 13]
  rfl

private theorem checks {r : Registers} {f : Nat} (stack : Stack r f) (k : Nat) (m : RAM) :
    (linked reserveBytes (k+22) r).drive m =
      (if r 10 = 0 then execute rv code (k+5) 27 (firstArgs r f) else
       if r 13 = 0 then execute rv code (k+3) 27 (put (firstArgs r f) 8 (r 13)) else
       if r 11 ≠ 0 then execute rv code (k+1) 22 (args r f) else
       if r 12 ≠ 0 then execute rv code k 26 (args r f) else
         execute rv code k 22 (args r f)).drive (savedRam r f m) := by
  rw [allocate stack (k+8),branches stack k]

private theorem firstActive (r : Registers) (f : Nat) : Active r (firstArgs r f) f :=
  ((active_sp r f).change (by unfold fixed; omega)).change (by unfold fixed; omega)

private theorem argsActive (r : Registers) (f : Nat) : Active r (args r f) f :=
  ((firstActive r f).change (by unfold fixed; omega)).change (by unfold fixed; omega)

/-- Invalid arguments return through the shared epilogue without
reading the balance or touching any memory outside the frame. -/
theorem drive_null {r : Registers} {f : Nat} (k : Nat) (m : RAM) (stack : Stack r f)
    (bad : badArgs r) : Done r m f none ((linked reserveBytes (k+38) r).drive m) := by
  rw [checks stack (k+16)]
  have frame := savedFrame stack m
  unfold badArgs at bad
  split
  · refine finish (answer := none) (m := m) _ stack ?_ frame rfl
    exact firstActive r f
  split
  · refine finish (answer := none) (m := m) _ stack ?_ frame rfl
    exact (firstActive r f).change (by unfold fixed; omega)
  rw [if_neg (by omega : ¬r 11 ≠ 0), if_pos (by omega : r 12 ≠ 0)]
  refine reject stack frame ?_ (by omega)
  exact argsActive r f

private theorem enter_trace {r : Registers} {f : Nat} (k : Nat) (stack : Stack r f)
    {rest : List Event} {post : Trace → Prop}
    (go : (execute rv code k 14 (put r 2 f)).reaches rest post) :
    (linked reserveBytes (k+14) r).reaches (Spill.saves r f spills ++ rest) post := by
  change (execute rv code (k+14) 0 r).reaches _ _
  rw [prologue]
  dsimp only
  have sub : rv.plus (r 2) (2^64-160) = f := by
    change (r 2 + (2^64-160)) % 2^64 = f
    rw [stack.stack]; have := stack.room; omega
  rw [sub]
  exact Spill.save_eq (fields := spills) stack.room (by decide +kernel) go

private theorem null_branch {r : Registers} (bad : badArgs r)
    (P : Trace → Prop) (a b c d e : Trace) (ha : P a) (hb : P b) (hd : P d) :
    P (if r 10 = 0 then a else if r 13 = 0 then b else
       if r 11 ≠ 0 then c else if r 12 ≠ 0 then d else e) := by
  unfold badArgs at bad
  split
  · exact ha
  split
  · exact hb
  rw [if_neg (by omega : ¬r 11 ≠ 0),if_pos (by omega : r 12 ≠ 0)]
  exact hd

private theorem clear (a : Alu) (s : Registers) (k : Nat) :
    execute a code (k+1) 26 s = execute a code k 27 (put s 10 (a.plus 0 0)) := by rfl

private theorem return_zero {r s : Registers} {f : Nat} (j : Nat) (fuel : 15 ≤ j)
    (stack : Stack r f) (active : Active r s f) (zero : s 10 = 0) :
    (execute rv code j 27 s).reaches (Spill.loads r f spills) (Returned r 0) := by
  rw [show j=j-15+15 by omega]
  exact leave (j-15) stack active zero

/-- Null arguments cause exactly the frame saves and restores. -/
theorem call_null {r : Registers} {f : Nat} (k : Nat) (stack : Stack r f) (bad : badArgs r) :
    (linked reserveBytes (k+38) r).reaches
      (Spill.saves r f spills ++ Spill.loads r f spills) (Returned r 0) := by
  apply enter_trace (k+24) stack
  rw [branches stack (k+16)]
  refine null_branch bad (fun t => t.reaches (Spill.loads r f spills) (Returned r 0)) _ _ _ _ _ ?_ ?_ ?_
  · exact return_zero _ (by omega) stack (firstActive r f) rfl
  · exact return_zero _ (by omega) stack ((firstActive r f).change (by unfold fixed; omega)) rfl
  · rw [clear rv _ (k+15)]
    exact leave k stack ((argsActive r f).change (by unfold fixed; omega)) rfl

private theorem balance_step (a : Alu) (s : Registers) (k : Nat) :
    execute a code (k+4) 22 s =
      .read 4 (a.plus (s 9) 0) fun n =>
        let limit := a.plus 4001792 (2^64-1792)
        let t := put (put (put s 12 (a.signed 32 n)) 10 4001792) 10 limit
        if limit ≥ a.signed 32 n then execute a code k 42 t else execute a code k 26 t := by rfl

def checked (r : Registers) (f n : Nat) :=
  put (put (put (args r f) 12 (rv.signed 32 n)) 10 4001792) 10 blockLimit

theorem checkedActive (r : Registers) (f n : Nat) : Active r (checked r f n) f := by
  unfold checked
  repeat first | exact argsActive r f | refine Active.change ?_ (by unfold fixed; omega)

theorem enter {r : Registers} {m : RAM} {f n : Nat} (k : Nat)
    (layout : Layout r f) (valid : ¬badArgs r) (balance : readLE m 4 (r 10) = n) :
    ∃ j, k ≤ j ∧ (linked reserveBytes (k+26) r).drive m =
      (execute rv code j (if n ≤ blockLimit then 42 else 26) (checked r f n)).drive (savedRam r f m) := by
  rw [checks layout.toStack (k+4)]
  unfold badArgs at valid
  rw [if_neg (by omega : ¬r 10 = 0),if_neg (by omega : ¬r 13 = 0)]
  have read := ((savedFrame layout.toStack m).outside.read layout.blockAway).trans balance
  have step (j : Nat) : (execute rv code (j+4) 22 (args r f)).drive (savedRam r f m) =
      (execute rv code j (if n ≤ blockLimit then 42 else 26) (checked r f n)).drive (savedRam r f m) := by
    rw [balance_step,show args r f 9 = r 10 from rfl,
      show rv.plus (r 10) 0 = r 10 from Nat.mod_eq_of_lt (layout.fits _),Trace.drive,read]
    dsimp only
    rw [show rv.plus 4001792 (2^64-1792) = blockLimit from rfl]
    by_cases ok : n ≤ blockLimit
    · rw [if_pos ok,if_pos ((signed_cap n).mpr ok)];rfl
    · rw [if_neg ok,if_neg (mt (signed_cap n).mp ok)];rfl
  split
  · exact ⟨k+1, by omega, step (k+1)⟩
  · rw [if_neg (by omega : ¬r 12 ≠ 0)]
    exact ⟨k, Nat.le_refl _, step k⟩

theorem drive_over {r : Registers} {m : RAM} {f n : Nat} (k : Nat)
    (layout : Layout r f) (valid : ¬badArgs r) (balance : readLE m 4 (r 10) = n)
    (over : ¬n ≤ blockLimit) : Done r m f none ((linked reserveBytes (k+42) r).drive m) := by
  obtain ⟨j, ge, eq⟩ := enter (k+16) layout valid balance
  rw [eq,if_neg over]
  exact reject layout.toStack (savedFrame layout.toStack m) (checkedActive r f n) (by omega)

end RegScript.RVReserve

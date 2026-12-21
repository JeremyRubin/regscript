import RegScript.RV.Match.Owner

namespace RegScript.RVPagedMatch
open RV64 RVSlot Zstd
open RVDestination (installed)

set_option maxRecDepth 8192
set_option maxHeartbeats 350000

private theorem selector {s : Registers} {out start i k : Nat} {body physical h}
    {rest : List Event} {finish : Trace → Prop}
    (ok : admit body physical = some h) (present : i*Native.page < h.size)
    (record : out+160 ≤ 2^64) (backing : start+h.tape.length ≤ 2^64)
    (arg : s 18 = out) (threshold : s 23 = 3)
    (page : rv.right (s 10) 11 = i)
    (first : rv.right (s 10) 17 = 0 ↔ i < 64)
    (initial : destPrep rv s 12 = i)
    (after : ∀ n t, k ≤ n → Unchanged (destPrep rv s) t 12 14 →
      t 12 = pageSlot wordRead (schedule h) i →
      (execute rv code n 64 t).reaches rest finish) :
    (execute rv code (k+19) 45 s).reaches (events (schedule h) out start i ++ rest) finish := by
  have branch := destPick rv s k
  rw [arg, threshold, page] at branch
  rw [branch]
  exact @pick_eq (destPrep rv s) 12 out i (rv.right (s 10) 17) start k
    (fun n => execute rv code n 64) rest finish body physical h
    ok present record backing initial first after

private theorem store_selected {s r t : Registers} {out base pos i slot k n : Nat}
    {rest : List Event} {finish : Trace → Prop}
    (record : out+160 ≤ 2^64) (small : i*2048 < 4000000) (bound : slot < 64)
    (space : base+slot*2048 < 2^64)
    (initial : Unchanged s r 10 20) (arg : r 18 = out) (cursor : r 10 = pos)
    (low : r 20 = pos%2048) (page : r 11 = i)
    (next : ∀ j u, k ≤ j → Unchanged s u 10 20 →
      u 18 = out → u 10 = pos → u 20 = pos%2048 → u 11 = base+slot*2048 →
      (execute rv code j 71 u).reaches rest finish)
    (fuel : k+7 ≤ n) (kept : Unchanged r t 12 14) (choice : t 12 = slot) :
    (execute rv code n 64 t).reaches (installed out base i slot ++ rest) finish := by
  have address := (kept 18 (by decide)).trans arg
  have index := (kept 11 (by decide)).trans page
  have after : ∀ u, Unchanged t u 11 14 → u 11 = base+slot*2048 →
      (execute rv code (n-7) 71 u).reaches rest finish := by
    intro u saved ptr
    exact next _ u (by omega) ((initial.then kept (by decide)).then saved (by decide))
      ((saved 18 (by decide)).trans address)
      ((saved 10 (by decide)).trans ((kept 10 (by decide)).trans cursor))
      ((saved 20 (by decide)).trans ((kept 20 (by decide)).trans low)) ptr
  have result := @write_slot t out i slot base (n-7) rest finish record small bound space
    address index choice after
  rw [Nat.sub_add_cancel (by omega : 7 ≤ n)] at result
  exact result

private theorem prepared (m : Alu) (s : Registers) (pos : Nat) :
    let t := loaded m s pos
    let r := destPrep m t
    Unchanged s r 10 20 ∧ t 18 = s 18 ∧ t 23 = s 23 ∧ t 10 = pos ∧
      r 18 = s 18 ∧ r 10 = pos ∧ r 20 = m.mask pos 2047 ∧
      r 11 = m.right pos 11 ∧ r 12 = m.plus (m.right pos 11) 0 := by
  refine ⟨?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  unfold destPrep loaded
  repeat first | exact .refl _ _ _ | refine Unchanged.write ?_ (by decide)

private theorem early (pos : Nat) : rv.right pos 17 = 0 ↔ pos/2048 < 64 := by
  change pos >>> 17 = 0 ↔ _
  rw [Nat.shiftRight_eq_div_pow]
  omega

private theorem selected {s : Registers} {out base start pos k : Nat} {body physical h}
    {rest : List Event} {finish : Trace → Prop}
    (ok : admit body physical = some h) (present : pos/2048*Native.page < h.size)
    (record : out+160 ≤ 2^64) (backing : start+h.tape.length ≤ 2^64)
    (space : base+pageSlot wordRead (schedule h) (pos/2048)*2048 < 2^64)
    (arg : s 18 = out) (threshold : s 23 = 3)
    (next : ∀ n t, k ≤ n → Unchanged s t 10 20 →
      t 18 = out → t 10 = pos → t 20 = pos%2048 →
      t 11 = base + pageSlot wordRead (schedule h) (pos/2048)*2048 →
      (execute rv code n 71 t).reaches rest finish) :
    (execute rv code (k+7+19) 45 (loaded rv s pos)).reaches
      (events (schedule h) out start (pos/2048) ++
        (installed out base (pos/2048) (pageSlot wordRead (schedule h) (pos/2048)) ++ rest))
      finish := by
  obtain ⟨saved, arg0, cut, cur0, arg1, cur1, low, index, initial⟩ := prepared rv s pos
  have small : pos/2048*2048 < 4000000 := Nat.lt_of_lt_of_le present (prefix_bounds ok).2.1
  have high : rv.right pos 11 = pos/2048 := Nat.shiftRight_eq_div_pow _ _
  have mask : rv.mask pos 2047 = pos%2048 := Nat.and_two_pow_sub_one_eq_mod _ 11
  have plus : rv.plus (pos/2048) 0 = pos/2048 := add_fits (by omega)
  have prep := initial.trans ((congrArg (fun j => rv.plus j 0) high).trans plus)
  have first : rv.right (loaded rv s pos 10) 17 = 0 ↔ pos/2048 < 64 := by
    rw [cur0]
    exact early pos
  let slot := pageSlot wordRead (schedule h) (pos/2048)
  have after := fun n t => @store_selected s (destPrep rv (loaded rv s pos)) t out
    base pos (pos/2048) slot k n rest finish record small (pageSlot_bound _ _) space
    saved (arg1.trans arg) cur1 (low.trans mask) (index.trans high) next
  exact @selector (loaded rv s pos) out start (pos/2048) (k+7) body physical h
    (installed out base (pos/2048) slot ++ rest) finish ok present record backing
    (arg0.trans arg) (cut.trans threshold)
    ((congrArg (fun j => rv.right j 11) cur0).trans high) first prep after

private theorem carried (m : Alu) (s : Registers) (pos ptr : Nat) :
    let r := loaded m s pos
    let t := put r 11 ptr
    Unchanged s t 10 20 ∧ r 18 = s 18 ∧ t 18 = s 18 ∧ t 10 = pos ∧
      t 20 = m.mask pos 2047 ∧ t 11 = ptr := by
  refine ⟨?_, rfl, rfl, rfl, rfl, rfl⟩
  unfold loaded
  repeat first | exact .refl _ _ _ | refine Unchanged.write ?_ (by decide)

/-- Keep the continuation abstract so the kernel can check the branch
without evaluating the instructions that follow the position load. -/
private theorem arrive_at (run : Nat → Nat → Registers → Trace)
    {s : Registers} {out ptr pos k : Nat}
    {reads writes rest : List Event} {finish : Trace → Prop}
    (record : out+160 ≤ 2^64) (small : pos < 4000000)
    (space : ptr < 2^64) (arg : s 18 = out)
    (entry : run (k+26+3) 40 s =
      .read 4 (rv.plus (s 18) 8) fun p =>
        if rv.mask p 2047 = 0 then run (k+26) 45 (loaded rv s p)
        else run (k+26) 43 (loaded rv s p))
    (interior : run (k+24+2) 43 (loaded rv s pos) =
      .read 8 (rv.plus (loaded rv s pos 18) 152) fun p =>
        run (k+24) 71 (put (loaded rv s pos) 11 p))
    (beginPage : (run (k+7+19) 45 (loaded rv s pos)).reaches
      (reads ++ (writes ++ rest)) finish)
    (next : ∀ n t, k ≤ n → Unchanged s t 10 20 →
      t 18 = out → t 10 = pos → t 20 = pos%2048 → t 11 = ptr →
      (run n 71 t).reaches rest finish) :
    (run (k+29) 40 s).reaches
      ((.read 4 (out+8) pos ::
        (if pos%2048 = 0 then reads ++ writes else [.read 8 (out+152) ptr])) ++ rest)
      finish := by
  have low : rv.mask pos 2047 = pos%2048 := Nat.and_two_pow_sub_one_eq_mod _ 11
  rw [entry, arg]
  refine ⟨rfl, add_fits (by omega), by omega, ?_⟩
  dsimp only
  rw [low]
  by_cases edge : pos%2048 = 0
  · rw [if_pos edge, if_pos edge, List.append_eq, List.append_assoc]
    exact beginPage
  · obtain ⟨kept, arg0, arg1, cursor, mask, value⟩ := carried rv s pos ptr
    rw [if_neg edge, if_neg edge, interior, arg0, arg]
    refine ⟨rfl, add_fits (by omega), space, ?_⟩
    dsimp only
    exact next (k+24) (put (loaded rv s pos) 11 ptr) (by omega)
      kept (arg1.trans arg) cursor (mask.trans low) value

/-- From word 40 to word 71 the inlined destination block emits
the same memory transcript as the separately compiled helper.
The source lookup receives the current page's base and byte offset. -/
theorem destination {s : Registers} {out base start pos k : Nat} {body physical h}
    {rest : List Event} {finish : Trace → Prop}
    (ok : admit body physical = some h) (present : pos < h.size)
    (record : out+160 ≤ 2^64) (room : base+min h.size 131072 ≤ 2^64)
    (backing : start+h.tape.length ≤ 2^64)
    (arg : s 18 = out) (threshold : s 23 = 3)
    (next : ∀ n t, k ≤ n → Unchanged s t 10 20 →
      t 18 = out → t 10 = pos → t 20 = pos%2048 →
      t 11 = base + pageSlot wordRead (schedule h) (pos/2048)*2048 →
      (execute rv code n 71 t).reaches rest finish) :
    (execute rv code (k+29) 40 s).reaches
      (RVDestination.events (schedule h) out base start pos ++ rest) finish := by
  have cap := (prefix_bounds ok).2.1
  have page : pos/2048*Native.page < h.size := by unfold Native.page; omega
  have small := Nat.lt_of_lt_of_le present cap
  have addr := RVDestination.address_bound (tape := schedule h) present room
  rw [RVDestination.address, Physical.address, ← Nat.add_assoc] at addr
  have space := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) addr
  let slot := pageSlot wordRead (schedule h) (pos/2048)
  exact @arrive_at (execute rv code) s out (base+slot*2048) pos k
    (events (schedule h) out start (pos/2048))
    (installed out base (pos/2048) slot) rest finish
    record small space arg (arrive rv s (k+26)) (carry rv (loaded rv s pos) (k+24))
    (@selected s out base start pos k body physical h rest finish
       ok page record backing space arg threshold next) next

end RegScript.RVPagedMatch

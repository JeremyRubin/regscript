import RegScript.RV.Emit.Image
import RegScript.RV.Match.Owner

namespace RegScript.RVEmitLiterals
open RV64 RVSlot Zstd
open RVPagedMatch (Unchanged pick pick_eq late enter wideRegs finishRegs add_fits owner_addr delta)
open RVDestination (installed)

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

private theorem edge_step (m : Alu) (s : Registers) (k : Nat) :
    execute m code (k+1) 47 s =
      if s 10 = 0 then execute m code k 50 s else execute m code k 48 s := by rfl

private theorem carry_step (m : Alu) (s : Registers) (k : Nat) :
    execute m code (k+2) 48 s =
      .read 8 (m.plus (s 19) 152) fun ptr => execute m code k 76 (put s 11 ptr) := by rfl

private def prep (m : Alu) (s : Registers) :=
  let i := m.right (s 12) 11
  put (put (put s 11 i) 13 (m.right (s 12) 17)) 12 (m.plus i 0)

private theorem prep_step (m : Alu) (s : Registers) (k : Nat) :
    execute m code (k+4) 50 s =
      if m.right (s 12) 17 = 0 then execute m code k 69 (prep m s)
      else execute m code k 54 (prep m s) := by rfl

private theorem enter_step (m : Alu) (s : Registers) (k : Nat) :
    execute m code (k+10) 54 s = enter m s 12 (s 19) (s 11) (s 22)
      (execute m code k 67) (execute m code k 64) := by rfl

private theorem narrow_step (m : Alu) (s : Registers) (k : Nat) :
    execute m code (k+2) 67 s =
      execute m code k 69 (finishRegs m s 12 (s 12) (s 13)) := by rfl

private theorem wide_step (m : Alu) (s : Registers) (k : Nat) :
    execute m code (k+5) 64 s =
      .read 1 (m.plus (s 14) 1) fun hi =>
        let word := m.join (m.left hi 8) (s 12)
        execute m code k 69 (finishRegs m (wideRegs m s 12 (s 12) hi) 12 word (s 13)) := by rfl

private theorem late_step (m : Alu) (s : Registers) (k : Nat) :
    execute m code (k+15) 54 s =
      late m s 12 (s 19) (s 11) (s 22) k (fun n => execute m code n 69) := by
  rw [enter_step m s (k+5), enter, late]
  simp only [narrow_step m _ (k+3), wide_step m _ k]
  rfl

private theorem pick_step (m : Alu) (s : Registers) (k : Nat) :
    execute m code (k+19) 50 s =
      pick m (prep m s) 12 (s 19) (m.right (s 12) 11) (m.right (s 12) 17) (s 22) k
        (fun n => execute m code n 69) := by
  rw [prep_step _ _ (k+15), late_step, pick]
  rfl

private theorem bind_pick (m : Alu) (s : Registers) (out i upper k : Nat)
    (next : Nat → Registers → Trace) (mem : RAM) :
    let resume : Trace × RAM → Trace × RAM := fun
      | (.tail j u, a) => (next j u).drive a
      | other => other
    (pick m s 12 out i upper 3 k next).drive mem =
      resume ((pick m s 12 out i upper 3 k Trace.tail).drive mem) := by
  unfold pick late
  split
  · rfl
  simp only [Trace.drive]
  split <;> rfl

/-- Use the shared slot proof with a temporary exit carrying the fuel and
registers. The selector only reads RAM before invoking its continuation. -/
private theorem drive_pick {s : Registers} {out i upper start k : Nat}
    {body physical h} {mem : RAM} (next : Nat → Registers → Trace)
    (ok : admit body physical = some h) (present : i*Native.page < h.size)
    (record : out+160 ≤ 2^64) (backing : start+h.tape.length ≤ 2^64)
    (initial : s 12 = i) (first : upper = 0 ↔ i < 64)
    (reads : consistent (events (schedule h) out start i) mem) :
    ∃ n t, k ≤ n ∧ Unchanged s t 12 14 ∧ t 12 = pageSlot wordRead (schedule h) i ∧
      (pick rv s 12 out i upper 3 k next).drive mem =
        (next n t).drive (applyStores (events (schedule h) out start i) mem) := by
  let exit := fun z => ∃ n t, z = Trace.tail n t ∧ k ≤ n ∧
    Unchanged s t 12 14 ∧ t 12 = pageSlot wordRead (schedule h) i
  have tag := @pick_eq s 12 out i upper start k Trace.tail [] exit body physical h
    ok present record backing initial first
    (fun n t le same slot => ⟨n, t, rfl, le, same, slot⟩)
  rw [List.append_nil] at tag
  obtain ⟨⟨n, t, endAt, le, same, slot⟩, ram⟩ := reaches_drive tag reads
  have result : (pick rv s 12 out i upper 3 k Trace.tail).drive mem =
      (.tail n t, applyStores (events (schedule h) out start i) mem) := Prod.ext endAt ram
  refine ⟨n, t, le, same, slot, ?_⟩
  rw [bind_pick, result]

private def installRegs (m : Alu) (s : Registers) (base : Nat) :=
  let offset := m.left (s 12) 1
  let r := put (put s 13 offset) 14 base
  let r := put r 13 (m.plus (s 19) offset)
  let delta := m.leftWord (s 12) 11
  put (put r 11 delta) 11 (m.plus base delta)

private theorem install_step (m : Alu) (s : Registers) (k : Nat) :
    execute m code (k+7) 69 s = .read 8 (m.plus (s 19) 0) fun base =>
      .write 2 (m.plus (m.plus (s 19) (m.left (s 12) 1)) 24) (m.half (s 11)) <|
      .write 8 (m.plus (s 19) 152) (m.plus base (m.leftWord (s 12) 11)) <|
      execute m code k 76 (installRegs m s base) := by rfl

private theorem install {s t : Registers} {out base i slot k n : Nat} {mem : RAM}
    (record : out+160 ≤ 2^64) (small : i*2048 < 4000000) (bound : slot < 64)
    (space : base+slot*2048 < 2^64)
    (arg : t 19 = out) (page : t 11 = i) (choice : t 12 = slot)
    (kept : Unchanged s t 11 14) (fuel : k+7 ≤ n)
    (reads : consistent (installed out base i slot) mem) :
    ∃ j u, k ≤ j ∧ Unchanged s u 11 14 ∧ u 11 = base+slot*2048 ∧
      (execute rv code n 69 t).drive mem =
        (execute rv code j 76 u).drive (applyStores (installed out base i slot) mem) := by
  have step := install_step rv t (n-7)
  rw [Nat.sub_add_cancel (by omega : 7 ≤ n)] at step
  have buffer : readLE mem 8 out = base := reads.1
  have atBase : rv.plus out 0 = out := add_fits (by omega)
  have current : rv.plus out 152 = out+152 := add_fits (by omega)
  have narrow : rv.half i = i := Nat.mod_eq_of_lt (by omega)
  have ptr : rv.plus base (slot*2048) = base+slot*2048 := add_fits space
  refine ⟨n-7, installRegs rv t base, by omega, ?_, ?_, ?_⟩
  · unfold installRegs
    repeat first | exact kept | refine Unchanged.write ?_ (by decide)
  · change rv.plus base (rv.leftWord (t 12) 11) = _
    rw [choice, delta bound, ptr]
  · rw [step, arg, choice, page, owner_addr record bound, delta bound,
      atBase, current, narrow, Trace.drive, buffer, ptr, Trace.drive, Trace.drive]
    rfl

private theorem selected {s : Registers} {out base start pos k : Nat} {body physical h}
    {mem : RAM}
    (ok : admit body physical = some h) (present : pos/2048*Native.page < h.size)
    (record : out+160 ≤ 2^64) (backing : start+h.tape.length ≤ 2^64)
    (space : base+pageSlot wordRead (schedule h) (pos/2048)*2048 < 2^64)
    (arg : s 19 = out) (threshold : s 22 = 3) (cursor : s 12 = pos)
    (reads : consistent
      (events (schedule h) out start (pos/2048) ++
        installed out base (pos/2048) (pageSlot wordRead (schedule h) (pos/2048))) mem) :
    let slot := pageSlot wordRead (schedule h) (pos/2048)
    ∃ j u, k ≤ j ∧ Unchanged s u 11 14 ∧ u 11 = base+slot*2048 ∧
      (execute rv code (k+7+19) 50 s).drive mem =
        (execute rv code j 76 u).drive (applyStores
          (events (schedule h) out start (pos/2048) ++ installed out base (pos/2048) slot) mem) := by
  have small : pos/2048*2048 < 4000000 := Nat.lt_of_lt_of_le present (prefix_bounds ok).2.1
  have hi : rv.right pos 11 = pos/2048 := Nat.shiftRight_eq_div_pow _ _
  have first : rv.right pos 17 = 0 ↔ pos/2048 < 64 := by
    change pos >>> 17 = 0 ↔ _
    rw [Nat.shiftRight_eq_div_pow]
    omega
  have initial : prep rv s 12 = pos/2048 := by
    change rv.plus (rv.right (s 12) 11) 0 = _
    rw [cursor, hi]
    exact add_fits (by omega)
  have page : prep rv s 11 = pos/2048 := by
    change rv.right (s 12) 11 = _
    rw [cursor, hi]
  have saved : Unchanged s (prep rv s) 11 14 := by
    unfold prep
    repeat first | exact .refl _ _ _ | refine Unchanged.write ?_ (by decide)
  obtain ⟨lookup, writes⟩ := (consistent_append _ _ _).mp reads
  obtain ⟨n, t, fuel, kept, choice, run⟩ := drive_pick (k := k+7) (fun j => execute rv code j 69)
    ok present record backing initial first lookup
  have same := saved.then kept (by decide)
  intro slot
  rw [pick_step rv s (k+7), arg, threshold, cursor, hi, run, stores_append]
  exact install record small (pageSlot_bound _ _) space ((same 19 (by decide)).trans arg)
    ((kept 11 (by decide)).trans page) choice same fuel writes

/-- The prefix already read the position. At a page boundary words 47–75
install its owner and base. Otherwise they reload the current page base. -/
theorem destination {s : Registers} {out base start pos k : Nat} {body physical h}
    {mem : RAM}
    (ok : admit body physical = some h) (present : pos < h.size)
    (record : out+160 ≤ 2^64) (room : base+min h.size 131072 ≤ 2^64)
    (backing : start+h.tape.length ≤ 2^64)
    (arg : s 19 = out) (threshold : s 22 = 3) (low : s 10 = pos%2048) (cursor : s 12 = pos)
    (reads : consistent (RVDestination.events (schedule h) out base start pos).tail mem) :
    ∃ j t, k ≤ j ∧ Unchanged s t 11 14 ∧
      t 11 = base+pageSlot wordRead (schedule h) (pos/2048)*2048 ∧
      (execute rv code (k+27) 47 s).drive mem =
        (execute rv code j 76 t).drive
          (applyStores (RVDestination.events (schedule h) out base start pos).tail mem) := by
  have page : pos/2048*Native.page < h.size := by unfold Native.page; omega
  have addr := RVDestination.address_bound (tape := schedule h) present room
  rw [RVDestination.address, Physical.address, ← Nat.add_assoc] at addr
  have space := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) addr
  rw [edge_step rv s (k+26), low]
  simp only [RVDestination.events, List.tail_cons] at reads ⊢
  by_cases edge : pos%2048 = 0
  · rw [if_pos edge, if_pos edge]
    rw [if_pos edge] at reads
    exact selected ok page record backing space arg threshold cursor reads
  · rw [if_neg edge, if_neg edge, carry_step rv s (k+24), arg]
    rw [if_neg edge] at reads
    let ptr := base+pageSlot wordRead (schedule h) (pos/2048)*2048
    have current : readLE mem 8 (out+152) = ptr := reads.1
    have atPtr : rv.plus out 152 = out+152 := add_fits (by omega)
    rw [atPtr, Trace.drive, current]
    exact ⟨k+24, put s 11 ptr, by omega, (Unchanged.refl _ _ _).write (by decide), rfl, rfl⟩

end RegScript.RVEmitLiterals

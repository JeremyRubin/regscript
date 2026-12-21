import RegScript.RV.Match.Frame

namespace RegScript.RVPagedMatch
open RV64 RV64.FullFrame RVSlot Zstd
open RVDestination (ownerPtr installed)

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def loaded (m : Alu) (s : Registers) (pos : Nat) :=
  put (put s 10 pos) 20 (m.mask pos 2047)

theorem arrive (m : Alu) (s : Registers) (k : Nat) :
    execute m code (k+3) 40 s =
      .read 4 (m.plus (s 18) 8) fun pos =>
        if m.mask pos 2047 = 0 then execute m code k 45 (loaded m s pos)
        else execute m code k 43 (loaded m s pos) := by rfl

theorem carry (m : Alu) (s : Registers) (k : Nat) :
    execute m code (k+2) 43 s = .read 8 (m.plus (s 18) 152) fun p =>
      execute m code k 71 (put s 11 p) := by rfl

private def installRegs (m : Alu) (s : Registers) (base : Nat) :=
  let r := put (put s 13 (m.left (s 12) 1)) 14 base
  let r := put r 13 (m.plus (s 18) (m.left (s 12) 1))
  let delta := m.leftWord (s 12) 11
  put (put r 11 delta) 11 (m.plus base delta)

private theorem install (m : Alu) (s : Registers) (k : Nat) :
    execute m code (k+7) 64 s = .read 8 (m.plus (s 18) 0) fun base =>
      .write 2 (m.plus (m.plus (s 18) (m.left (s 12) 1)) 24) (m.half (s 11)) <|
      .write 8 (m.plus (s 18) 152) (m.plus base (m.leftWord (s 12) 11)) <|
      execute m code k 71 (installRegs m s base) := by rfl

theorem twice {slot : Nat} (bound : slot < 64) : rv.left slot 1 = 2*slot := by
  change slli _ _ = _
  rw [slli, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
  omega

theorem delta {slot : Nat} (bound : slot < 64) :
    rv.leftWord slot 11 = slot*2048 := by
  have tiny := Nat.mul_lt_mul_of_pos_right bound (by decide : 0 < 2^11)
  change sllw _ _ = _
  rw [sllw, slli, show 11 % 32 = 11 by decide, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (Nat.lt_trans tiny (by decide : 64 * 2^11 < 2^64)),
    Nat.mod_eq_of_lt (Nat.lt_trans tiny (by decide : 64 * 2^11 < 2^32)), sx,
    if_pos (Nat.lt_trans tiny (by decide : 64 * 2^11 < 2^(32-1)))]

theorem owner_addr {out slot : Nat} (record : out+160 ≤ 2^64) (bound : slot < 64) :
    rv.plus (rv.plus out (rv.left slot 1)) 24 = ownerPtr out slot := by
  rw [twice bound]
  change add (add _ _) 24 = _
  rw [add_fits (by omega : out+2*slot < 2^64), add_fits (by omega), ownerPtr]
  omega

theorem write_slot {s : Registers} {out i slot base k : Nat}
    {rest : List Event} {finish : Trace → Prop}
    (record : out+160 ≤ 2^64) (small : i*2048 < 4000000) (bound : slot < 64)
    (space : base+slot*2048 < 2^64)
    (arg : s 18 = out) (page : s 11 = i) (choice : s 12 = slot)
    (next : ∀ t, Unchanged s t 11 14 → t 11 = base+slot*2048 →
      (execute rv code k 71 t).reaches rest finish) :
    (execute rv code (k+7) 64 s).reaches (installed out base i slot ++ rest) finish := by
  rw [install, arg, choice, page, owner_addr record bound, delta bound]
  refine ⟨rfl, add_fits (by omega), by omega, rfl, rfl, Nat.mod_eq_of_lt (by omega),
    rfl, add_fits (by omega), add_fits space, ?_⟩
  apply next
  · unfold installRegs
    repeat first | exact .refl _ _ _ | refine Unchanged.write ?_ (by decide)
  · change rv.plus base (rv.leftWord (s 12) 11) = _
    rw [choice, delta bound]
    exact add_fits space

def guarded (m : Alu) (s : Registers) (held : Nat) :=
  let offset := m.left (s 14) 1
  let r := put (put (put s 15 offset) 15 (m.plus (s 18) offset)) 15 held
  let d := m.xor (s 13) held
  put (put r 16 d) 19 (m.ltU d 1)

private theorem compare_owner (m : Alu) (s : Registers) (k : Nat) :
    execute m code (k+6) 91 s =
      .read 2 (m.plus (m.plus (s 18) (m.left (s 14) 1)) 24) fun held =>
        if s 13 ≠ held then execute m code k 207 (guarded m s held)
        else execute m code k 97 (guarded m s held) := by rfl

private theorem eq_bit (a b : Nat) :
    rv.ltU (rv.xor a b) 1 = if a = b then 1 else 0 := by
  change sltu (a ^^^ b) 1 = _
  by_cases eq : a = b
  · simp [sltu, eq]
  have ne : a ^^^ b ≠ 0 := fun h => eq (by
    have h := congrArg (fun n => a ^^^ n) h
    simpa [← Nat.xor_assoc] using h.symm)
  rw [sltu, if_neg (by omega), if_neg eq]

private theorem halfword (mem : RAM) (p : Nat) : readLE mem 2 p < 65536 := by
  have lo := (mem p).toNat_lt
  have hi := (mem (p+1)).toNat_lt
  simp only [readLE]
  omega

/-- Once the source selector has returned its slot, the actual halfword
load controls the error return. The owner invariant is for the state
after installing the destination. -/
theorem reject_stale (r s : Registers) (k : Nat) {out f pos dist : Nat}
    {after : RAM} {tape : ByteArray}
    (record : out+160 ≤ 2^64)
    (addr : ReturnAddress code.length (r 1)) (space : f+112 < 2^64)
    (stack : f+112 = r 2) (fits : ∀ i, r i < 2^64)
    (sp : s 2 = f) (fixed : ∀ i, i = 0 ∨ i = 3 ∨ i = 4 ∨ 31 < i → s i = r i)
    (output : s 18 = out) (src : s 13 = (pos-dist)/2048)
    (slot : s 14 = pageSlot wordRead tape ((pos-dist)/2048))
    (owners : RVDestination.Owners after out (pageSlot wordRead tape) (pos/2048+1))
    (stale : ¬available (pageSlot wordRead tape) pos dist) :
    let ptr := ownerPtr out (pageSlot wordRead tape ((pos-dist)/2048))
    (execute rv code (k+16+6) 91 s).reaches
      (.read 2 ptr (readLE after 2 ptr) :: loads r f) (Returned r 0) := by
  intro ptr
  have evicted : s 13 ≠ readLE after 2 ptr := fun eq =>
    stale ((RVDestination.check_owner dist owners).mp (eq.symm.trans src))
  rw [compare_owner rv s (k+16), output, slot, owner_addr record (pageSlot_bound _ _)]
  refine ⟨rfl, rfl, halfword after ptr, ?_⟩
  dsimp only
  rw [if_pos evicted]
  have same : Unchanged s (guarded rv s (readLE after 2 ptr)) 8 27 := by
    unfold guarded
    repeat first | exact .refl _ _ _ | refine Unchanged.write ?_ (by decide)
  have flag : guarded rv s (readLE after 2 ptr) 19 = 0 :=
    (eq_bit _ _).trans (if_neg evicted)
  refine leave_saved (k := k) addr space stack fits ((same 2 (by decide)).trans sp) ?_ flag
  intro i stable
  exact (same i (by omega)).trans (fixed i stable)

/-- The owner comparison succeeds exactly on the current source. -/
theorem accept_live {s : Registers} {k out pos dist : Nat} {after : RAM} {tape : ByteArray}
    {rest : List Event} {finish : Trace → Prop}
    (record : out+160 ≤ 2^64)
    (output : s 18 = out) (src : s 13 = (pos-dist)/2048)
    (slot : s 14 = pageSlot wordRead tape ((pos-dist)/2048))
    (owners : RVDestination.Owners after out (pageSlot wordRead tape) (pos/2048+1))
    (live : available (pageSlot wordRead tape) pos dist)
    (next : (execute rv code k 97 (guarded rv s (s 13))).reaches rest finish) :
    let ptr := ownerPtr out (pageSlot wordRead tape ((pos-dist)/2048))
    (execute rv code (k+6) 91 s).reaches
      (.read 2 ptr (readLE after 2 ptr) :: rest) finish := by
  intro ptr
  have held : readLE after 2 ptr = s 13 :=
    ((RVDestination.check_owner dist owners).mpr live).trans src.symm
  rw [compare_owner rv s k, output, slot, owner_addr record (pageSlot_bound _ _)]
  refine ⟨rfl, rfl, halfword after ptr, ?_⟩
  dsimp only
  rw [held, if_neg (fun ne => ne rfl)]
  exact next

end RegScript.RVPagedMatch

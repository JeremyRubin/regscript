import RegScript.RV.Match.Owner

/-! Once the owner check passes, emit_paged_match optionally records the
last use, clips the copy to both page boundaries and computes both byte
addresses before selecting a copy routine. -/
namespace RegScript.RVPagedMatch
open RV64

set_option maxRecDepth 8192

private def Fixed (s t : Registers) : Prop :=
  ∀ i, i ∉ [8,10,12,13,15,20,21] → t i = s i

private theorem Fixed.refl (s : Registers) : Fixed s s := fun _ _ => rfl

private theorem Fixed.write {s t : Registers} {d v : Nat}
    (prev : Fixed s t) (reg : d ∈ [8,10,12,13,15,20,21]) : Fixed s (put t d v) := by
  intro i stable
  rw [put, if_neg (by intro eq; exact stable (eq ▸ reg))]
  exact prev i stable

private theorem Fixed.then {s t u : Registers} (a : Fixed s t) (b : Fixed t u) : Fixed s u :=
  fun i h => (b i h).trans (a i h)

private theorem Fixed.unchanged {s t : Registers} (h : Fixed s t) : Unchanged s t 8 21 := by
  intro i outside
  apply h
  simp
  omega

private def noteRegs (m : Alu) (s : Registers) :=
  let delta := m.left (s 13) 1
  let t := put (put s 10 (m.right (s 10) 11)) 13 delta
  put t 13 (m.plus (s 15) delta)

private theorem noteStep (m : Alu) (s : Registers) (k : Nat) :
    execute m code (k+6) 97 s =
      .read 8 (m.plus (s 18) 176) fun p =>
        let t := put s 15 p
        if p = 0 then execute m code (k+4) 103 t else
        .write 2 (m.plus (m.plus p (m.left (s 13) 1)) 0) (m.half (m.right (s 10) 11)) <|
        execute m code k 103 (noteRegs m t) := by rfl

private def dstRegs (m : Alu) (s : Registers) :=
  put (put s 10 (m.minus (s 27) (s 20))) 8 (m.plus (s 26) 0)

private theorem dstStep (m : Alu) (s : Registers) (k : Nat) :
    execute m code (k+4) 103 s =
      let room := m.minus (s 27) (s 20)
      let t := dstRegs m s
      if s 26 < room then execute m code (k+1) 107 t
      else execute m code k 107 (put t 8 (m.plus room 0)) := by rfl

private def srcRegs (m : Alu) (s : Registers) :=
  let offset := m.mask (s 12) 2047
  put (put s 10 offset) 12 (m.minus (s 27) offset)

private theorem srcStep (m : Alu) (s : Registers) (k : Nat) :
    execute m code (k+4) 107 s =
      let room := m.minus (s 27) (m.mask (s 12) 2047)
      let t := srcRegs m s
      if s 8 < room then execute m code (k+1) 111 t
      else execute m code k 111 (put t 8 (m.plus room 0)) := by rfl

private def ptrRegs (m : Alu) (s : Registers) (base : Nat) :=
  let dst := m.plus (s 11) (s 20)
  let delta := m.leftWord (s 14) 11
  let p := m.plus base (s 10)
  let t := put (put (put s 12 base) 20 dst) 21 delta
  put (put t 10 p) 21 (m.plus p delta)

private theorem ptrStep (m : Alu) (s : Registers) (k : Nat) :
    execute m code (k+5) 111 s =
      .read 8 (m.plus (s 18) 0) fun base =>
        execute m code k 116 (ptrRegs m s base) := by rfl

/-- Exact memory traffic after the owner check and before the copy.
A null last-use pointer omits the two-byte store. -/
def fragmentEvents (out base last pos dist : Nat) : List Event :=
  .read 8 (out+176) last ::
    ((if last = 0 then [] else [.write 2 (last + 2*((pos-dist)/2048)) (pos/2048)]) ++
      [.read 8 out base])

private theorem pageRoom {i : Nat} (inside : i < 2048) : rv.minus 2048 i = 2048-i := by
  change (2048 + 2^64 - i) % 2^64 = _
  omega

private theorem lowBits (pos : Nat) : rv.mask pos 2047 = pos%2048 :=
  Nat.and_two_pow_sub_one_eq_mod _ 11

private theorem clipDst (run : Nat → Nat → Registers → Trace) {s : Registers} {len off k : Nat}
    {rest : List Event} {finish : Trace → Prop}
    (step : run (k+4) 103 s =
      let room := rv.minus (s 27) (s 20)
      let t := dstRegs rv s
      if s 26 < room then run (k+1) 107 t
      else run k 107 (put t 8 (rv.plus room 0)))
    (fits : len < 2^64) (inside : off < 2048)
    (size : s 27 = 2048) (count : s 26 = len) (offset : s 20 = off)
    (next : ∀ n t, k ≤ n → Fixed s t → t 12 = s 12 → t 20 = off →
      t 8 = min len (2048-off) → (run n 107 t).reaches rest finish) :
    (run (k+4) 103 s).reaches rest finish := by
  have kept : Fixed s (dstRegs rv s) := by
    unfold dstRegs
    repeat first | exact .refl _ | refine Fixed.write ?_ (by decide)
  rw [step]
  dsimp only
  rw [size, offset, count, pageRoom inside]
  by_cases short : len < 2048-off
  · rw [if_pos short]
    have result : dstRegs rv s 8 = min len (2048-off) := by
      change rv.plus (s 26) 0 = _
      rw [count, Nat.min_eq_left (Nat.le_of_lt short)]
      exact add_fits fits
    exact next (k+1) _ (by omega) kept rfl offset result
  · rw [if_neg short]
    have result : rv.plus (2048-off) 0 = min len (2048-off) := by
      rw [Nat.min_eq_right (Nat.le_of_not_lt short)]
      exact add_fits (by omega)
    exact next k (put (dstRegs rv s) 8 (rv.plus (2048-off) 0)) (by omega)
      (kept.write (by decide)) rfl offset result

private theorem srcState (m : Alu) (s : Registers) :
    let t := srcRegs m s
    Fixed s t ∧ t 8 = s 8 ∧ t 20 = s 20 ∧ t 10 = m.mask (s 12) 2047 := by
  refine ⟨?_, rfl, rfl, rfl⟩
  unfold srcRegs
  repeat first | exact .refl _ | refine Fixed.write ?_ (by decide)

private theorem clipSrc (run : Nat → Nat → Registers → Trace)
    {s t : Registers} {offset count k : Nat}
    {rest : List Event} {finish : Trace → Prop}
    (step : run (k+4) 107 s =
      if count < 2048-offset then run (k+1) 111 t
      else run k 111 (put t 8 (rv.plus (2048-offset) 0)))
    (kept : Fixed s t) (length : t 8 = count) (same : t 20 = s 20) (low : t 10 = offset)
    (next : ∀ n u, k ≤ n → Fixed s u → u 20 = s 20 → u 10 = offset →
      u 8 = min count (2048-offset) → (run n 111 u).reaches rest finish) :
    (run (k+4) 107 s).reaches rest finish := by
  rw [step]
  by_cases short : count < 2048-offset
  · rw [if_pos short]
    exact next (k+1) _ (by omega) kept same low
      (length.trans (Nat.min_eq_left (Nat.le_of_lt short)).symm)
  · rw [if_neg short]
    have result : rv.plus (2048-offset) 0 = min count (2048-offset) := by
      rw [Nat.min_eq_right (Nat.le_of_not_lt short)]
      exact add_fits (by omega)
    exact next k (put t 8 (rv.plus (2048-offset) 0)) (by omega)
      (kept.write (by decide)) same low result

private theorem clipSource {s : Registers} {src count k : Nat}
    {rest : List Event} {finish : Trace → Prop}
    (size : s 27 = 2048) (length : s 8 = count) (source : s 12 = src)
    (next : ∀ n t, k ≤ n → Fixed s t → t 20 = s 20 → t 10 = src%2048 →
      t 8 = min count (2048-src%2048) → (execute rv code n 111 t).reaches rest finish) :
    (execute rv code (k+4) 107 s).reaches rest finish := by
  obtain ⟨kept, before, same, value⟩ := srcState rv s
  have masked := (congrArg (fun j => rv.mask j 2047) source).trans (lowBits src)
  have room := pageRoom (Nat.mod_lt src (by decide : 0 < 2048))
  have step := srcStep rv s k
  dsimp only at step
  rw [length, masked, size, room] at step
  exact @clipSrc (execute rv code) s (srcRegs rv s) (src%2048) count k rest finish
    step kept (before.trans length) same (value.trans masked) next

private theorem addresses {s : Registers} {out base dst srcSlot srcOff dstOff k : Nat}
    {rest : List Event} {finish : Trace → Prop}
    (record : out+184 ≤ 2^64) (bound : srcSlot < 64)
    (space : dst+dstOff < 2^64) (backed : base+srcSlot*2048+srcOff < 2^64)
    (arg : s 18 = out) (current : s 11 = dst) (slot : s 14 = srcSlot)
    (source : s 10 = srcOff) (offset : s 20 = dstOff)
    (next : ∀ t, Fixed s t → t 8 = s 8 → t 20 = dst+dstOff →
      t 21 = base+srcSlot*2048+srcOff → (execute rv code k 116 t).reaches rest finish) :
    (execute rv code (k+5) 111 s).reaches (.read 8 out base :: rest) finish := by
  have kept : Fixed s (ptrRegs rv s base) := by
    unfold ptrRegs
    repeat first | exact .refl _ | refine Fixed.write ?_ (by decide)
  have toDst : ptrRegs rv s base 20 = dst+dstOff := by
    change rv.plus (s 11) (s 20) = _
    rw [current, offset]
    exact add_fits space
  have toSrc : ptrRegs rv s base 21 = base+srcSlot*2048+srcOff := by
    change rv.plus (rv.plus base (s 10)) (rv.leftWord (s 14) 11) = _
    rw [source, slot, delta bound]
    change add (add _ _) _ = _
    rw [add_fits (by omega : base+srcOff < 2^64), add_fits (by omega)]
    omega
  rw [ptrStep, arg]
  refine ⟨rfl, add_fits (by omega), by omega, ?_⟩
  dsimp only
  exact next _ kept rfl toDst toSrc

private theorem note (run : Nat → Nat → Registers → Trace)
    {s : Registers} {out last pos dist k : Nat}
    {rest : List Event} {finish : Trace → Prop}
    (step : run (k+6) 97 s =
      .read 8 (rv.plus (s 18) 176) fun p =>
        let t := put s 15 p
        if p = 0 then run (k+4) 103 t else
        .write 2 (rv.plus (rv.plus p (rv.left (s 13) 1)) 0) (rv.half (rv.right (s 10) 11)) <|
        run k 103 (noteRegs rv t))
    (record : out+184 ≤ 2^64) (small : pos < 4000000)
    (table : last + 2*((pos-dist)/2048) + 2 ≤ 2^64)
    (arg : s 18 = out) (cursor : s 10 = pos) (page : s 13 = (pos-dist)/2048)
    (next : ∀ n t, k ≤ n → Fixed s t → t 12 = s 12 → t 20 = s 20 →
      (run n 103 t).reaches rest finish) :
    (run (k+6) 97 s).reaches (.read 8 (out+176) last ::
      ((if last = 0 then [] else [.write 2 (last + 2*((pos-dist)/2048)) (pos/2048)]) ++ rest))
      finish := by
  rw [step, arg]
  refine ⟨rfl, add_fits (by omega), by omega, ?_⟩
  dsimp only
  by_cases disabled : last = 0
  · rw [if_pos disabled, if_pos disabled]
    exact next (k+4) (put s 15 last) (by omega) ((Fixed.refl s).write (by decide)) rfl rfl
  · rw [if_neg disabled, if_neg disabled]
    have addr : rv.plus (rv.plus last (rv.left (s 13) 1)) 0 =
        last + 2*((pos-dist)/2048) := by
      rw [page]
      change add (add last (slli _ 1)) 0 = _
      rw [slli, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
      rw [add_fits (by omega : last+(pos-dist)/2048*2 < 2^64), add_fits (by omega)]
      omega
    have index : rv.half (rv.right (s 10) 11) = pos/2048 := by
      rw [cursor, show rv.right pos 11 = pos/2048 from Nat.shiftRight_eq_div_pow _ _]
      exact Nat.mod_eq_of_lt (by omega)
    have kept : Fixed s (noteRegs rv (put s 15 last)) := by
      unfold noteRegs
      repeat first | exact .refl _ | refine Fixed.write ?_ (by decide)
    exact ⟨rfl, addr, index, next k _ (by omega) kept rfl rfl⟩

/-- Words 97 through 115 compute the logical piece length and the physical
copy operands. The selected byte addresses must fit, and the optional
last-use field must have room for one unsigned halfword. -/
theorem fragment {s : Registers} {out base last pos dist len dstSlot srcSlot k : Nat}
    {rest : List Event} {finish : Trace → Prop}
    (record : out+184 ≤ 2^64) (small : pos < 4000000) (fits : len < 2^64)
    (table : last + 2*((pos-dist)/2048) + 2 ≤ 2^64) (bound : srcSlot < 64)
    (space : base+dstSlot*2048+pos%2048 < 2^64)
    (backed : base+srcSlot*2048+(pos-dist)%2048 < 2^64)
    (cursor : s 10 = pos) (current : s 11 = base+dstSlot*2048)
    (source : s 12 = pos-dist) (page : s 13 = (pos-dist)/2048)
    (slot : s 14 = srcSlot) (output : s 18 = out) (low : s 20 = pos%2048)
    (length : s 26 = len) (size : s 27 = 2048)
    (next : ∀ n t, k ≤ n → Unchanged s t 8 21 →
      t 8 = ZstdMatch.pieceLength pos dist len →
      t 20 = base+dstSlot*2048+pos%2048 → t 21 = base+srcSlot*2048+(pos-dist)%2048 →
      t 9 = s 9 → t 18 = out → t 19 = s 19 →
      (execute rv code n 116 t).reaches rest finish) :
    (execute rv code (k+19) 97 s).reaches (fragmentEvents out base last pos dist ++ rest)
      finish := by
  let tail := Event.read 8 out base :: rest
  unfold fragmentEvents
  rw [List.cons_append, List.append_assoc, List.singleton_append]
  refine @note (execute rv code) s out last pos dist (k+13) tail finish
    (noteStep rv s (k+13)) record small table output cursor page ?_
  intro n r enough saved value off
  obtain ⟨j, rfl⟩ : ∃ j, n = j+4 := ⟨n-4, by omega⟩
  refine @clipDst (execute rv code) r len (pos%2048) j tail finish
    (dstStep rv r j) fits (Nat.mod_lt _ (by decide)) ((saved 27 (by decide)).trans size)
    ((saved 26 (by decide)).trans length) (off.trans low) ?_
  intro m t spare kept src offset count
  obtain ⟨i, rfl⟩ : ∃ i, m = i+4 := ⟨m-4, by omega⟩
  have fixed := saved.then kept
  refine @clipSource t (pos-dist) (min len (2048-pos%2048)) i tail finish
    ((fixed 27 (by decide)).trans size)
    count (src.trans (value.trans source)) ?_
  intro q u room same localOff start clipped
  obtain ⟨p, rfl⟩ : ∃ p, q = p+5 := ⟨q-5, by omega⟩
  have live := fixed.then same
  refine @addresses u out base (base+dstSlot*2048) srcSlot ((pos-dist)%2048) (pos%2048)
    p rest finish record bound space backed ((live 18 (by decide)).trans output)
    ((live 11 (by decide)).trans current) ((live 14 (by decide)).trans slot) start
    (localOff.trans offset) ?_
  intro w final lenEq dst srcAddr
  have keep := live.then final
  exact next p w (by omega) keep.unchanged (lenEq.trans clipped) dst srcAddr
    (keep 9 (by decide)) ((keep 18 (by decide)).trans output) (keep 19 (by decide))

end RegScript.RVPagedMatch

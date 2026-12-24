import ZstdBlockPlain

/-! Execute all three raw and repeated length forms. A three-byte
  header loads its last byte from the RAM left by the first length
  store, so no independent load oracle is needed. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

variable {domain : Nat → Prop} {text : List Nat} {s : Cpu} {w t : Registers}
  {m : RAM} {start fuel : Nat}

private theorem mediumRegs (regs : Common w m t) (first : t 8 = byte w m) :
    let u := medium rv t (readLE m 1 (w 11+1))
    Common w m u ∧ u 8 = pairLength w m ∧ u 11 = t 11 := by
  let b := readLE m 1 (w 11+1)
  let hi := rv.left b 8
  let pair := rv.join hi (t 8)
  refine ⟨((((regs.assign 5 b (by decide)).assign 5 hi (by decide)).assign 8 pair
    (by decide)).assign 8 (rv.right pair 4) (by decide)).assign 5 _ (by decide), ?_, rfl⟩
  change rv.right (rv.join hi (t 8)) 4 = _
  rw [first]
  exact pairValue _ _

private theorem second (code : PlainCode (loadLinked text 0) start)
    (image : Link.Image text) (h : Input domain w) (room : width w m ≤ w 12)
    (wide : width w m ≠ 1) (regs : Common w m t)
    (first : t 8 = byte w m) (base : t 11 = w 11) (size : t 17 = width w m)
    (hit : Link.AtPC text domain s fuel (start+111) t (span w m)) :
    let u := medium rv t (readLE m 1 (w 11+1))
    Link.AtPC text domain s (fuel+7) (if width w m ≠ 3 then start+122 else start+118)
      u (storeLE (span w m) 4 (sp w+108) (pairLength w m)) := by
  have := h.top
  have := h.fits 2
  have := h.range
  have bounds : 1 ≤ width w m ∧ width w m ≤ 3 := plainWidth.bounds _
  obtain ⟨covered, val⟩ := h.load (span.scratch w m) 1 (by omega)
  have := pairLength.fits w m
  obtain ⟨_, count, _⟩ := mediumRegs regs first
  apply hit.then_segment image (k := 7) (by decide)
  rw [code.pair, base, show rv.plus (w 11) 1 = w 11+1 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load covered val ?_
  dsimp only
  rw [regs.stack, show rv.plus (sp w) 108 = sp w+108 from Nat.mod_eq_of_lt (by omega),
    count, show rv.low (pairLength w m) = pairLength w m from Nat.mod_eq_of_lt (by omega),
    size, show rv.plus 0 3 = 3 from rfl]
  apply Link.Reaches.store rfl
  split <;> exact Link.Reaches.tail _ _ _ _

private theorem loadThird (code : PlainCode (loadLinked text 0) start)
    (image : Link.Image text) (h : Input domain w) (room : width w m ≤ w 12)
    (wide : width w m = 3) (regs : Common w m t)
    (first : t 8 = pairLength w m) (base : t 11 = w 11)
    (hit : Link.AtPC text domain s fuel (start+118) t
      (storeLE (span w m) 4 (sp w+108) (pairLength w m))) :
    ∃ u, Common w m u ∧ u 8 = literalCount w m ∧
      Link.AtPC text domain s (fuel+4) (start+122) u (sized w m) := by
  have := h.range
  have tmp : Scratch w m (storeLE (span w m) 4 (sp w+108) (pairLength w m)) :=
    (span.scratch w m).store (by omega) (by omega) _
  obtain ⟨covered, val⟩ := h.load tmp 2 (by omega)
  let b := readLE m 1 (w 11+2)
  let hi := rv.left b 12
  let u := put (put (put t 11 b) 11 hi) 8 (rv.join hi (t 8))
  have calculated : u 8 = literalCount w m := by
    change rv.join hi (t 8) = _
    rw [first, literalCount, if_neg (by omega), if_pos wide]
    exact thirdValue w m
  have common : Common w m u := ((regs.assign 11 b (by decide)).assign 11 hi (by decide)).assign
    8 _ (by decide)
  have read : Link.AtPC text domain s (fuel+3) (start+121) u (sizeBase w m) := by
    rw [sizeBase, if_pos wide]
    apply hit.then_segment image (k := 3) (by decide)
    rw [code.third, base, show rv.plus (w 11) 2 = w 11+2 from Nat.mod_eq_of_lt (by omega)]
    exact Link.Reaches.load covered val (Link.Reaches.tail _ _ _ _)
  exact ⟨u, common, calculated, code.writeLength image h common calculated read⟩

theorem PlainCode.measure (code : PlainCode (loadLinked text 0) start)
    (entry : EntryCode (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel start w m)
    (h : Input domain w) (raw : Block.kind (byte w m) ≤ 1) (room : width w m ≤ w 12) :
    ∃ u, Common w m u ∧ u 8 = literalCount w m ∧
      Link.AtPC text domain s (fuel+44) (start+122) u (sized w m) := by
  have bounds : 1 ≤ width w m ∧ width w m ≤ 3 := plainWidth.bounds _
  obtain ⟨r, ready, begin⟩ := entry.plain image hit h (by omega) raw
  rw [← width, if_neg (Nat.not_lt_of_le room)] at begin
  obtain ⟨regs, first, base, size, jump⟩ := code.consumeHeader image h room ready begin
  by_cases narrow : width w m = 1
  · rw [if_neg (by simp [narrow])] at jump
    have step := code.short rv (consume rv r)
    rw [first, show rv.right (byte w m) 3 = literalCount w m by
      rw [literalCount, if_pos narrow]; exact Nat.shiftRight_eq_div_pow _ _] at step
    have read := jump.then_tail image (by decide) step
    have addr : span w m = sizeBase w m := by rw [sizeBase, if_neg (by omega)]
    rw [addr] at read
    have common := regs.assign 8 (literalCount w m) (by decide)
    have stored := (code.writeLength image h common rfl read).weaken 8
    rw [show 8+(fuel+27+6+2+1) = fuel+44 by omega] at stored
    exact ⟨_, common, rfl, stored⟩
  rw [if_pos narrow] at jump
  have pair := second code image h room narrow regs first base size jump
  obtain ⟨common, count, addr⟩ := mediumRegs regs first
  by_cases wide : width w m = 3
  · rw [if_neg (by simp [wide])] at pair
    exact loadThird code image h room wide common count (addr.trans base) pair
  rw [if_pos wide] at pair
  have eq : literalCount w m = pairLength w m := by rw [literalCount, if_neg narrow, if_neg wide]
  have full := pair.weaken 4
  rw [show 4+(fuel+27+6+7) = fuel+44 by omega] at full
  refine ⟨_, common, count.trans eq.symm, ?_⟩
  rw [sized, sizeBase, if_neg wide, eq]
  exact full

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block

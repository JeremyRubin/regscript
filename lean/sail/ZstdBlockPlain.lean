import ZstdBlockWidth

/-! Raw and repeated literal lengths have widths of one, two or three
  bytes. The two-byte prefix of a three-byte header is stored on the
  stack before the high byte is read. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def width (w : Registers) (m : RAM) := plainWidth (byte w m)
def pairLength (w : Registers) (m : RAM) :=
  readLE m 1 (w 11+1)*16 + byte w m/16
def literalCount (w : Registers) (m : RAM) :=
  if width w m = 1 then byte w m/8
  else if width w m = 3 then readLE m 1 (w 11+2)*4096 + pairLength w m
  else pairLength w m
def span (w : Registers) (m : RAM) :=
  storeLE (storeLE (tagMem w m) 8 (sp w+192) (w 11+width w m))
    8 (sp w+200) (w 12-width w m)
def sizeBase (w : Registers) (m : RAM) :=
  if width w m = 3 then storeLE (span w m) 4 (sp w+108) (pairLength w m)
  else span w m
def sized (w : Registers) (m : RAM) :=
  storeLE (sizeBase w m) 4 (sp w+108) (literalCount w m)

structure Common (w : Registers) (m : RAM) (t : Registers) : Prop extends Fixed w t where
  state : t 10 = w 10
  out : t 13 = w 13
  limit : t 14 = w 14
  mode : t 15 = kind (byte w m)
  data : t 16 = w 11+width w m
  len : t 12 = w 12-width w m

variable {domain : Nat → Prop} {text : List Nat} {s : Cpu} {w t : Registers}
  {m a : RAM} {start fuel pc : Nat}

theorem pairLength.fits (w : Registers) (m : RAM) : pairLength w m < 4096 := by
  have := read_fits m 1 (w 11+1)
  have := read_fits m 1 (w 11)
  unfold pairLength byte
  omega

theorem literalCount.fits (w : Registers) (m : RAM) : literalCount w m < 2^20 := by
  have := pairLength.fits w m
  have := read_fits m 1 (w 11+2)
  have := read_fits m 1 (w 11)
  unfold literalCount byte
  split <;> try split
  all_goals omega

theorem span.scratch (w : Registers) (m : RAM) : Scratch w m (span w m) :=
  ((tagMem.scratch w m).store (by omega) (by omega) _).store (by omega) (by omega) _

theorem sized.scratch (w : Registers) (m : RAM) : Scratch w m (sized w m) := by
  apply Scratch.store _ (by omega) (by omega)
  unfold sizeBase
  split
  · exact (span.scratch w m).store (by omega) (by omega) _
  exact span.scratch w m

theorem Common.assign (regs : Common w m t) (i x : Nat) (tmp : i = 5 ∨ i = 8 ∨ i = 11) :
    Common w m (put t i x) := by
  rcases tmp with rfl | rfl | rfl
  all_goals
    exact ⟨regs.toFixed.put (by decide) (by decide) _, regs.state, regs.out, regs.limit,
      regs.mode, regs.data, regs.len⟩

theorem subExact {x y : Nat} (lt : x < 2^64) (room : y ≤ x) : rv.minus x y = x-y := by
  change (x+2^64-y)%2^64 = _
  omega

private theorem pointer (h : Input domain w) (room : width w m ≤ w 12)
    (regs : Plain w t (byte w m)) : rv.plus (t 11) (t 17) = w 11+width w m := by
  rw [regs.data, show t 17 = width w m from regs.width]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.add_le_add_left room _) h.range)

private theorem remain (h : Input domain w) (room : width w m ≤ w 12)
    (regs : Plain w t (byte w m)) : rv.minus (t 12) (t 17) = w 12-width w m := by
  rw [regs.len, show t 17 = width w m from regs.width]
  exact subExact (h.fits 12) room

private theorem consumeSaved (t : Registers) : Preserved t (consume rv t) := by
  intro i q
  have other : i ≠ 5 ∧ i ≠ 12 ∧ i ≠ 16 := by simp [volatile] at q; omega
  simp only [consume, put, other, ↓reduceIte]

private theorem values (op : Alu) (t : Registers) :
    consume op t 16 = op.plus (t 11) (t 17) ∧ consume op t 12 = op.minus (t 12) (t 17) :=
  ⟨rfl, rfl⟩

private theorem consumed (h : Input domain w) (room : width w m ≤ w 12)
    (regs : Plain w t (byte w m)) : Common w m (consume rv t) :=
  ⟨regs.toFixed.keep (consumeSaved t), regs.state, regs.out, regs.limit, regs.mode,
    (values rv t).1.trans (pointer h room regs), (values rv t).2.trans (remain h room regs)⟩

theorem PlainCode.consumeHeader (code : PlainCode (loadLinked text 0) start)
    (image : Link.Image text) (h : Input domain w) (room : width w m ≤ w 12)
    (regs : Plain w t (byte w m))
    (hit : Link.AtPC text domain s fuel (start+27) t (tagMem w m)) :
    let r := consume rv t
    Common w m r ∧ r 8 = byte w m ∧ r 11 = w 11 ∧ r 17 = width w m ∧
      Link.AtPC text domain s (fuel+6) (if width w m ≠ 1 then start+111 else start+33)
        r (span w m) := by
  have := h.top
  have := h.fits 2
  have ok := consumed h room regs
  refine ⟨ok, regs.first, regs.data, regs.width, ?_⟩
  apply hit.then_segment image (k := 6) (by decide)
  rw [code.advance]
  dsimp only
  rw [regs.stack, show rv.plus (sp w) 192 = sp w+192 from Nat.mod_eq_of_lt (by omega),
    show rv.plus (sp w) 200 = sp w+200 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.store ok.data (Link.Reaches.store ok.len ?_)
  rw [show t 17 = width w m from regs.width, show rv.plus 0 1 = 1 from rfl]
  split <;> exact Link.Reaches.tail _ _ _ _

theorem pairValue (w : Registers) (m : RAM) :
    rv.right (rv.join (rv.left (readLE m 1 (w 11+1)) 8) (byte w m)) 4 = pairLength w m := by
  have fits := read_fits m 1 (w 11+1)
  have low : byte w m < 2^8 := read_fits _ 1 _
  have hi : readLE m 1 (w 11+1) <<< 8 < 2^64 := by rw [Nat.shiftLeft_eq]; omega
  change (slli _ 8 ||| byte w m) >>> 4 = _
  rw [slli, Nat.mod_eq_of_lt hi, ← Nat.shiftLeft_add_eq_or_of_lt low, Nat.shiftRight_eq_div_pow,
    Nat.shiftLeft_eq, pairLength]
  omega

theorem thirdValue (w : Registers) (m : RAM) :
    rv.join (rv.left (readLE m 1 (w 11+2)) 12) (pairLength w m) =
      readLE m 1 (w 11+2)*4096 + pairLength w m := by
  have fits := read_fits m 1 (w 11+2)
  have low : pairLength w m < 2^12 := pairLength.fits w m
  have hi : readLE m 1 (w 11+2) <<< 12 < 2^64 := by rw [Nat.shiftLeft_eq]; omega
  change slli _ 12 ||| pairLength w m = _
  rw [slli, Nat.mod_eq_of_lt hi, ← Nat.shiftLeft_add_eq_or_of_lt low, Nat.shiftLeft_eq]

theorem PlainCode.writeLength (code : PlainCode (loadLinked text 0) start)
    (image : Link.Image text) (h : Input domain w) (regs : Common w m t)
    (count : t 8 = literalCount w m)
    (hit : Link.AtPC text domain s fuel (start+121) t (sizeBase w m)) :
    Link.AtPC text domain s (fuel+1) (start+122) t (sized w m) := by
  have := h.top
  have := h.fits 2
  have := literalCount.fits w m
  apply hit.then_segment image (k := 1) (by decide)
  rw [code.length, regs.stack, count,
    show rv.plus (sp w) 108 = sp w+108 from Nat.mod_eq_of_lt (by omega),
    show rv.low (literalCount w m) = literalCount w m from Nat.mod_eq_of_lt (by omega)]
  exact Link.Reaches.store rfl (Link.Reaches.tail _ _ _ _)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block

import ZstdEmitCode

/-! The resident emitter advances Output.pos before it copies any
  literal bytes. The initial position is zero in a literal-only block
  and follows the last match for a sequence suffix. -/
namespace RegScript.RV64.SailProof.ZstdOp.Emit

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def sp (w : Registers) := w 2-112
def saved (w : Registers) (m : RAM) := applyStores (Spill.saves w (sp w) slots) m
def advancedAt (w : Registers) (m : RAM) (offset : Nat) :=
  storeLE (saved w m) 4 (w 11+8) (w 13+offset)

def advanced (w : Registers) (m : RAM) := storeLE (saved w m) 4 (w 11+8) (w 13)

structure Resident (domain : Nat → Prop) (w : Registers) (m : RAM) (dst src kind : Nat)
    (offset : Nat := 0) : Prop where
  fits : ∀ i, w i < 2^64
  space : 112 ≤ w 2
  stack : Mapped domain 112 (sp w)
  output : Mapped domain 24 (w 11)
  literals : Mapped domain 16 (w 12)
  bounds : w 11+24 ≤ 2^64 ∧ w 12+16 ≤ 2^64
  separate : w 2 ≤ w 11 ∧ w 2 ≤ w 12 ∧ (w 11+24 ≤ w 12 ∨ w 12+16 ≤ w 11)
  positive : 0 < w 13
  size : w 13+offset ≤ 131072
  plain : kind ≤ 1
  tape : readLE m 8 (w 11+16) = 0
  base : readLE m 8 (w 11) = dst
  pos : readLE m 4 (w 11+8) = offset
  mode : readLE m 4 (w 12+8) = kind
  ptr : readLE m 8 (w 12) = src
  count : readLE m 4 (w 12+12) = w 13

structure Fixed (w t : Registers) : Prop where
  stack : t 2 = sp w
  count : t 8 = w 13
  lit : t 9 = w 12
  flag : t 20 = 1
  kept : ∀ i, volatile i = false → i ≠ 2 → i ∉ slots.map Prod.fst → t i = w i

variable {domain : Nat → Prop} {text : List Nat} {s : Cpu} {w t u : Registers}
  {m : RAM} {start fuel dst src kind offset : Nat}

theorem inside : ∀ x ∈ slots, x.2+8 ≤ 112 := by decide

theorem Fixed.keep (fixed : Fixed w t) (same : Restores t u) : Fixed w u := by
  refine ⟨(same 2 (by decide) rfl).trans fixed.stack, (same 8 (by decide) rfl).trans fixed.count,
    (same 9 (by decide) rfl).trans fixed.lit, (same 20 (by decide) rfl).trans fixed.flag, ?_⟩
  intro i quiet ne free
  exact (same i (by simp [slots] at free; omega) quiet).trans (fixed.kept i quiet ne free)

theorem Fixed.temp (fixed : Fixed w t) (i x : Nat) (ok : volatile i = true) :
    Fixed w (put t i x) :=
  fixed.keep fun _ _ quiet => Preserved.put_reg _ _ _ ok _ quiet

theorem Fixed.link (fixed : Fixed w t) (x : Nat) : Fixed w (put t 1 x) :=
  fixed.keep fun _ ne _ => if_neg ne

theorem Fixed.copy (fixed : Fixed w t) (x : Nat) : Fixed w (put t 18 x) := by
  refine ⟨fixed.stack, fixed.count, fixed.lit, fixed.flag, ?_⟩
  intro i quiet ne free
  rw [put, if_neg (by simp [slots] at free; omega), fixed.kept i quiet ne free]

theorem Resident.top (h : Resident domain w m dst src kind offset) : sp w+112 = w 2 :=
  Nat.sub_add_cancel h.space

theorem Resident.keep (h : Resident domain w m dst src kind offset) (i : Nat) (hi : w 2 ≤ i) :
    saved w m i = m i := by
  have := h.top
  apply Spill.untouched_byte
  intro x mem
  have := inside x mem
  omega

theorem Resident.ptrAfter (h : Resident domain w m dst src kind offset) :
    readLE (advancedAt w m offset) 8 (w 12) = src := by
  have := h.separate
  refine Eq.trans (read_same _ _ ?_) h.ptr
  intro i lo hi
  rw [advancedAt, store_outside _ _ _ _ _ (by omega), h.keep i (by omega)]

theorem EntryCode.selectKind (code : EntryCode (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel start w m)
    (h : Resident domain w m dst src kind offset) (fits : dst+offset < 2^64) :
    ∃ t, Fixed w t ∧ t 10 = dst+offset ∧ t 11 = kind ∧
      Link.AtPC text domain s (fuel+29) (if kind = 0 then start+232 else start+223)
        t (advancedAt w m offset) := by
  have := h.top
  have := h.fits 2
  have := h.separate
  have := h.bounds
  have := h.positive
  have := h.size
  have := h.plain
  let r := put (put w 2 (sp w)) 20 1
  have first : Link.AtPC text domain s (fuel+16) (start+16) r (saved w m) := by
    have move : rv.plus (w 2) (2^64-112) = sp w := by
      change (w 2+(2^64-112)) % 2^64 = _
      omega
    apply hit.then_segment image (k := 16) (by decide)
    rw [code.enter, move]
    dsimp only
    rw [if_neg (by omega)]
    apply Link.Reaches.save (size := 112) (by omega) inside
    exact Link.Reaches.tail _ _ _ _
  let t := init rv r 0
  have second : Link.AtPC text domain s (fuel+22) (start+216) t (saved w m) := by
    apply first.then_segment image (k := 6) (by decide)
    rw [code.tape, show r 11 = w 11 from rfl,
      show rv.plus (w 11) 16 = w 11+16 from Nat.mod_eq_of_lt (by omega)]
    have tape : readLE (saved w m) 8 (w 11+16) = 0 :=
      (read_same _ _ (fun i lo hi => h.keep i (by omega))).trans h.tape
    refine Link.Reaches.load (fun i lo hi => h.output i (by omega) (by omega)) tape ?_
    dsimp only
    rw [if_pos rfl]
    exact Link.Reaches.tail _ _ _ _
  have len : t 8 = w 13 := Nat.mod_eq_of_lt (h.fits 13)
  have lit : t 9 = w 12 := Nat.mod_eq_of_lt (h.fits 12)
  have out : t 19 = w 11 := Nat.mod_eq_of_lt (h.fits 11)
  have signed : rv.signed 32 kind = kind := by change sx _ _ = _; rw [sx, if_pos (by omega)]
  let u := select rv t offset dst kind
  refine ⟨u, ⟨rfl, len, lit, rfl, ?_⟩, Nat.mod_eq_of_lt fits, signed, ?_⟩
  · intro i quiet ne free
    have other : i ≠ 8 ∧ i ≠ 9 ∧ i ≠ 10 ∧ i ≠ 11 ∧ i ≠ 12 ∧ i ≠ 13 ∧ i ≠ 18 ∧
        i ≠ 19 ∧ i ≠ 20 := by simp [slots] at free; simp [volatile] at quiet; omega
    simp only [u, select, t, init, r, put, ne, other, ↓reduceIte]
  apply second.then_segment image (k := 7) (by decide)
  rw [code.resident, out, show rv.plus (w 11) 8 = w 11+8 from Nat.mod_eq_of_lt (by omega)]
  have pos : readLE (saved w m) 4 (w 11+8) = offset :=
    (read_same _ _ (fun i lo hi => h.keep i (by omega))).trans h.pos
  refine Link.Reaches.load (fun i lo hi => h.output i (by omega) (by omega)) pos ?_
  rw [show rv.plus (w 11) 0 = w 11 from Nat.mod_eq_of_lt (h.fits 11)]
  have base : readLE (saved w m) 8 (w 11) = dst :=
    (read_same _ _ (fun i lo hi => h.keep i (by omega))).trans h.base
  refine Link.Reaches.load (fun i lo hi => h.output i lo (by omega)) base ?_
  rw [lit, show rv.plus (w 12) 8 = w 12+8 from Nat.mod_eq_of_lt (by omega)]
  have mode : readLE (saved w m) 4 (w 12+8) = kind :=
    (read_same _ _ (fun i lo hi => h.keep i (by omega))).trans h.mode
  refine Link.Reaches.load (fun i lo hi => h.literals i (by omega) (by omega)) mode ?_
  dsimp only
  rw [signed, len, show rv.plus offset (w 13) = w 13+offset by
    exact (Nat.mod_eq_of_lt (by omega : offset+w 13 < 2^64)).trans (Nat.add_comm _ _),
    show rv.low (w 13+offset) = w 13+offset from Nat.mod_eq_of_lt (by omega)]
  apply Link.Reaches.store rfl
  split <;> exact Link.Reaches.tail _ _ _ _

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Emit

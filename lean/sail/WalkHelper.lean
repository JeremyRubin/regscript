import WalkSpecial

/-! Stack discipline for field readers called by rs_walk_step. Helpers
  can write locals below their spills and outputs in the outer scratch area. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

structure Helper where
  size : Nat
  low : Nat
  regs : List (Nat × Nat)
  room : size ≤ 176
  bounds : ∀ x ∈ regs, low ≤ x.2 ∧ x.2+8 ≤ size
  order : regs.Pairwise (fun x y => y.2+8 ≤ x.2)
  ra : 1 ∈ regs.map Prod.fst
  sp : 2 ∉ regs.map Prod.fst
  out : 10 ∉ regs.map Prod.fst

def Helper.bottom (l : Helper) (v : Registers) := base v-l.size

def Helper.saved (l : Helper) (v u : Registers) (a : RAM) :=
  applyStores (Spill.saves u (l.bottom v) l.regs) a

def Helper.local (l : Helper) (v : Registers) (dst k : Nat) :=
  l.bottom v ≤ dst ∧ dst+k ≤ base v+56 ∧
    (dst+k ≤ l.bottom v+l.low ∨ base v ≤ dst)

structure Nested (l : Helper) (domain : Nat → Prop) (v : Registers) (pc : Nat)
    (u : Registers) (m : RAM) (w : Registers) (a : RAM) : Prop where
  outer : Frame domain v pc u a
  same : Outside v a m
  sp : w 2 = l.bottom v
  fixed : ∀ i, volatile i = false → i ≠ 2 → i ∉ l.regs.map Prod.fst → w i = u i
  saved : ∀ x ∈ l.regs, readLE a 8 (l.bottom v+x.2) = u x.1

variable {l : Helper} {domain : Nat → Prop} {v u w t : Registers} {pc p len dst k fuel : Nat}
  {m a c : RAM} {s : Cpu} {text : List Nat} {bs : List UInt8}

theorem Helper.top (l : Helper) (h : Caller domain v pc p len) :
    l.bottom v+l.size = base v := by
  have := l.room
  have := h.top
  have := h.room
  exact Nat.sub_add_cancel (by omega)

theorem Helper.below (l : Helper) (h : Caller domain v pc p len) :
    v 2-4016 ≤ l.bottom v := by
  have := l.top h
  have := l.room
  have := h.top
  omega

theorem Helper.away (l : Helper) (u : Registers) (a : RAM) (h : Caller domain v pc p len) (i : Nat)
    (other : i < l.bottom v ∨ base v ≤ i) : l.saved v u a i = a i := by
  apply Spill.untouched_byte
  intro x mem
  have := (l.bounds x mem).2
  have := l.top h
  omega

theorem Helper.enter (l : Helper) (frame : Frame domain v pc u a) (h : Caller domain v pc p len)
    (fits : ∀ i, u i < 2^64) (same : Outside v a m) (input : OperandReader (v 12) p len a bs) :
    Nested l domain v pc u m (put u 2 (l.bottom v)) (l.saved v u a) ∧
    OperandReader (v 12) p len (l.saved v u a) bs := by
  have := h.top
  have := l.below h
  have := h.reader
  have := h.bytes
  have := frame.sp
  refine ⟨⟨frame.keep (Restores.refl _) ?_, ?_, rfl, ?_, ?_⟩, ?_⟩
  · exact fun i lo _ => l.away u a h i (by omega)
  · exact fun i stack cursor => (l.away u a h i (by omega)).trans (same i stack cursor)
  · exact fun _ _ ne _ => if_neg ne
  · exact Link.saved_words fits (fun x mem => (l.bounds x mem).2) l.order
  · exact input.keep fun i region => l.away u a h i (by omega)

theorem Nested.write (n : Nested l domain v pc u m w a) (i x : Nat)
    (ok : volatile i = true ∨ i ∈ l.regs.map Prod.fst) :
    Nested l domain v pc u m (put w i x) a := by
  have ne : 2 ≠ i := by
    rintro rfl
    exact ok.elim (by decide) l.sp
  refine ⟨n.outer, n.same, by rw [put, if_neg ne, n.sp], ?_, n.saved⟩
  intro j quiet other free
  rw [put, if_neg (by rintro rfl; simp [quiet,free] at ok)]
  exact n.fixed j quiet other free

theorem Nested.resume (n : Nested l domain v pc u m w a) (abi : Preserved w t) :
    Nested l domain v pc u m t a :=
  ⟨n.outer, n.same, (abi 2 rfl).trans n.sp,
    fun i q o f => (abi i q).trans (n.fixed i q o f), n.saved⟩

theorem Nested.finish {exit ret : Nat} (n : Nested l domain v pc u m w a)
    (h : Caller domain v pc p len) (image : Link.Image text)
    (pop : Link.Epilogue (loadLinked text 0) exit l.size l.regs)
    (hit : Link.AtPC text domain s fuel exit w a) (link : u 1 = address ret) :
    ∃ cost t, Preserved u t ∧ Frame domain v pc t a ∧ t 10 = w 10 ∧
      Link.AtPC text domain s cost ret t a := by
  have := h.top
  have := h.room
  have := h.fits 2
  have := n.outer.sp
  have := l.below h
  have := l.top h
  obtain ⟨t, abi, status, back⟩ := pop.run image hit
    (by rw [n.sp, l.top h, n.outer.sp]) (by omega) link l.ra l.sp l.out n.fixed (by
      intro x mem
      rw [n.sp]
      have bound := (l.bounds x mem).2
      exact ⟨bound, fun i lo hi => h.stack i (by omega) (by omega), n.saved x mem⟩)
  exact ⟨_, t, abi, n.outer.keep (fun i _ q => abi i q) (fun _ _ _ => rfl), status, back⟩

theorem Helper.outer (l : Helper) (h : Caller domain v pc p len) (small : dst+k ≤ 56) :
    l.local v (base v+dst) k := by
  have := l.top h
  exact ⟨by omega, by omega, .inr (by omega)⟩

theorem Helper.inner (l : Helper) (h : Caller domain v pc p len)
    (low : dst+k ≤ l.low) (small : l.low ≤ l.size) :
    l.local v (l.bottom v+dst) k := by
  have := l.top h
  exact ⟨by omega, by omega, .inl (by omega)⟩

theorem Nested.store (n : Nested l domain v pc u m w a) (h : Caller domain v pc p len)
    (area : l.local v dst k) (value : Nat) :
    Nested l domain v pc u m w (storeLE a k dst value) := by
  have := l.below h
  have := l.top h
  have := h.top
  have := n.outer.sp
  unfold Helper.local at area
  refine ⟨n.outer.keep (Restores.refl _) ?_, ?_, n.sp, n.fixed, ?_⟩
  · exact fun i lo hi => store_outside _ _ _ _ _ (by omega)
  · exact fun i stack cursor => (store_outside _ _ _ _ _ (by omega)).trans (n.same i stack cursor)
  intro x mem
  have := l.bounds x mem
  rw [read_disjoint _ _ _ _ _ _ (by omega)]
  exact n.saved x mem

theorem Nested.advance (n : Nested l domain v pc u m w a) (h : Caller domain v pc p len) :
    Nested l domain v pc u m w (OperandReader.advance (v 12) len bs k a) := by
  have := l.below h
  have := l.top h
  have := h.top
  have := h.reader
  refine ⟨n.outer.advance h (fun _ _ => rfl), n.same.advance, n.sp, n.fixed, ?_⟩
  intro x mem
  have := l.bounds x mem
  rw [OperandReader.advance, read_disjoint _ _ _ _ _ _ (by omega)]
  exact n.saved x mem

theorem Nested.byte {reader next : Nat} (n : Nested l domain v pc u m w a)
    (leaf : Link.Leaf text reader rsByteBytes)
    (call : Link.AtPC text domain s fuel reader w a) (link : w 1 = address next)
    (rd : w 10 = v 12) (out : w 11 = dst) (area : l.local v dst 1)
    (h : Caller domain v pc p len) (input : OperandReader (v 12) p len a bs) :
    let z := operandByteRAM (v 12) dst len bs a
    ∃ t, Preserved w t ∧ Nested l domain v pc u m t z ∧
      t 10 = (if bs.head?.isSome then 1 else 0) ∧
      Link.AtPC text domain s (fuel+12) next t z ∧ OperandReader (v 12) p len z bs.tail := by
  obtain ⟨_, steps, entry, memory⟩ := call
  have := h.top
  have := h.fits 2
  have := h.reader
  have := h.bytes
  have := l.below h
  have bounds := area.1
  have upper := area.2.1
  have header : Mapped domain 24 (w 10) := rd.symm ▸ h.header
  have r : OperandReader (w 10) p len a bs := rd.symm ▸ input
  obtain ⟨t, abi, status, done, more, ready⟩ := verifier_byte leaf entry memory link header
    (fun _ => h.program) r (by omega)
  rw [rd, out] at ready
  refine ⟨t, abi, ?_, status, ⟨done, steps.append more, ready⟩, ?_⟩
  · cases bs with
    | nil => exact n.resume abi
    | cons b tail =>
      exact ((n.resume abi).advance (bs := b::tail) (k := 1) h).store h area b.toNat
  cases bs with
  | nil => exact input
  | cons b tail => exact input.byte _ (by omega) (by omega)

def Helper.prologue (l : Helper) (code : List Insn) (site : Nat) :=
  ∀ op u, runSegment code op (l.regs.length+1) site u =
    let sp := op.plus (u 2) (2^64-l.size)
    Spill.save op u sp (.tail (address (site+(l.regs.length+1))) (put u 2 sp)) l.regs

theorem Helper.push {site : Nat} (l : Helper) (layout : l.prologue (loadLinked text 0) site)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel site u a)
    (frame : Frame domain v pc u a) (h : Caller domain v pc p len)
    (same : Outside v a m) (input : OperandReader (v 12) p len a bs) :
    let z := l.saved v u a
    let t := put u 2 (l.bottom v)
    Nested l domain v pc u m t z ∧ OperandReader (v 12) p len z bs ∧
      Link.AtPC text domain s (fuel+(l.regs.length+1)) (site+(l.regs.length+1)) t z := by
  have first := hit
  obtain ⟨_, _, ready, _⟩ := first
  have init := l.enter frame h (frame.nested_fits h.fits (Restores.refl _) ready) same input
  have := l.top h
  have := l.room
  have := h.top
  have := h.fits 2
  have sp : rv.plus (u 2) (2^64-l.size) = l.bottom v := by
    rw [frame.sp]
    change (base v+(2^64-l.size)) % 2^64 = l.bottom v
    omega
  refine ⟨init.1, init.2, ?_⟩
  apply hit.then_segment image (by omega)
  rw [layout rv u]
  dsimp only
  rw [sp]
  exact Link.Reaches.save (size := l.size) (by omega) (fun x mem => (l.bounds x mem).2)
    (Link.Reaches.tail _ _ _ _)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch

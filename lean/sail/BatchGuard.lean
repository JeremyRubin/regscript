import BatchReturn

/-! Starting at rs_batch_visit, save the caller before testing the RESTORE
guard. A definition short-circuits the call-count load. Neither rejected
case reads a routine ID. -/
namespace RegScript.RV64.SailProof.Batch

open BatchId

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

def header (a : Alu) (r : Registers) (f d : Nat) :=
  let t := put (put (put (put r 2 f) 20 (a.plus (r 14) 0)) 19 (a.plus (r 13) 0))
    9 (a.plus (r 10) 0)
  put (put (put t 24 d) 10 (a.plus 0 94)) 8 (a.plus (r 11) 0)

structure Guard (code : List Insn) (l : Site) : Prop where
  start : ∀ a r, runSegment code a 21 (l.start-36) r =
    let f := a.plus (r 2) (2^64-176)
    Spill.save a r f (.read 8 (a.plus (r 10) 344) fun d =>
      let s := header a r f d
      if r 12 = a.plus 0 94 then .tail (address (l.reject-4)) s
      else .tail (address (l.start-15)) s) slots
  definition : ∀ a r, runSegment code a 2 (l.reject-4) r =
    .read 1 (a.plus (r 8) 468) fun b =>
      if b ≠ 0 then .tail (address l.reject) (put r 10 b)
      else .tail (address (l.reject-2)) (put r 10 b)
  depth : ∀ a r, runSegment code a 2 (l.reject-2) r =
    .read 4 (a.plus (r 24) 1848) fun n =>
      let x := a.signed 32 n
      if x = 0 then .tail (address (l.start-15)) (put r 10 x)
      else .tail (address l.reject) (put r 10 x)

def base (v : Registers) := v 2 - 176
def saved (v : Registers) (m : RAM) :=
  applyStores (Spill.saves v (base v) slots) m

def pushed (v : Registers) (d : Nat) := header rv v (base v) d

structure Call (domain : Nat → Prop) (v : Registers) (m : RAM) (d pc : Nat) : Prop where
  fits : ∀ i, v i < 2^64
  room : 176 ≤ v 2
  link : v 1 = address pc
  stack : Mapped domain 176 (base v)
  machine : v 10+352 ≤ 2^64
  field : Mapped domain 8 (v 10+344)
  separate : v 10+352 ≤ base v ∨ v 2 ≤ v 10+344
  deques : readLE m 8 (v 10+344) = d

variable {v : Registers} {d pc : Nat} {domain : Nat → Prop} {m : RAM}
  {text : List Nat} {s : Cpu} {l : Site}

theorem Call.top (h : Call domain v m d pc) : base v + 176 = v 2 :=
  Nat.sub_add_cancel h.room

theorem spills : ∀ x ∈ slots, 72 ≤ x.2 ∧ x.2+8 ≤ 176 := by decide +kernel

theorem saved_outside (v : Registers) (m : RAM) (i : Nat)
    (away : i < base v ∨ v 2 ≤ i) (room : 176 ≤ v 2) :
    saved v m i = m i := by
  have last : base v + 176 = v 2 := Nat.sub_add_cancel room
  apply Spill.untouched_byte
  intro x mem
  have := spills x mem
  omega

theorem Call.saved_words (h : Call domain v m d pc) :
    Saved domain (pushed v d) v (saved v m) pc := by
  refine ⟨h.top, h.fits 2, h.link, ?_, ?_, ?_⟩
  · intro i fixed other notSaved
    have ne : i ≠ 8 ∧ i ≠ 9 ∧ i ≠ 19 ∧ i ≠ 20 ∧ i ≠ 24 := by
      simp only [slots, List.map, List.mem_cons, List.not_mem_nil] at notSaved
      grind
    have temp : i ≠ 10 := by rintro rfl; exact Bool.noConfusion (show true = false from fixed)
    simp only [pushed, header, put, ne, temp, other, ↓reduceIte]
  · change Mapped domain 104 (base v+72)
    exact fun i lo hi => h.stack i (by omega) (by omega)
  · have all := Spill.restore_fields (r := v) (span := 176) (fields := slots)
      (f := base v) (mem := m) (after := saved v m) h.fits
      (fun x mem => (spills x mem).2) (by decide +kernel) (fun _ _ _ => rfl)
    have reads {xs : List (Nat × Nat)} (ok : consistent (Spill.loads v (base v) xs) (saved v m))
        (x) (mem : x ∈ xs) : readLE (saved v m) 8 (base v+x.2) = v x.1 := by
      induction xs with
      | nil => simp at mem
      | cons y ys ih =>
        rcases List.mem_cons.mp mem with eq | rest
        · exact eq.symm ▸ ok.1
        exact ih ok.2 rest
    exact reads all

theorem Guard.enter (push : Guard (loadLinked text 0) l) (image : Link.Image text)
    (entry : Ready s v (ptr (l.start-36))) (ram : Covers s m domain)
    (h : Call domain v m d pc) :
    Link.AtPC text domain s 21 (if v 12 = 94 then l.reject-4 else l.start-15)
      (pushed v d) (saved v m) := by
  let events := Spill.saves v (base v) slots ++ [Event.read 8 (v 10+344) d]
  have sp : rv.plus (v 2) (2^64-176) = base v := by
    change (v 2 + (2^64-176)) % 2^64 = v 2-176
    have := h.fits 2
    have := h.room
    omega
  have field : rv.plus (v 10) 344 = v 10+344 :=
    Nat.mod_eq_of_lt (by have := h.machine; omega)
  have room : base v+176 < 2^64 := h.top.symm ▸ h.fits 2
  have fits : d < 2^64 := h.deques ▸ read_fits m 8 (v 10+344)
  have path : (runSegment (loadLinked text 0) rv 21 (l.start-36) v).reaches events
      (fun e => e = .tail (address (if v 12 = 94 then l.reject-4 else l.start-15))
        (pushed v d)) := by
    rw [push.start, sp]
    apply Spill.save_eq room (fun x mem => by have := spills x mem; omega)
    refine ⟨rfl, field, fits, ?_⟩
    dsimp only
    rw [show rv.plus 0 94 = 94 by decide]
    split <;> rfl
  have valid : consistent events m := by
    rw [consistent_append]
    refine ⟨by trivial, ?_, trivial⟩
    refine Eq.trans (read_same _ _ ?_) h.deques
    intro i lo hi
    apply Spill.untouched_byte
    intro x mem
    have := spills x mem
    have := h.separate
    have := h.top
    omega
  have backed (n p b : Nat) (mem : Event.read n p b ∈ events) : Mapped domain n p := by
    rcases List.mem_append.mp mem with old | fresh
    · obtain ⟨⟨_, _⟩, _, wrong⟩ := List.mem_map.mp old
      cases wrong
    simp only [List.mem_cons, List.not_mem_nil, or_false, Event.read.injEq] at fresh
    obtain ⟨rfl, rfl, rfl⟩ := fresh
    exact h.field
  obtain ⟨done, same⟩ := reaches_drive path valid
  rw [stores_append] at same
  exact image.segment (by decide) entry ram
    ⟨Link.Backed.of_reaches path valid backed, Prod.ext done same⟩

/-- A guard field must survive the stack stores. -/
structure GuardField (domain : Nat → Prop) (v : Registers) (n p : Nat) : Prop where
  fits : p+n ≤ 2^64
  mapped : Mapped domain n p
  apart : p+n ≤ base v ∨ v 2 ≤ p

private theorem GuardField.read {n p : Nat} (f : GuardField domain v n p)
    (h : Call domain v m d pc) : readLE (saved v m) n p = readLE m n p := by
  have := f.apart
  exact read_same _ _ fun i lo hi => saved_outside _ _ _ (by omega) h.room

def inDefinition (v : Registers) (m : RAM) := readLE m 1 (v 11+468)
def callCount (m : RAM) (d : Nat) := readLE m 4 (d+1848)

def allowed (v : Registers) (m : RAM) (d : Nat) : Prop :=
  inDefinition v m = 0 ∧ callCount m d = 0

structure GuardReads (domain : Nat → Prop) (v : Registers) (m : RAM) (d : Nat) : Prop where
  definition : GuardField domain v 1 (v 11+468)
  count : inDefinition v m = 0 → GuardField domain v 4 (d+1848)

/-- LW sign-extends the call count. The guard only observes zero. -/
private theorem signed_zero (x : Nat) : rv.signed 32 x = 0 ↔ x = 0 := by
  change sx 32 x = 0 ↔ _
  unfold sx
  split <;> omega

private theorem Guard.readDefinition {u : Registers} {a : RAM} {rd b : Nat}
    (g : Guard (loadLinked text 0) l) (image : Link.Image text)
    (start : Link.AtPC text domain s 21 (l.reject-4) u a)
    (addr : u 8 = rd) (field : GuardField domain v 1 (rd+468))
    (value : readLE a 1 (rd+468) = b) :
    Link.AtPC text domain s 23 (if b ≠ 0 then l.reject else l.reject-2) (put u 10 b) a := by
  apply start.then_segment image (k := 2) (by decide)
  have := field.fits
  rw [g.definition, addr, show rv.plus rd 468 = rd+468 from Nat.mod_eq_of_lt (by omega)]
  constructor
  · rw [Link.Backed]
    exact ⟨field.mapped, by split <;> trivial⟩
  · rw [Trace.drive, value]
    split <;> rfl

private theorem Guard.readDepth {u : Registers} {a : RAM} {count : Nat}
    (g : Guard (loadLinked text 0) l) (image : Link.Image text)
    (start : Link.AtPC text domain s 23 (l.reject-2) u a)
    (addr : u 24 = d) (field : GuardField domain v 4 (d+1848))
    (value : readLE a 4 (d+1848) = count) :
    Link.AtPC text domain s 25 (if rv.signed 32 count = 0 then l.start-15 else l.reject)
      (put u 10 (rv.signed 32 count)) a := by
  apply start.then_segment image (k := 2) (by decide)
  have := field.fits
  rw [g.depth, addr, show rv.plus d 1848 = d+1848 from Nat.mod_eq_of_lt (by omega)]
  constructor
  · rw [Link.Backed]
    exact ⟨field.mapped, by dsimp only; split <;> trivial⟩
  · rw [Trace.drive, value]
    dsimp only
    split <;> rfl

private theorem Guard.test (g : Guard (loadLinked text 0) l) (image : Link.Image text)
    (start : Link.AtPC text domain s 21 (l.reject-4) (pushed v d) (saved v m))
    (h : Call domain v m d pc) (reads : GuardReads domain v m d) :
    (allowed v m d → Link.AtPC text domain s 25 (l.start-15)
      (put (put (pushed v d) 10 0) 10 0) (saved v m)) ∧
    (¬allowed v m d → ∃ w, Stable (pushed v d) w ∧
      Link.AtPC text domain s 25 l.reject w (saved v m)) := by
  let b := inDefinition v m
  let t := put (pushed v d) 10 b
  have definition := g.readDefinition (b := b) image start (Nat.mod_eq_of_lt (h.fits 11))
    reads.definition (reads.definition.read h)
  have stable : Stable (pushed v d) t := by
    intro i fixed _ _
    have ne : i ≠ 10 := by rintro rfl; exact Bool.noConfusion (show true = false from fixed)
    exact if_neg ne
  by_cases active : b ≠ 0
  · rw [if_pos active] at definition
    exact ⟨fun ok => (active ok.1).elim, fun _ => ⟨t, stable, definition.weaken 2⟩⟩
  rw [if_neg active] at definition
  have clear : b = 0 := Classical.byContradiction active
  have field := reads.count clear
  let count := callCount m d
  let u := put t 10 (rv.signed 32 count)
  have depth := g.readDepth (count := count) image definition rfl field (field.read h)
  constructor
  · intro ok
    have z := (signed_zero count).mpr ok.2
    rw [z, clear, if_pos rfl] at depth
    exact depth
  · intro bad
    have live : rv.signed 32 count ≠ 0 := fun eq => bad ⟨clear, (signed_zero count).mp eq⟩
    rw [if_neg live] at depth
    refine ⟨u, ?_, depth⟩
    intro i fixed link status
    have ne : i ≠ 10 := by rintro rfl; exact Bool.noConfusion (show true = false from fixed)
    exact (show u i = t i from if_neg ne).trans (stable i fixed link status)

/-- RESTORE is the only header that inspects these two fields. -/
structure First (domain : Nat → Prop) (v : Registers) (m : RAM) (d pc : Nat) : Prop
    extends Call domain v m d pc where
  kind : v 12 = 0x5c ∨ v 12 = 0x5d ∨ v 12 = 0x5e
  restore : v 12 = 0x5e → GuardReads domain v m d ∧ allowed v m d

def guardSteps (v : Registers) := if v 12 = 0x5e then 4 else 0

theorem Guard.proceed (g : Guard (loadLinked text 0) l) (image : Link.Image text)
    (entry : Ready s v (ptr (l.start-36))) (ram : Covers s m domain)
    (h : First domain v m d pc) :
    ∃ u, (u = pushed v d ∨ u = put (put (pushed v d) 10 0) 10 0) ∧
      Link.AtPC text domain s (guardSteps v+21) (l.start-15) u (saved v m) := by
  have hit := g.enter image entry ram h.toCall
  unfold guardSteps
  by_cases restore : v 12 = 94
  · rw [if_pos restore] at hit ⊢
    obtain ⟨reads, ok⟩ := h.restore restore
    exact ⟨_, .inr rfl, (g.test image hit h.toCall reads).1 ok⟩
  rw [if_neg restore] at hit ⊢
  exact ⟨_, .inl rfl, hit⟩

/-- A forbidden RESTORE returns without reading an ID. The only
writes anywhere in RAM are the original thirteen spill stores. -/
theorem Guard.reject (g : Guard (loadLinked text 0) l) (image : Link.Image text)
    (layout : Layout (loadLinked text 0) l) (pop : Pop (loadLinked text 0) l)
    (entry : Ready s v (ptr (l.start-36))) (ram : Covers s m domain)
    (h : Call domain v m d pc) (restore : v 12 = 0x5e)
    (reads : GuardReads domain v m d) (bad : ¬allowed v m d) :
    ∃ w, Preserved v w ∧ w 10 = 0 ∧ Link.AtPC text domain s 42 pc w (saved v m) := by
  have hit := g.enter image entry ram h
  rw [if_pos restore] at hit
  obtain ⟨u, keep, failed⟩ := (g.test image hit h reads).2 bad
  have stop := failed.then_tail image (by decide) (layout.fail u)
  have stable : Stable (pushed v d) (put (put u 18 0) 10 0) := by
    intro i fixed link status
    have ne : i ≠ 10 := by rintro rfl; exact Bool.noConfusion (show true = false from fixed)
    simp only [put, ne, status, ↓reduceIte, keep i fixed link status]
  exact finish image pop h.saved_words stable stop

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Batch

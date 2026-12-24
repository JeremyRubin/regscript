import BatchReturn

/-! Establish the frame for the first routine ID directly from the
entry to batch_visit. RESTORE has a separate guard before that read. -/
namespace RegScript.RV64.SailProof.Batch

open BatchId CSource Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

private def header (a : Alu) (r : Registers) (f d : Nat) :=
  let t := put (put (put (put r 2 f) 20 (a.plus (r 14) 0)) 19 (a.plus (r 13) 0))
    9 (a.plus (r 10) 0)
  put (put (put t 24 d) 10 (a.plus 0 94)) 8 (a.plus (r 11) 0)

private def flags (a : Alu) (s : Registers) :=
  let t := put (put s 10 (a.plus (s 12) (2^64-94))) 11 (a.plus (s 12) (2^64-93))
  let t := put (put t 12 (a.xor (s 19) 1)) 13 (a.plus (s 19) (2^64-1))
  let t := put (put t 14 (a.plus (s 2) 32)) 15 32768
  let t := put (put t 10 (a.ltU 0 (t 10))) 21 (a.mask (t 13) (t 14))
  put t 13 (a.ltU 0 (t 11))

private def prepared (a : Alu) (t : Registers) :=
  let u := put t 23 (a.ltU (t 11) 1)
  let u := put (put u 27 (a.mask (u 23) (u 12))) 25 (a.join (t 10) (t 19))
  put u 15 (a.plus (t 15) (2^64-1))

def Push (code : List Insn) (l : Site) : Prop :=
  ∀ a r, runSegment code a 36 (l.start-36) r =
    let f := a.plus (r 2) (2^64-176)
    Spill.save a r f (.read 8 (a.plus (r 10) 352) fun d =>
      let s := header a r f d
      if r 12 = a.plus 0 94 then runSegment code a 15 (l.reject-4) s else
      let t := flags a s
      let u := prepared a t
      .write 8 (a.plus f 16) (t 13) <|
      .write 8 (a.plus f 8) (u 15) (.tail (address l.start) u)) slots

def base (v : Registers) := v 2 - 176

private def init (v : Registers) (d : Nat) :=
  flags rv (header rv v (base v) d)

private def saved (v : Registers) (m : RAM) :=
  applyStores (Spill.saves v (base v) slots) m

private def locals (v : Registers) (d : Nat) (m : RAM) :=
  let t := init v d
  storeLE (storeLE (saved v m) 8 (base v+16) (t 13)) 8 (base v+8) (prepared rv t 15)

/-- The machine supplies its deque pointer in the field at byte 352.
Only the two non-RESTORE headers reach the read unconditionally. -/
structure First (domain : Nat → Prop) (v : Registers) (m : RAM) (d pc : Nat) : Prop where
  kind : v 12 = 0x5c ∨ v 12 = 0x5d
  fits : ∀ i, v i < 2^64
  room : 176 ≤ v 2
  link : v 1 = address pc
  stack : Mapped domain 176 (base v)
  machine : v 10+360 ≤ 2^64
  field : Mapped domain 8 (v 10+352)
  separate : v 10+360 ≤ base v ∨ v 2 ≤ v 10+352
  deques : readLE m 8 (v 10+352) = d

variable {v : Registers} {d pc : Nat} {domain : Nat → Prop} {m : RAM}
  {text : List Nat} {s : Cpu} {l : Site}

private theorem top (h : First domain v m d pc) : base v + 176 = v 2 :=
  Nat.sub_add_cancel h.room

private theorem spills : ∀ x ∈ slots, 72 ≤ x.2 ∧ x.2+8 ≤ 176 := by decide +kernel

private theorem unchanged (v : Registers) (m : RAM) (d i : Nat)
    (away : i < base v ∨ v 2 ≤ i) (room : 176 ≤ v 2) :
    locals v d m i = m i := by
  have last : base v + 176 = v 2 := Nat.sub_add_cancel room
  unfold locals saved
  rw [store_outside _ _ _ _ _ (by omega), store_outside _ _ _ _ _ (by omega)]
  apply Spill.untouched_byte
  intro x mem
  have := spills x mem
  omega

private theorem enter (image : Link.Image text) (push : Push (loadLinked text 0) l)
    (entry : Ready s v (ptr (l.start-36))) (ram : Covers s m domain)
    (h : First domain v m d pc) :
    Link.AtPC text domain s 36 l.start (prepared rv (init v d)) (locals v d m) := by
  let t := init v d
  let u := prepared rv t
  let es := [Event.read 8 (v 10+352) d, .write 8 (base v+16) (t 13), .write 8 (base v+8) (u 15)]
  let events := Spill.saves v (base v) slots ++ es
  have sp : rv.plus (v 2) (2^64-176) = base v := by
    change (v 2 + (2^64-176)) % 2^64 = v 2-176
    have := h.fits 2
    have := h.room
    omega
  have field : rv.plus (v 10) 352 = v 10+352 :=
    Nat.mod_eq_of_lt (by have := h.machine; omega)
  have room : base v+176 < 2^64 := (top h).symm ▸ h.fits 2
  have skip : v 12 ≠ rv.plus 0 94 := by
    change v 12 ≠ 94
    rcases h.kind with eq | eq <;> omega
  have fits : d < 2^64 := h.deques ▸ read_fits m 8 (v 10+352)
  have path : (runSegment (loadLinked text 0) rv 36 (l.start-36) v).reaches events
      (fun e => e = .tail (address l.start) u) := by
    rw [push rv v, sp]
    apply Spill.save_eq room (fun x mem => by have := spills x mem; omega)
    refine ⟨rfl, field, fits, ?_⟩
    dsimp only
    rw [if_neg skip]
    exact ⟨rfl, Nat.mod_eq_of_lt (by omega), rfl, rfl, Nat.mod_eq_of_lt (by omega), rfl, rfl⟩
  have valid : consistent events m := by
    rw [consistent_append]
    refine ⟨by trivial, ?_, trivial⟩
    refine Eq.trans (read_same _ _ ?_) h.deques
    intro i lo hi
    apply Spill.untouched_byte
    intro x mem
    have := spills x mem
    have := h.separate
    have := top h
    omega
  have backed (n p b : Nat) (mem : Event.read n p b ∈ events) : Mapped domain n p := by
    rcases List.mem_append.mp mem with old | fresh
    · obtain ⟨⟨_, _⟩, _, wrong⟩ := List.mem_map.mp old
      cases wrong
    simp only [es, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq,
      Event.read.injEq] at fresh
    obtain ⟨rfl, rfl, rfl⟩ := fresh
    exact h.field
  obtain ⟨done, same⟩ := reaches_drive path valid
  rw [stores_append] at same
  exact image.segment (by decide) entry ram
    ⟨Link.Backed.of_reaches path valid backed, Prod.ext done same⟩

private theorem frame_ok (h : First domain v m d pc)
    (apart : v 11+24 ≤ base v ∨ v 2 ≤ v 11) :
    Frame domain (prepared rv (init v d)) v (locals v d m) pc := by
  have rd : prepared rv (init v d) 8 = v 11 := Nat.mod_eq_of_lt (h.fits 11)
  have endFrame := top h
  refine ⟨⟨endFrame, h.fits 2, h.link, ?_, ?_, ?_⟩, ?_⟩
  · intro i fixed other notSaved
    have ne : i ≠ 8 ∧ i ≠ 9 ∧ i ≠ 19 ∧ i ≠ 20 ∧ i ≠ 21 ∧ i ≠ 23 ∧ i ≠ 24 ∧
        i ≠ 25 ∧ i ≠ 27 := by
      simp only [slots, List.map, List.mem_cons, List.not_mem_nil] at notSaved
      grind
    have ne' : i ≠ 10 ∧ i ≠ 11 ∧ i ≠ 12 ∧ i ≠ 13 ∧ i ≠ 14 ∧ i ≠ 15 := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rintro rfl <;> exact Bool.noConfusion
        (show true = false from fixed)
    simp only [prepared, init, header, flags, put, ne, ne', other, ↓reduceIte]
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
    intro x mem
    have := spills x mem
    change readLE (locals v d m) 8 (base v+x.2) = _
    unfold locals
    rw [read_disjoint _ _ _ _ _ _ (by omega), read_disjoint _ _ _ _ _ _ (by omega)]
    exact reads all x mem
  · rw [rd]
    change v 11+24 ≤ base v+72 ∨ base v+176 ≤ v 11+16
    omega

/-- The fields needed by Input, expressed at the caller's ABI. -/
def fromCaller (v : Registers) (d : Nat) : Registers :=
  put (put (put (put v 2 (base v)) 8 (v 11)) 20 (v 14)) 24 d

structure Separate (v : Registers) (d p len : Nat) : Prop where
  reader : v 11+24 ≤ base v ∨ v 2 ≤ v 11
  program : p+len ≤ base v ∨ v 2 ≤ p
  count : d+1548 ≤ base v ∨ v 2 ≤ d+1544

variable {p count : Nat} {more : Bool} {memory : Bytes} {r : Reader}

private theorem slot_same (v : Registers) (d : Nat) (m : RAM) :
    locals v d m (base v+31) = m (base v+31) := by
  unfold locals saved
  rw [store_outside _ _ _ _ _ (by omega), store_outside _ _ _ _ _ (by omega)]
  exact Spill.untouched_byte _ _ _ _ fun x mem => by have := spills x mem; omega

private theorem ready_input {u : Registers} {a : RAM} (sep : Separate v d p r.len)
    (arg : Input domain (fromCaller v d) m memory r p count more)
    (rd : u 8 = v 11) (sp : u 2 = base v) (flag : u 20 = v 14) (pool : u 24 = d)
    (outside : ∀ i, (i < base v ∨ v 2 ≤ i) → a i = m i)
    (untouched : a (base v+31) = m (base v+31)) :
    Input domain u a memory r p count more := by
  refine ⟨arg.live, ?_, ?_, arg.program, ?_, ?_, ?_, flag.trans arg.flag, ?_⟩
  · rw [rd]
    apply arg.reader.keep
    intro i inside
    change (v 11 ≤ i ∧ i < v 11+24) ∨ _ at inside
    exact outside i (by have := sep.reader; have := sep.program; omega)
  · rw [rd]; exact arg.header
  · rw [sp]; exact arg.stack
  · rw [sp]; exact arg.slot
  · rw [sp, rd]; exact arg.apart
  · rw [sp, rd, pool, untouched]
    intro next b ok continuing
    obtain ⟨dir, apart⟩ := arg.directory next b ok continuing
    refine ⟨⟨dir.fits, dir.small, ?_, dir.mapped⟩, apart⟩
    refine Eq.trans (read_same _ _ ?_) dir.size
    intro i lo hi
    exact outside i (by have := sep.count; omega)

/-- The optimized scanner bypasses both the execution debit and
the RESTORE mask. Neither branch needs its source bytes mapped. -/
def ScanFlags (w : Registers) : Prop := w 27 = 0 ∧ w 25 ≠ 0

private theorem scan_flags {w : Registers}
    (keep : Stable (prepared rv (init v d)) w) (scan : v 13 = 1) : ScanFlags w := by
  have debit (a : Alu) :
      prepared a (flags a (header a v (base v) d)) 27 =
      a.mask (a.ltU (a.plus (v 12) (2^64-93)) 1) (a.xor (a.plus (v 13) 0) 1) := rfl
  have restore (a : Alu) :
      prepared a (flags a (header a v (base v) d)) 25 =
      a.join (a.ltU 0 (a.plus (v 12) (2^64-94))) (a.plus (v 13) 0) := rfl
  have nonzero (x : Nat) : rv.join x 1 ≠ 0 := by
    change x ||| 1 ≠ 0
    simp
  unfold ScanFlags
  rw [keep 27 rfl (by decide) (by decide), keep 25 rfl (by decide) (by decide), init,
    debit, restore, scan, show rv.plus 1 0 = 1 by decide,
    show rv.xor 1 1 = 0 by decide]
  exact ⟨Nat.and_zero _, nonzero _⟩

def FirstOutcome (text : List Nat) (domain : Nat → Prop) (s : Cpu) (l : Site)
    (caller : Registers) (pc d count : Nat) (a : RAM) (choice : Decision) : Prop :=
  match choice with
  | .routine id => id.toNat < count ∧ ∃ w, w 10 = id.toNat ∧ w 24 = d ∧
    (caller 13 = 1 → ScanFlags w) ∧ Link.AtPC text domain s 64 (l.start+14) w a
  | .invalid | .complete => ∃ w, Preserved caller w ∧ w 10 = result choice ∧
    Link.AtPC text domain s 79 pc w a

/-- No pre-existing spills or callee frame are assumed. The non-RESTORE
headers either reach a valid descriptor index or return to the caller. -/
def FromEntry (text : List Nat) (l : Site) : Prop :=
  ∀ {s : Cpu} {v : Registers} {m : RAM} {domain : Nat → Prop}
    {memory : Bytes} {r : Reader} {pc p d count : Nat} {more : Bool},
    Ready s v (ptr (l.start-36)) → Covers s m domain →
    First domain v m d pc → Separate v d p r.len →
    Input domain (fromCaller v d) m memory r p count more →
    ∃ a, FirstOutcome text domain s l v pc d count a (onWire more count (r.unread memory)) ∧
      readLE a 8 (v 11+16) = r.pos + min 1 (r.unread memory).length ∧
      ∀ i, (i < base v ∨ v 2 ≤ i) → (i < v 11+16 ∨ v 11+24 ≤ i) → a i = m i

theorem firstId (leaf : Link.Leaf text l.reader rsByteBytes)
    (layout : Layout (loadLinked text 0) l) (push : Push (loadLinked text 0) l)
    (pop : Pop (loadLinked text 0) l) : FromEntry text l := by
  intro s v m domain memory r pc p d count more entry ram h sep arg
  obtain ⟨_, steps, ready, covered⟩ := enter leaf.toImage push entry ram h
  obtain ⟨a, done, pos, _, _, same⟩ := dispatchId leaf layout pop ready covered
    (ready_input sep arg (Nat.mod_eq_of_lt (h.fits 11)) rfl (Nat.mod_eq_of_lt (h.fits 14))
      rfl (fun i away => unchanged v m d i away h.room) (slot_same v d m)) (frame_ok h sep.reader)
  have rd : prepared rv (init v d) 8 = v 11 := Nat.mod_eq_of_lt (h.fits 11)
  rw [rd] at pos same
  refine ⟨a, ?_, pos, ?_⟩
  · cases eq : onWire more count (r.unread memory) with
    | routine id =>
      rw [eq] at done
      obtain ⟨small, w, keep, value, t, moreSteps, final⟩ := done
      exact ⟨small, w, value, keep 24 rfl (by decide) (by decide), scan_flags keep,
        t, steps.append moreSteps, final⟩
    | invalid | complete =>
      rw [eq] at done
      obtain ⟨w, keep, value, t, moreSteps, final⟩ := done
      exact ⟨w, keep, value, t, steps.append moreSteps, final⟩
  · intro i stack cursor
    have away : i ≠ base v+31 := by have := top h; omega
    exact (same i cursor away).trans (unchanged _ _ _ _ stack h.room)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Batch

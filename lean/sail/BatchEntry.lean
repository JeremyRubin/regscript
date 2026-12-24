import BatchGuard

/-! Establish the frame for the first routine ID directly from the
entry to batch_visit. RESTORE has a separate guard before that read. -/
namespace RegScript.RV64.SailProof.Batch

open BatchId CSource Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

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

structure Push (code : List Insn) (l : Site) : Prop extends Guard code l where
  prepare : ∀ a r, runSegment code a 15 (l.start-15) r =
    let t := flags a r
    let u := prepared a t
    .write 8 (a.plus (r 2) 16) (t 13) <|
    .write 8 (a.plus (r 2) 8) (u 15) (.tail (address l.start) u)

private theorem overwrite (r : Registers) (i x y : Nat) :
    put (put r i x) i y = put r i y := by
  funext j
  by_cases eq : j = i <;> simp [put, eq]

private theorem flags_ignore (a : Alu) (s : Registers) (x : Nat) :
    flags a (put s 10 x) = flags a s := by
  unfold flags
  rw [show put s 10 x 12 = s 12 from rfl, overwrite]
  rfl

private def init (v : Registers) (d : Nat) :=
  flags rv (pushed v d)

private def locals (v : Registers) (d : Nat) (m : RAM) :=
  let t := init v d
  storeLE (storeLE (saved v m) 8 (base v+16) (t 13)) 8 (base v+8) (prepared rv t 15)

variable {v : Registers} {d pc : Nat} {domain : Nat → Prop} {m : RAM}
  {text : List Nat} {s : Cpu} {l : Site}

private theorem unchanged (v : Registers) (m : RAM) (d i : Nat)
    (away : i < base v ∨ v 2 ≤ i) (room : 176 ≤ v 2) :
    locals v d m i = m i := by
  have last : base v + 176 = v 2 := Nat.sub_add_cancel room
  unfold locals saved
  rw [store_outside _ _ _ _ _ (by omega), store_outside _ _ _ _ _ (by omega)]
  exact saved_outside _ _ _ away room

private theorem enter (image : Link.Image text) (push : Push (loadLinked text 0) l)
    (entry : Ready s v (ptr (l.start-36))) (ram : Covers s m domain)
    (h : First domain v m d pc) :
    Link.AtPC text domain s (guardSteps v+36) l.start
      (prepared rv (init v d)) (locals v d m) := by
  obtain ⟨u, regs, hit⟩ := push.toGuard.proceed image entry ram h
  have sp : u 2 = base v := by rcases regs with rfl | rfl <;> rfl
  have same : flags rv u = init v d := by
    rcases regs with rfl | rfl
    · rfl
    rw [flags_ignore, flags_ignore]
    rfl
  have room : base v+176 < 2^64 := h.top.symm ▸ h.fits 2
  apply hit.then_segment image (k := 15) (by decide)
  rw [push.prepare, same, sp, show rv.plus (base v) 16 = base v+16 from Nat.mod_eq_of_lt (by omega),
    show rv.plus (base v) 8 = base v+8 from Nat.mod_eq_of_lt (by omega)]
  exact ⟨trivial, rfl⟩

private theorem locals_safe (v : Registers) (m : RAM) (d i : Nat) (lo : base v+72 ≤ i) :
    locals v d m i = saved v m i := by
  unfold locals
  rw [store_outside _ _ _ _ _ (by omega), store_outside _ _ _ _ _ (by omega)]

private theorem kept (a : Alu) (r : Registers) (i : Nat) (fixed : volatile i = false)
    (notSaved : i ∉ slots.map Prod.fst) :
    prepared a (flags a r) i = r i := by
  have ne : i ≠ 21 ∧ i ≠ 23 ∧ i ≠ 25 ∧ i ≠ 27 := by
    simp only [slots, List.map, List.mem_cons, List.not_mem_nil] at notSaved
    grind
  have ne' : i ≠ 10 ∧ i ≠ 11 ∧ i ≠ 12 ∧ i ≠ 13 ∧ i ≠ 14 ∧ i ≠ 15 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rintro rfl <;> exact Bool.noConfusion
      (show true = false from fixed)
  simp only [prepared, flags, put, ne, ne', ↓reduceIte]

private theorem setup_frame {u : Registers} {a b : RAM} (op : Alu)
    (h : Saved domain u v a pc) (rd : u 8+24 ≤ u 2 ∨ u 2+176 ≤ u 8)
    (same : ∀ i, u 2+72 ≤ i → i < u 2+176 → b i = a i) :
    Frame domain (prepared op (flags op u)) v b pc := by
  refine ⟨⟨h.top, h.room, h.link, ?_, h.mapped, (h.store same).saved⟩, ?_⟩
  · exact fun i x y z => (kept op u i x z).trans (h.fixed i x y z)
  · change u 8+24 ≤ u 2+72 ∨ u 2+176 ≤ u 8+16
    omega

private theorem frame_ok (h : First domain v m d pc)
    (apart : v 11+24 ≤ base v ∨ v 2 ≤ v 11) :
    Frame domain (prepared rv (init v d)) v (locals v d m) pc := by
  have rd : pushed v d 8 = v 11 := Nat.mod_eq_of_lt (h.fits 11)
  have sep : pushed v d 8+24 ≤ base v ∨ base v+176 ≤ pushed v d 8 := by
    rw [rd, h.top]
    exact apart
  exact setup_frame (b := locals v d m) rv h.saved_words sep
    (fun i lo _ => locals_safe v m d i lo)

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
  rw [keep 27 rfl (by decide) (by decide), keep 25 rfl (by decide) (by decide), init, pushed,
    debit, restore, scan, show rv.plus 1 0 = 1 by decide,
    show rv.xor 1 1 = 0 by decide]
  exact ⟨Nat.and_zero _, nonzero _⟩

def FirstOutcome (text : List Nat) (domain : Nat → Prop) (s : Cpu) (l : Site)
    (caller : Registers) (pc d count : Nat) (a : RAM) (choice : Decision) : Prop :=
  match choice with
  | .routine id => id.toNat < count ∧ ∃ w, w 10 = id.toNat ∧ w 24 = d ∧
    (caller 13 = 1 → ScanFlags w) ∧ Link.AtPC text domain s (guardSteps caller+64) (l.start+14) w a
  | .invalid | .complete => ∃ w, Preserved caller w ∧ w 10 = result choice ∧
    Link.AtPC text domain s (guardSteps caller+79) pc w a

/-- No pre-existing spills or callee frame are assumed. After the guard,
all three headers either reach a valid descriptor index or return to the caller. -/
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
    have away : i ≠ base v+31 := by have := h.top; omega
    exact (same i cursor away).trans (unchanged _ _ _ _ stack h.room)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Batch

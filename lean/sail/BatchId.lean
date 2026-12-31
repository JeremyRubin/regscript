import Readers
import RegScript.RV.BatchId

/-! Execute the routine selection in rs_batch_visit on a checked link.
The byte reader updates the cursor before the caller inspects the ID.
A continuation terminator bypasses the routine count load entirely. -/
namespace RegScript.RV64.SailProof.Batch

open CSource Verifier BatchId

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {text : List Nat} {domain : Nat → Prop} {s : Cpu}
  {l : Site} {v w : Registers} {m a : RAM} {count : Nat} {more : Bool}

/-- The call overwrites ra and the caller uses s2 for the status.
Other callee-saved registers, including sp, retain their values. -/
def Stable (v w : Registers) :=
  ∀ i, volatile i = false → i ≠ 1 → i ≠ 18 → w i = v i

private theorem Stable.write (h : Stable v w) (i x : Nat) (ok : volatile i = true ∨ i = 18) :
    Stable v (put w i x) := by
  intro j fixed link status
  rw [put, if_neg (by rintro rfl; simp [fixed, status] at ok)]
  exact h j fixed link status

private theorem Stable.test (h : Stable v w) (b : Nat) : Stable v (tested rv w b) := by
  unfold tested
  repeat first | exact h | refine Stable.write ?_ _ _ (by decide)

def nextPC (l : Site) : Decision → Nat
  | .invalid | .complete => l.reject+2
  | .routine _ => l.start+14

def result : Decision → Nat
  | .invalid => 0
  | .complete => 1
  | .routine id => id.toNat

/-- At either the shared epilogue or the first load of a valid
routine descriptor. The caller can tell the two apart by PC. -/
def Reached (text : List Nat) (domain : Nat → Prop) (s : Cpu)
    (l : Site) (v : Registers) (a : RAM) (d : Decision) :=
  ∃ u, Stable v u ∧ u 10 = result d ∧ u 18 = (if d = .invalid then 0 else 1) ∧
    Link.AtPC text domain s 28 (nextPC l d) u a

structure Directory (domain : Nat → Prop) (a : RAM) (base count : Nat) : Prop where
  fits : base+1548 ≤ 2^64
  small : count ≤ 255
  size : readLE a 4 (base+1544) = count
  mapped : Mapped domain 4 (base+1544)

private theorem invalid {fuel : Nat} (image : Link.Image text)
    (layout : Layout (loadLinked text 0) l)
    (atFail : Link.AtPC text domain s fuel l.reject w a) (keep : Stable v w)
    (limit : fuel ≤ 26) : Reached text domain s l v a .invalid := by
  have run := atFail.then_tail image (by decide) (layout.fail w)
  have done := run.weaken (26-fuel)
  rw [show 26-fuel+(fuel+2) = 28 by omega] at done
  exact ⟨_, (keep.write 18 0 (by decide)).write 10 0 (by decide), rfl, rfl, done⟩

private theorem lookup (image : Link.Image text) (layout : Layout (loadLinked text 0) l)
    (ready : Link.AtPC text domain s 24 (l.start+12) w a) (keep : Stable v w)
    (b : UInt8) (id : w 10 = b.toNat) (success : w 18 = 1)
    (dir : Directory domain a (v 24) count) :
    Reached text domain s l v a (if b.toNat < count then .routine b else .invalid) := by
  let t := put w 11 count
  have step : Link.AtPC text domain s 26 (if b.toNat ≥ count then l.reject else l.start+14) t a := by
    apply ready.then_segment image (k := 2) (by decide)
    have := dir.fits
    have := dir.small
    rw [layout.count, keep 24 rfl (by decide) (by decide),
      show rv.plus (v 24) 1544 = v 24+1544 from Nat.mod_eq_of_lt (by omega)]
    constructor
    · rw [Link.Backed, dir.size, show rv.signed 32 count = count from if_pos (by omega)]
      refine ⟨dir.mapped, ?_⟩
      dsimp only
      split <;> trivial
    · rw [Trace.drive, dir.size, show rv.signed 32 count = count from if_pos (by omega)]
      dsimp only
      rw [show put w 11 count 10 = b.toNat from id, show put w 11 count 11 = count from rfl]
      split <;> rfl
  have fixed := keep.write 11 count (by decide)
  by_cases fits : b.toNat < count
  · rw [if_neg (by omega)] at step
    rw [if_pos fits]
    exact ⟨t, fixed, id, success, step.weaken 2⟩
  rw [if_pos (by omega)] at step
  rw [if_neg fits]
  exact invalid image layout step fixed (by decide)

private theorem selectId (image : Link.Image text) (layout : Layout (loadLinked text 0) l)
    (ready : Link.AtPC text domain s 17 (l.start+5) w a) (keep : Stable v w)
    (b : UInt8) (flag : v 20 &&& 1 = more.toNat) (stack : v 2+32 ≤ 2^64)
    (slot : Mapped domain 1 (v 2+31)) (value : readLE a 1 (v 2+31) = b.toNat)
    (dir : (more && b == 255) = false → Directory domain a (v 24) count) :
    Reached text domain s l v a (decideId more count true b) := by
  let t := tested rv w b.toNat
  have cond : t 11 ≠ 0 ↔ (more && b == 255) = true :=
    tested_stop w b more (by rw [keep 20 rfl (by decide) (by decide), flag])
  have step : Link.AtPC text domain s 24 (if t 11 ≠ 0 then l.reject+1 else l.start+12) t a := by
    apply ready.then_segment image (k := 7) (by decide)
    rw [layout.test, keep 2 rfl (by decide) (by decide),
      show rv.plus (v 2) 31 = v 2+31 from Nat.mod_eq_of_lt (by omega)]
    constructor
    · rw [Link.Backed, value]
      refine ⟨slot, ?_⟩
      dsimp only
      split <;> trivial
    · rw [Trace.drive, value]
      dsimp only [t]
      split <;> rfl
  have fixed := keep.test b.toNat
  simp only [decideId, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  cases stop : more && b == 255 with
  | true =>
    rw [if_pos (cond.mpr stop)] at step
    rw [if_pos rfl]
    exact ⟨_, fixed.write 10 _ (by decide), rfl, rfl,
      (step.then_tail image (by decide) (layout.stop t)).weaken 3⟩
  | false =>
    rw [if_neg (mt cond.mp (by simp [stop]))] at step
    rw [if_neg (by decide)]
    exact lookup image layout step fixed b (tested_id w b) rfl (dir stop)

/-- Only an ID that reaches the count check needs a mapped directory.
The output byte and cursor must leave the count intact on that path. -/
structure Input (domain : Nat → Prop) (v : Registers) (m : RAM) (memory : Bytes)
    (r : Reader) (p count : Nat) (more : Bool) : Prop where
  live : r.Live memory (2^64-1)
  reader : OperandReader (v 8) p r.len m (r.unread memory)
  header : Mapped domain 24 (v 8)
  program : r.unread memory ≠ [] → Mapped domain r.len p
  stack : v 2+32 ≤ 2^64
  slot : Mapped domain 1 (v 2+31)
  apart : v 2+31 < v 8 ∨ v 8+24 ≤ v 2+31
  flag : v 20 &&& 1 = more.toNat
  directory : ∀ next b, Reader.load memory r (m (v 2+31)) = some (true,next,b) →
    (more && b == 255) = false →
    Directory domain m (v 24) count ∧
    (v 24+1548 ≤ v 8+16 ∨ v 8+24 ≤ v 24+1544) ∧
    (v 24+1548 ≤ v 2+31 ∨ v 2+31 < v 24+1544)

/-- From the two argument instructions through the bounds decision or
the status assignment. The Clang-imported byte read fixes the returned
ID, cursor and failure bit. EOF leaves all RAM unchanged. -/
theorem run {memory : Bytes} {r : Reader} {p : Nat}
    (leaf : Link.Leaf text l.reader rsByteBytes) (layout : Layout (loadLinked text 0) l)
    (entry : Ready s v (ptr l.start)) (ram : Covers s m domain)
    (h : Input domain v m memory r p count more) :
    ∃ ok next b a, Reader.load memory r (m (v 2+31)) = some (ok,next,b) ∧
      Readers.byteResult memory r (m (v 2+31)) = (ok,next,b) ∧
      Reached text domain s l v a (decideId more count ok b) ∧
      readLE a 8 (v 8+16) = next.pos ∧ readLE a 1 (v 2+31) = b.toNat ∧
      (ok = false → a = m) ∧
      ∀ i, (i < v 8+16 ∨ v 8+24 ≤ i) → i ≠ v 2+31 → a i = m i := by
  have image := leaf.toImage
  have path : Link.Reaches domain (runSegment (loadLinked text 0) rv 4 l.start v) m
      ⟨address l.reader, l.linked v, m⟩ := by
    rw [layout.invoke]
    exact ⟨trivial, rfl⟩
  obtain ⟨t, setup, ready, cover⟩ := image.segment (by decide) entry ram path
  have rd : l.linked v 10 = v 8 := Nat.mod_eq_of_lt (by have := h.reader.room; omega)
  have dst : l.linked v 11 = v 2+31 := Nat.mod_eq_of_lt (by have := h.stack; omega)
  obtain ⟨ok, next, b, w, a, loaded, byte, saved, status, exec, pos, value, eof, outside⟩ :=
    Readers.byte (v := l.linked v) (pc := l.start+4) leaf ready cover rfl h.live
      (data := p) (by rw [rd]; exact h.reader) (by rw [rd]; exact h.header) h.program
      (by rw [dst]; have := h.stack; omega) (by rw [rd,dst]; exact h.apart)
      (m (v 2+31)) (by rw [dst]; simp [readLE])
  rw [rd] at pos
  rw [dst] at value
  rw [rd,dst] at outside
  refine ⟨ok, next, b, a, loaded, byte, ?_, pos, value, eof, outside⟩
  have keep : Stable v w := by
    intro i fixed link _
    have a0 : i ≠ 10 := by rintro rfl; contradiction
    have a1 : i ≠ 11 := by rintro rfl; contradiction
    rw [saved i fixed]
    simp [Site.linked, args, put, link, a0, a1]
  obtain ⟨u, body, done⟩ := exec
  have returned : Link.AtPC text domain s 16 (l.start+4) w a :=
    ⟨u, setup.append body, done⟩
  have edge := layout.status w
  rw [status] at edge
  cases ok with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at edge
    exact invalid image layout (returned.then_tail image (by decide) edge) keep (by decide)
  | true =>
    simp only [↓reduceIte, Nat.one_ne_zero] at edge
    apply selectId image layout (returned.then_tail image (by decide) edge)
      keep b h.flag h.stack h.slot value
    intro test
    obtain ⟨dir, cursor, slot⟩ := h.directory next b loaded test
    refine { dir with size := ?_ }
    exact (read_same _ _ fun i lo hi => outside i (by omega) (by omega)).trans dir.size

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Batch

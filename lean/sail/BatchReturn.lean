import BatchId
import Link.Epilogue

/-! On a terminal ID decision, restore the thirteen spill slots and
return through the caller's link. The successful ID path continues at
the descriptor lookup with the original frame still allocated. -/
namespace RegScript.RV64.SailProof.Batch

open BatchId

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def slots : List (Nat × Nat) :=
  [(1,168), (8,160), (9,152), (18,144), (19,136), (20,128), (21,120),
   (22,112), (23,104), (24,96), (25,88), (26,80), (27,72)]

def Pop (code : List Insn) (l : Site) : Prop :=
  Link.Epilogue code (l.reject+2) 176 slots

structure Saved (domain : Nat → Prop) (v caller : Registers) (m : RAM) (pc : Nat) : Prop where
  top : v 2+176 = caller 2
  room : caller 2 < 2^64
  link : caller 1 = address pc
  fixed : ∀ i, volatile i = false → i ≠ 2 → i ∉ slots.map Prod.fst → v i = caller i
  mapped : Mapped domain 104 (v 2+72)
  saved : ∀ x ∈ slots, readLE m 8 (v 2+x.2) = caller x.1

/-- A reader can update its position without consuming any saved word. -/
structure Frame (domain : Nat → Prop) (v caller : Registers) (m : RAM) (pc : Nat) : Prop
    extends Saved domain v caller m pc where
  apart : v 8+24 ≤ v 2+72 ∨ v 2+176 ≤ v 8+16

private theorem inside : ∀ x ∈ slots, 72 ≤ x.2 ∧ x.2+8 ≤ 176 := by decide +kernel

variable {v w caller : Registers} {m a : RAM} {domain : Nat → Prop} {pc : Nat}

theorem Saved.store (h : Saved domain v caller m pc)
    (keep : ∀ i, v 2+72 ≤ i → i < v 2+176 → a i = m i) :
    Saved domain v caller a pc := by
  refine { h with saved := ?_ }
  intro x mem
  have := inside x mem
  exact (read_same _ _ fun i lo hi => keep i (by omega) (by omega)).trans (h.saved x mem)

theorem Frame.afterRead (h : Frame domain v caller m pc)
    (outside : ∀ i, (i < v 8+16 ∨ v 8+24 ≤ i) → i ≠ v 2+31 → a i = m i) :
    Saved domain v caller a pc := by
  have := h.apart
  exact h.toSaved.store fun i lo hi => outside i (by omega) (by omega)

/-- The epilogue only reads the saved words. A caller recovering from
an earlier guard need not map the reader or any argument bytes. -/
theorem finish {text : List Nat} {s : Cpu} {l : Site} {fuel : Nat}
    (image : Link.Image text) (pop : Pop (loadLinked text 0) l)
    (h : Saved domain v caller a pc) (keep : Stable v w)
    (start : Link.AtPC text domain s fuel (l.reject+2) w a) :
    ∃ u, Preserved caller u ∧ u 10 = w 10 ∧ Link.AtPC text domain s (fuel+15) pc u a := by
  have sp : w 2 = v 2 := keep 2 rfl (by decide) (by decide)
  refine Link.Epilogue.run pop image start (by rw [sp, h.top]) h.room h.link
    (by decide) (by decide) (by decide) ?_ ?_
  · intro i quiet other away
    have link : i ≠ 1 := by rintro rfl; exact away (by decide)
    have status : i ≠ 18 := by rintro rfl; exact away (by decide)
    exact (keep i quiet link status).trans (h.fixed i quiet other away)
  · intro x mem
    rw [sp]
    have bounds := inside x mem
    exact ⟨bounds.2, fun i lo hi => h.mapped i (by omega) (by omega), h.saved x mem⟩

open CSource

def onWire (more : Bool) (count : Nat) : Bytes → Decision
  | [] => .invalid
  | id :: _ => decideId more count true id

def Outcome (text : List Nat) (domain : Nat → Prop) (s : Cpu) (l : Site)
    (v caller : Registers) (pc count : Nat) (a : RAM) (d : Decision) : Prop :=
  match d with
  | .routine id => id.toNat < count ∧ Reached text domain s l v a d
  | .invalid | .complete =>
    ∃ u, Preserved caller u ∧ u 10 = result d ∧ Link.AtPC text domain s 43 pc u a

private theorem valid_id {count : Nat} {more ok : Bool} {b id : UInt8}
    (h : decideId more count ok b = .routine id) : id.toNat < count := by
  unfold decideId at h
  split at h
  · contradiction
  split at h
  · contradiction
  split at h
  · cases h; assumption
  contradiction

/-- The byte at the cursor determines either a valid routine index
or a return to the caller. A read past the end leaves RAM untouched.
Even a rejected ID consumes one byte when the input is nonempty. -/
theorem dispatchId {text : List Nat} {l : Site} {s : Cpu} {r : Reader} {memory : Bytes}
    {p count : Nat} {more : Bool}
    (leaf : Link.Leaf text l.reader rsByteBytes) (layout : Layout (loadLinked text 0) l)
    (pop : Pop (loadLinked text 0) l)
    (entry : Ready s v (ptr l.start)) (ram : Covers s m domain)
    (h : Input domain v m memory r p count more) (frame : Frame domain v caller m pc) :
    ∃ a, Outcome text domain s l v caller pc count a (onWire more count (r.unread memory)) ∧
      readLE a 8 (v 8+16) = r.pos + min 1 (r.unread memory).length ∧
      (r.unread memory = [] → a = m) ∧
      (∀ b, (r.unread memory).head? = some b → readLE a 1 (v 2+31) = b.toNat) ∧
      ∀ i, (i < v 8+16 ∨ v 8+24 ≤ i) → i ≠ v 2+31 → a i = m i := by
  obtain ⟨ok,next,b,a,_,byte,chosen,pos,value,eof,outside⟩ := run leaf layout entry ram h
  have done : Outcome text domain s l v caller pc count a (decideId more count ok b) := by
    cases eq : decideId more count ok b with
    | routine id => exact ⟨valid_id eq, eq ▸ chosen⟩
    | invalid | complete =>
      rw [eq] at chosen
      obtain ⟨w, keep, status, _, hit⟩ := chosen
      obtain ⟨u, saved, same, ret⟩ := finish leaf.toImage pop (frame.afterRead outside) keep hit
      exact ⟨u, saved, same.trans status, ret⟩
  refine ⟨a, ?_⟩
  unfold Readers.byteResult at byte
  cases xs : r.unread memory with
  | nil =>
    rw [xs] at byte
    cases byte
    exact ⟨done, pos, fun _ => eof rfl, by simp, outside⟩
  | cons id rest =>
    rw [xs] at byte
    cases byte
    exact ⟨done, by simpa [Reader.skip] using pos, by simp,
      by intro x head; cases head; exact value, outside⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Batch

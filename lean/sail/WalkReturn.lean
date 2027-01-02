import WalkBatch

/-! The rs_walk_step spill area is above the nested batch frame. Only
the reader position word can change outside the nested frame. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId

noncomputable section

def slots : List (Nat × Nat) := [(1,104), (8,96), (9,88), (18,80), (19,72), (20,64), (21,56)]

structure Frame (domain : Nat → Prop) (caller : Registers) (pc : Nat)
    (w : Registers) (m : RAM) : Prop where
  top : w 2+112 = caller 2
  room : caller 2 < 2^64
  link : caller 1 = address pc
  fixed : ∀ i, volatile i = false → i ≠ 2 → i ∉ slots.map Prod.fst → w i = caller i
  mapped : Mapped domain 56 (w 2+56)
  saved : ∀ x ∈ slots, readLE m 8 (w 2+x.2) = caller x.1

variable {text : List Nat} {domain : Nat → Prop} {s : Cpu} {l : Site}
  {start fuel pc : Nat} {caller w u : Registers} {m a : RAM}

theorem Frame.finish (frame : Frame domain caller pc w m)
    (layout : Link.Epilogue (loadLinked text 0) (start+170) 112 slots)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+170) u a)
    (kept : Restores w u)
    (same : ∀ i, w 2+56 ≤ i → i < w 2+112 → a i = m i) :
    ∃ t, Preserved caller t ∧ t 10 = u 10 ∧ Link.AtPC text domain s (fuel+9) pc t a := by
  have sp := kept 2 (by decide) rfl
  refine layout.run image hit (by rw [sp, frame.top]) frame.room frame.link
    (by decide) (by decide) (by decide) ?_ ?_
  · intro i quiet other away
    have link : i ≠ 1 := by rintro rfl; exact away (by decide)
    exact (kept i link quiet).trans (frame.fixed i quiet other away)
  · intro x member
    rw [sp]
    have bounds := (show ∀ y ∈ slots, 56 ≤ y.2 ∧ y.2+8 ≤ 112 by decide +kernel) x member
    refine ⟨bounds.2, fun i lo hi => frame.mapped i (by omega) (by omega), ?_⟩
    refine (read_same _ _ ?_).trans (frame.saved x member)
    intro i lo hi
    exact same i (by omega) (by omega)

/-- Compose the range test, nested scan, status conversion and
rs_walk_step return. No instruction at the caller's PC is assumed. -/
theorem Branch.through (code : Branch (loadLinked text 0) start l) (image : Link.Image text)
    (headers : Batch.HeaderScan text l)
    (pop : Link.Epilogue (loadLinked text 0) (start+170) 112 slots)
    {d p table origin loops : Nat} {memory : ReleaseControl.Bytes} {r : CSource.Reader}
    {dir : ReleaseControl.Directory} {current : Option Nat} {header : UInt8}
    (hit : Link.AtPC text domain s fuel (start+322) w m)
    (frame : Frame domain caller pc w m)
    (apart : callee start w 11+24 ≤ w 2+56 ∨ w 2+112 ≤ callee start w 11+16)
    (hdr : w 15 = header.toNat) (scan : w 8 = 1)
    (kind : header = 0x5c ∨ header = 0x5d ∨ header = 0x5e)
    (h : Batch.Call domain (callee start w) m d (start+333)) (live : r.Live memory (2^64-1))
    (input : Batch.Operands domain (callee start w) d p r.len m (r.unread memory))
    (restore : header = 0x5e → Batch.GuardReads domain (callee start w) m d ∧
      (current = none → Batch.callCount m d = 0))
    (loaded : Batch.Loaded domain (callee start w) m d p table origin dir current)
    (bindings : Batch.Bindings domain (callee start w) d dir.cursorBanks.length m) :
    let frame := ReleaseControl.frame dir current loops header (r.unread memory)
    let status := Batch.frameStatus frame
    ∃ cost t a, Preserved caller t ∧ t 10 = stepStatus status ∧
      Link.AtPC text domain s (fuel+11+cost+13) pc t a ∧
      Batch.Outside (callee start w) a m ∧
      ∀ rest, Batch.frameTail frame = some rest →
        Verifier.OperandReader (callee start w 11) p r.len a rest := by
  obtain ⟨cost, u, a, kept, result, done, outside, suffix⟩ :=
    code.scan (loops := loops) image headers hit hdr scan kind h live input restore loaded bindings
  have spills (i : Nat) (lo : w 2+56 ≤ i) (hi : i < w 2+112) : a i = m i := by
    have stack : callee start w 2 = w 2 := rfl
    exact outside i (.inr (by omega)) (by omega)
  obtain ⟨t, abi, value, ret⟩ := frame.finish pop image done kept spills
  exact ⟨cost, t, a, abi, value.trans result, ret, outside, suffix⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch

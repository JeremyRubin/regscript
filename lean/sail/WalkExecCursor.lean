import WalkExecControlCode

/-! The driver checks for a return before fetching the next instruction.
  At the end of a suspended routine, its caller can resume only after
  the enclosing IF and REPEAT frames have unwound to the saved depth. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 600000

open BatchId Verifier CSource.Charge Native.Execute

abbrev CursorTarget (text : List Nat) (domain : Nat → Prop) (s : Cpu) (v caller : Registers)
    (pc : Nat) (m : RAM) (site start owner : Nat) (cur : Suspended) (fs : List Suspended) :=
  match fs with
  | [] => FirstExec text domain s v caller pc m site start owner
  | f::_ =>
    if cur.pos = cur.len ∧ f.depth = cur.depth then AtLoop text domain s v caller pc m site owner
    else FirstExec text domain s v caller pc m site start owner

abbrev AtCursor (text : List Nat) (domain : Nat → Prop) (s : Cpu) (v caller : Registers)
    (pc site start owner : Nat) (program : List UInt8) (count addr : Nat) (bytes : List Nat)
    (cur : Suspended) (fs : List Suspended) (frames : List Saved) (ids : List Nat)
    (m : RAM) (work : Work) (calls : UInt32) :=
  (CursorTarget text domain s v caller pc m site start owner cur fs ∧
    ExecutionState domain v m (caller 11) program count addr bytes work calls cur fs) ∧
    LiveFrames v m cur frames ids

variable {domain : Nat → Prop} {v caller : Registers} {s : Cpu} {m : RAM}
  {text bytes : List Nat} {site pc addr start owner count : Nat}
  {program : List UInt8} {work : Work} {calls : UInt32}
  {cur f : Suspended} {fs : List Suspended} {frames : List Saved} {ids : List Nat}
  {l : Site}

theorem AtLoop.cursor (loop : AtLoop text domain s v caller pc m site owner)
    (driver : DriverCode text site start l) (entry : DequeCaller domain v caller pc)
    (state : ExecutionState domain v m (caller 11) program count addr bytes work calls cur fs) :
    CursorTarget text domain s v caller pc m site start owner cur fs ∧
      ExecutionState domain v m (caller 11) program count addr bytes work calls cur fs := by
  refine ⟨?_,state⟩
  cases fs with
  | nil => exact loop.noCalls driver.entry driver.image entry state.driver.stack.count
  | cons f fs =>
    rw [CursorTarget]
    split
    · exact loop
    rename_i pending
    have inspected := loop.inspect driver.entry driver.check driver.image entry state.driver.stack
    rw [if_neg (mt state.driver.ready.mp (fun h => pending ⟨h.1,h.2.symm⟩))] at inspected
    exact inspected

private theorem unreadTarget
    (state : ExecutionState domain v m (caller 11) program count addr bytes work calls cur fs)
    (more : cur.rest program ≠ []) :
    CursorTarget text domain s v caller pc m site start owner cur fs =
      FirstExec text domain s v caller pc m site start owner := by
  have unread := List.length_pos_iff.mpr more
  rw [state.driver.unread] at unread
  cases fs <;> simp [CursorTarget, show cur.pos ≠ cur.len by omega]

theorem AtCursor.inside
    (run : AtCursor text domain s v caller pc site start owner program count addr bytes
      cur fs frames ids m work calls)
    (more : cur.rest program ≠ []) :
    AtRange text domain s v caller pc site start owner program count addr bytes
      cur fs frames ids m work calls :=
  ⟨⟨unreadTarget run.1.2 more ▸ run.1.1, run.1.2⟩, run.2⟩

theorem AtRange.cursor
    (run : AtRange text domain s v caller pc site start owner program count addr bytes
      cur fs frames ids m work calls)
    (more : cur.rest program ≠ []) :
    AtCursor text domain s v caller pc site start owner program count addr bytes
      cur fs frames ids m work calls :=
  ⟨⟨unreadTarget run.1.2 more ▸ run.1.1, run.1.2⟩, run.2⟩

theorem AtCursor.deeper
    (run : AtCursor text domain s v caller pc site start owner program count addr bytes
      cur fs frames ids m work calls)
    (deeper : ∀ f ∈ fs, f.depth < cur.depth) :
    AtRange text domain s v caller pc site start owner program count addr bytes
      cur fs frames ids m work calls := by
  refine ⟨⟨?_,run.1.2⟩,run.2⟩
  have target := run.1.1
  cases fs with
  | nil => exact target
  | cons f fs =>
    rw [CursorTarget, if_neg (fun h => Nat.ne_of_lt (deeper f List.mem_cons_self) h.2)] at target
    exact target

/-- A newly entered arm is deeper than every suspended caller.
    Its first driver check cannot return, even for an empty arm. -/
theorem AtRange.cursorDeeper
    (run : AtRange text domain s v caller pc site start owner program count addr bytes
      cur fs frames ids m work calls)
    (deeper : ∀ f ∈ fs, f.depth < cur.depth) :
    AtCursor text domain s v caller pc site start owner program count addr bytes
      cur fs frames ids m work calls := by
  refine ⟨⟨?_,run.1.2⟩,run.2⟩
  cases fs with
  | nil => exact run.1.1
  | cons f fs =>
    rw [CursorTarget, if_neg (fun h => Nat.ne_of_lt (deeper f List.mem_cons_self) h.2)]
    exact run.1.1

theorem AtCursor.returning
    (run : AtCursor text domain s v caller pc site start owner program count addr bytes
      cur (f::fs) frames ids m work calls)
    (done : cur.pos = cur.len) (depth : f.depth = cur.depth) :
    AtLoop text domain s v caller pc m site owner := by
  have target := run.1.1
  rw [CursorTarget, if_pos ⟨done,depth⟩] at target
  exact target

theorem AtCursor.repeatLeave {x : Prefix} {ord : UInt8} {policy take reader : Nat}
    (inside : AtCursor text domain s v caller pc site start owner program count addr bytes
      (cur.bodyEnd x) fs (repeatFrame cur x ids 0 :: frames) (ord.toNat::ids) m work calls)
    (code : ControlCode text bytes addr site start l policy take reader)
    (entry : DequeCaller domain v caller pc)
    (deep : ∀ f ∈ fs, f.depth ≤ cur.depth)
    (valid : (cur.repeatTail x).valid program) :
    ∃ a, ControlWrites v a m ∧
      AtCursor text domain s v caller pc site start owner program count addr bytes
        (cur.repeatTail x) fs frames ids a work calls ∧ Inactive v a ids := by
  have body := inside.deeper (fun f h => Nat.lt_succ_of_le (deep f h))
  obtain ⟨a, same, loop, state, live, idle⟩ :=
    body.1.repeatLeave code.resume code.driver entry body.2 valid
  exact ⟨a, same, ⟨loop.cursor code.driver entry state, live⟩, idle (.cons _ _ _ _)⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight

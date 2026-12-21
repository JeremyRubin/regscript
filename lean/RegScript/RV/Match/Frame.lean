import RegScript.RV.Match.Lookup
import RegScript.RVFullFrame

/-! The linked match function spills all twelve callee-saved registers
and the return address. Keep their order in both transcripts and
restore explicitly before discharging the calling convention. -/
namespace RegScript.RVPagedMatch
open RV64 RV64.FullFrame

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

private theorem prologue (m : Alu) (s : Registers) (k : Nat) :
    execute m code (k+14) 0 s =
      let f := m.plus (s 2) (2^64-112)
      Spill.save m s f (execute m code k 14 (put s 2 f)) spills := by rfl

private theorem epilogue (m : Alu) (s : Registers) (k : Nat) :
    execute m code (k+16) 207 s =
      Spill.restore m (s 2) (fun r =>
        let t := put r 2 (m.plus (s 2) 112)
        dispatch code.length (jalrTarget (r 1) 0) t (execute m code k))
        spills (put s 10 (m.plus (s 19) 0)) := by rfl

/-- External calls can change every caller-saved register, including ra.
The epilogue reloads ra and the saved registers from the stack. Only
zero, gp, tp and indices outside the register file must still agree. -/
theorem leave_saved {s r : Registers} {k f value : Nat}
    (addr : ReturnAddress code.length (r 1))
    (room : f+112 < 2^64) (stack : f+112 = r 2) (fits : ∀ i, r i < 2^64)
    (sp : s 2 = f) (fixed : ∀ i, i = 0 ∨ i = 3 ∨ i = 4 ∨ 31 < i → s i = r i)
    (result : s 19 = value) :
    (execute rv code (k+16) 207 s).reaches (loads r f) (Returned r (value % 2^64)) := by
  rw [epilogue, sp, result, show rv.plus f 112 = r 2 from (add_fits room).trans stack]
  refine Spill.restore_eq (fields := spills) room (fun x hx => ⟨?_, fits _⟩) ?_
  · simp [spills] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · apply return_to_caller addr (intact fixed)
    rfl

theorem leave {s r : Registers} {k f value : Nat}
    (addr : ReturnAddress code.length (r 1))
    (room : f+112 < 2^64) (stack : f+112 = r 2) (fits : ∀ i, r i < 2^64)
    (keep : Unchanged (put r 2 f) s 8 27) (result : s 19 = value) :
    (execute rv code (k+16) 207 s).reaches (loads r f) (Returned r (value % 2^64)) := by
  refine leave_saved addr room stack fits (keep 2 (by decide)) ?_ result
  intro i stable
  rw [keep i (by omega), put, if_neg (by omega)]

theorem enter_frame {s : Registers} {k f : Nat}
    {rest : List Event} {finish : Trace → Prop}
    (room : f+112 < 2^64) (stack : f+112 = s 2)
    (go : (execute rv code k 14 (put s 2 f)).reaches rest finish) :
    (execute rv code (k+14) 0 s).reaches (saves s f ++ rest) finish := by
  rw [prologue]
  dsimp only
  have alloc : rv.plus (s 2) (2^64-112) = f := by
    change (s 2 + (2^64-112)) % 2^64 = f
    omega
  rw [alloc]
  refine Spill.save_eq (fields := spills) room (fun x hx => ?_) go
  simp [spills] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

def preparedRegs (m : Alu) (s : Registers) :=
  let r := put (put s 9 (m.plus (s 11) 0)) 18 (m.plus (s 10) 0)
  put (put r 10 16384) 19 (m.plus 0 0)

theorem prepare (m : Alu) (s : Registers) (k : Nat) :
    execute m code (k+6) 14 s =
      if s 11 = 0 then execute m code (k+5) 204 s
      else if 16384 < s 11 then execute m code k 207 (preparedRegs m s)
      else execute m code k 20 (preparedRegs m s) := by rfl

private def active (m : Alu) (s : Registers) :=
  let r := put (put (put s 27 (m.plus 0 1)) 23 (m.plus 0 3)) 24 (m.plus 0 62)
  put r 27 (m.left (m.plus 0 1) 11)

theorem beginLoop (m : Alu) (s : Registers) (k : Nat) :
    execute m code (k+9) 20 s =
      .read 4 (m.plus (s 18) 8) fun pos =>
        let r := put s 10 (m.signed 32 pos)
        if m.signed 32 pos < s 9 then execute m code (k+7) 207 r else
        let r := put r 26 (m.plus (s 12) 0)
        if s 12 = 0 then execute m code (k+5) 206 r
        else execute m code k 40 (active m r) := by rfl

theorem start_loop {s : Registers} {out pos dist k : Nat}
    {rest : List Event} {finish : Trace → Prop}
    (record : out+160 ≤ 2^64) (small : pos < 4000000)
    (positive : dist ≠ 0) (window : dist ≤ 16384) (valid : dist ≤ pos)
    (arg : s 10 = out) (offset : s 11 = dist) (matchLen : s 12 ≠ 0)
    (next : ∀ t, Unchanged s t 8 27 → t 18 = out → t 9 = dist → t 23 = 3 →
      t 24 = 62 → t 26 = rv.plus (s 12) 0 → t 27 = 2048 →
      (execute rv code k 40 t).reaches rest finish) :
    (execute rv code (k+15) 14 s).reaches (.read 4 (out+8) pos :: rest) finish := by
  have outEq : preparedRegs rv s 18 = out := by
    change rv.plus (s 10) 0 = _
    rw [arg]
    exact add_fits (by omega)
  have distEq : preparedRegs rv s 9 = dist := by
    change rv.plus (s 11) 0 = _
    rw [offset]
    exact add_fits (by omega)
  have num : rv.signed 32 pos = pos := if_pos (by omega)
  have len : preparedRegs rv s 12 ≠ 0 := matchLen
  rw [prepare rv s (k+9), offset, if_neg positive, if_neg (Nat.not_lt.mpr window),
    beginLoop, outEq]
  refine ⟨rfl, add_fits (by omega), by omega, ?_⟩
  dsimp only
  rw [num, distEq, if_neg (Nat.not_lt.mpr valid), if_neg len]
  refine next _ ?_ outEq distEq rfl rfl rfl rfl
  unfold active preparedRegs
  repeat first | exact .refl _ _ _ | refine Unchanged.write ?_ (by decide)

private theorem zero_branch (m : Alu) (s : Registers) (k : Nat) :
    execute m code (k+3) 14 s =
      if s 11 = 0 then execute m code k 207 (put s 19 (m.plus 0 0))
      else execute m code (k+2) 15 s := by rfl

private theorem zero_distance (s : Registers) (f k : Nat)
    (addr : ReturnAddress code.length (s 1)) (space : f+112 < 2^64)
    (stack : f+112 = s 2) (fits : ∀ i, s i < 2^64) (zero : s 11 = 0) :
    (execute rv code (k+16+3) 14 (put s 2 f)).reaches (loads s f) (Returned s 0) := by
  have test : put s 2 f 11 = 0 := zero
  rw [zero_branch rv _ (k+16), if_pos test]
  exact leave (k := k) (value := 0) (s := put (put s 2 f) 19 (rv.plus 0 0)) addr space stack fits
    ((Unchanged.refl _ 8 27).write (by decide)) rfl

/-- A zero distance returns false before touching the output record
or any of the input data. No branch in this path calls memcpy. -/
theorem call_zero_distance (regs : Registers) (f k : Nat)
    (addr : ReturnAddress code.length (regs 1)) (space : f+112 < 2^64)
    (stack : f+112 = regs 2) (fits : ∀ i, regs i < 2^64) (zero : regs 11 = 0) :
    (linked emitPagedMatchBytes (k+16+3+14) regs).reaches
      (saves regs f ++ loads regs f) (Returned regs 0) :=
  enter_frame (s := regs) (k := k+16+3) (f := f) (rest := loads regs f)
    (finish := Returned regs 0) space stack (zero_distance regs f k addr space stack fits zero)

private theorem past (s : Registers) {out pos dist k : Nat} {rest : List Event}
    {finish : Trace → Prop} (record : out+160 ≤ 2^64)
    (window : dist ≤ 16384) (short : pos < dist)
    (arg : s 10 = out) (offset : s 11 = dist)
    (next : ∀ t, Unchanged s t 8 27 → t 19 = 0 →
      (execute rv code (k+7) 207 t).reaches rest finish) :
    (execute rv code (k+9+6) 14 s).reaches (.read 4 (out+8) pos :: rest) finish := by
  have outEq : preparedRegs rv s 18 = out := by
    change rv.plus (s 10) 0 = _
    rw [arg]
    exact add_fits (by omega)
  have distEq : preparedRegs rv s 9 = dist := by
    change rv.plus (s 11) 0 = _
    rw [offset]
    exact add_fits (by omega)
  have num : rv.signed 32 pos = pos := if_pos (by omega)
  have positive : s 11 ≠ 0 := by omega
  have bound : ¬16384 < s 11 := by omega
  rw [prepare rv s (k+9), if_neg positive, if_neg bound, beginLoop rv _ k, outEq]
  refine ⟨rfl, add_fits (by omega), by omega, ?_⟩
  dsimp only
  rw [num, distEq, if_pos short]
  refine next _ ?_ rfl
  unfold preparedRegs
  repeat first | exact .refl _ _ _ | refine Unchanged.write ?_ (by decide)

/-- The only access outside the frame is the position load. -/
theorem call_distance_past_output (regs : Registers) (k : Nat) {out pos dist f : Nat}
    (record : out+160 ≤ 2^64) (window : dist ≤ 16384) (short : pos < dist)
    (addr : ReturnAddress code.length (regs 1)) (space : f+112 < 2^64)
    (stack : f+112 = regs 2) (fits : ∀ i, regs i < 2^64)
    (arg : regs 10 = out) (offset : regs 11 = dist) :
    (linked emitPagedMatchBytes (k+9+9+6+14) regs).reaches
      (saves regs f ++ .read 4 (out+8) pos :: loads regs f) (Returned regs 0) :=
  enter_frame (s := regs) (k := k+9+9+6) (f := f)
    (rest := .read 4 (out+8) pos :: loads regs f)
    (finish := Returned regs 0) space stack
    (past (put regs 2 f) (k := k+9) (rest := loads regs f) (finish := Returned regs 0)
      record window short arg offset fun t keep value =>
        leave (s := t) (k := k) addr space stack fits keep value)

end RegScript.RVPagedMatch

import RegScript.CSourceExecuteControl
import RegScript.CSourceScanEngine

namespace RegScript.CSource.ExecuteControl
open Driver Step Native.Execute

theorem Slots.bounds {cells : Scratch} {hi fs ids} (rep : Slots cells hi fs ids) :
    ifs fs ≤ 32 ∧ ids.length ≤ 4 := by
  induction rep with
  | nil => decide
  | branch f i idx slot isIf room parent ih =>
    simp [ifs, FrameEnd.FrameWords.view, isIf] at room ⊢
    omega
  | loop f i idx slot live j ord ordIdx ordSlot outer stop body parent ih =>
    have nz : f.visits.toNat ≠ 0 := fun h => live (UInt16.toNat_inj.mp h)
    simp [ifs, FrameEnd.FrameWords.view, nz] at ih ⊢
    have := j.isLt
    omega

theorem Rep.counts {c : Step.State μ} {s : Native.Execute.State} (rep : Rep c s) :
    c.loops.toNat = loops s.frames ∧ (c.depth - c.loops).toNat = ifs s.frames ∧
    c.depth.toNat = s.frames.length ∧ ifs s.frames ≤ 32 ∧ loops s.frames ≤ 4 := by
  cases rep with
  | mk ids depth loops inLoop ordinal slots =>
    obtain ⟨n, total⟩ := slots.counts
    obtain ⟨ib, lb⟩ := slots.bounds
    have le : c.loops ≤ c.depth := by rw [UInt32.le_iff_toNat_le, loops, depth]; omega
    simp only [UInt32.toNat_sub_of_le _ _ le, depth, loops]
    exact ⟨n.symm, by omega, trivial, ib, n ▸ lb⟩

/-- Successful control helpers receive the physical reader cursor after the
operand bytes. Branch arithmetic narrows split and resume to uint32_t. -/
def enterBranch (c : Step.State μ) (start yes no : Nat) (takeYes : Bool) : Option (Step.State μ) := do
  let i ← wordIndex 36 c.depth
  let split := (start + yes).toUInt32
  let stop := (split.toNat + no).toUInt32
  let frame : Frame := ⟨c.limit.toUInt32, stop, 0, 0, 0⟩
  return ScanStack.push c i frame (if takeYes then start.toUInt64 else split.toUInt64)
    (FrameBranch.limit takeYes split stop).toUInt64 false

/-- enter_repeat saves the current ordinal before zeroing the next ordinal
slot and machine ordinal. An empty active stack may contain arbitrary bytes. -/
def enterRepeat (c : Step.State μ) (start : Nat) (count len : UInt8) : Option (Step.State μ) := do
  let i ← wordIndex 36 c.depth
  let j ← wordIndex 4 c.loops
  let stop := (start + len.toNat).toUInt32
  let f : Frame := ⟨c.limit.toUInt32, stop, c.ordinal, len, count.toUInt16 + FrameRepeat.plan.extra⟩
  let pushed := ScanStack.push c i f start.toUInt64 stop.toUInt64 true
  return {pushed with
    slots.ordinals := fun k => if k = j then some FrameRepeat.plan.slot else c.slots.ordinals k
    inLoop := FrameRepeat.plan.inLoop
    ordinal := FrameRepeat.plan.ordinal}

private theorem limit_cast {x : UInt64} (small : x.toNat < 2^32) :
    x.toUInt32.toUInt64 = x := by
  apply UInt64.toNat_inj.mp
  simp [Nat.mod_eq_of_lt small]

theorem enterBranch_rep {c : Step.State μ} {s : Native.Execute.State} (rep : Rep c s)
    (start yes no : Nat) (takeYes : Bool) (room : ifs s.frames < 32)
    (fits : start + yes + no ≤ s.limit) (narrow : s.limit < 2^32) :
    ∃ next, enterBranch c start yes no takeYes = some next ∧ next.payload = c.payload ∧
      Rep next ⟨if takeYes then start else start + yes, if takeYes then start + yes else start + yes + no,
        ⟨s.limit, start + yes + no, 0, 0, 0⟩ :: s.frames, s.ordinals⟩ := by
  cases rep with
  | @mk fs ids depth loops inLoop ordinal slots =>
    dsimp only at room fits narrow ⊢
    have counts := slots.counts
    have bounds := slots.bounds
    have free : fs.length < 36 := by omega
    let i : Fin 36 := ⟨fs.length, free⟩
    have idx : wordIndex 36 c.depth = some i := by simp [wordIndex, depth, i, free]
    let split := (start + yes).toUInt32
    let stop := (split.toNat + no).toUInt32
    let f : Frame := ⟨c.limit.toUInt32, stop, 0, 0, 0⟩
    have splitEq : split.toNat = start + yes := UInt32.toNat_ofNat_of_lt' (by change _ < 2^32; omega)
    have stopEq : stop.toNat = start + yes + no := by
      dsimp only [stop]; rw [splitEq, UInt32.toNat_ofNat_of_lt' (by change _ < 2^32; omega)]
    have frameEq : f.view = ⟨c.limit.toNat, start + yes + no, 0, 0, 0⟩ := by
      simp [f, FrameEnd.FrameWords.view, stopEq, UInt64.toNat_toUInt32, Nat.mod_eq_of_lt narrow]
    rw [← frameEq]
    unfold enterBranch
    rw [idx]
    simp only [bind, Option.bind_some, pure, FrameBranch.limit_size]
    refine ⟨_, rfl, rfl, ?_⟩
    let pc := if takeYes then start.toUInt64 else split.toUInt64
    let hi := if takeYes then split.toUInt64 else stop.toUInt64
    let p := ScanStack.push c i f pc hi false
    have grown : Slots p.slots hi (f.view :: fs) ids := by
      refine .branch f i rfl (by simp [p, ScanStack.push]) rfl room ?_
      change Slots _ c.limit.toUInt32.toUInt64 _ _
      rw [limit_cast narrow]
      apply slots.transport
      · intro k hk
        have diff : k ≠ i := fun eq => by subst k; exact Nat.lt_irrefl _ hk
        simp [p, ScanStack.push, diff]
      · intros; rfl
    have counter : p.depth.toNat = (f.view :: fs).length := by
      simp [p, ScanStack.push, UInt32.toNat_add, depth, Nat.mod_eq_of_lt (show fs.length + 1 < 2^32 by omega)]
    have result := Rep.mk (s := p) ids counter loops inLoop ordinal grown
    have hp : p.pos.toNat = if takeYes then start else start + yes := by
      cases takeYes <;> simp [p, ScanStack.push, pc, splitEq, UInt64.toNat_ofNat_of_lt' (show start < 2^64 by omega)]
    have hl : p.limit.toNat = if takeYes then start + yes else start + yes + no := by
      cases takeYes <;> simp [p, ScanStack.push, hi, splitEq, stopEq]
    rwa [hp, hl] at result

theorem enterRepeat_rep {c : Step.State μ} {s : Native.Execute.State} (rep : Rep c s)
    (start : Nat) (count len : UInt8) (room : loops s.frames < 4)
    (fits : start + len.toNat ≤ s.limit) (narrow : s.limit < 2^32) :
    ∃ next, enterRepeat c start count len = some next ∧ next.payload = c.payload ∧
      Rep next ⟨start, start + len.toNat,
        ⟨s.limit, start + len.toNat, s.ordinals.headD 0, len.toNat, count.toNat + 1⟩ :: s.frames,
        0 :: s.ordinals⟩ := by
  cases rep with
  | @mk fs ids depth loops inLoop ordinal slots =>
    dsimp only at room fits narrow ⊢
    obtain ⟨n, total⟩ := slots.counts
    have bounds := slots.bounds
    have free : fs.length < 36 := by omega
    let i : Fin 36 := ⟨fs.length, free⟩
    let j : Fin 4 := ⟨ids.length, by omega⟩
    have idx : wordIndex 36 c.depth = some i := by simp [wordIndex, depth, i, free]
    have ordIdx : wordIndex 4 c.loops = some j := by simp [wordIndex, loops, j, ← n, room]
    let stop := (start + len.toNat).toUInt32
    let f : Frame := ⟨c.limit.toUInt32, stop, c.ordinal, len, count.toUInt16 + 1⟩
    have stopEq : stop.toNat = start + len.toNat := UInt32.toNat_ofNat_of_lt' (by change _ < 2^32; omega)
    have outer : (ids.map UInt8.toNat).headD 0 = c.ordinal.toNat := by cases ids <;> simp_all
    have frameEq : f.view = ⟨c.limit.toNat, start + len.toNat, (ids.map UInt8.toNat).headD 0,
        len.toNat, count.toNat + 1⟩ := by
      rw [outer]
      simp [f, FrameEnd.FrameWords.view, stopEq, UInt16.toNat_add, Nat.mod_eq_of_lt (show count.toNat + 1 < 2^16 by have := count.toNat_lt; omega), UInt64.toNat_toUInt32, Nat.mod_eq_of_lt narrow]
    rw [← frameEq]
    unfold enterRepeat
    rw [idx, FrameRepeat.initial]
    simp only [bind, Option.bind_some, ordIdx, pure]
    refine ⟨_, rfl, rfl, ?_⟩
    let p : Step.State μ := {ScanStack.push c i f start.toUInt64 stop.toUInt64 true with
      slots.ordinals := fun k => if k = j then some 0 else c.slots.ordinals k
      inLoop := true, ordinal := 0}
    have grown : Slots p.slots p.limit (f.view :: fs) (0 :: ids) := by
      refine .loop f i rfl (by simp [p, ScanStack.push]) (by
        have h := count.toNat_lt
        intro zero
        have := congrArg UInt16.toNat zero
        simp [f, UInt16.toNat_add, Nat.mod_eq_of_lt (show count.toNat + 1 < 2^16 by omega)] at this) j 0 rfl (by simp [p]) ordinal rfl ?_ ?_
      · simp [f, UInt32.le_iff_toNat_le, stopEq]
      · change Slots _ c.limit.toUInt32.toUInt64 _ _
        rw [limit_cast narrow]
        apply slots.transport
        · intro k hk
          have diff : k ≠ i := fun eq => by subst k; exact Nat.lt_irrefl _ hk
          simp [p, ScanStack.push, diff]
        · intro k hk
          have diff : k ≠ j := fun eq => by subst k; exact Nat.lt_irrefl _ hk
          simp [p, diff]
    have counter : p.depth.toNat = (f.view :: fs).length := by
      simp [p, ScanStack.push, UInt32.toNat_add, depth, Nat.mod_eq_of_lt (show fs.length + 1 < 2^32 by omega)]
    have counterL : p.loops.toNat = (0 :: ids).length := by
      simp [p, ScanStack.push, UInt32.toNat_add, loops, Nat.mod_eq_of_lt (show ids.length + 1 < 2^32 by omega)]
    have result := Rep.mk (s := p) (0 :: ids) counter counterL rfl rfl grown
    have hp : p.pos.toNat = start := UInt64.toNat_ofNat_of_lt' (by change _ < 2^64; omega)
    have hl : p.limit.toNat = start + len.toNat := by simpa [p, ScanStack.push] using stopEq
    rwa [hp, hl] at result

end RegScript.CSource.ExecuteControl

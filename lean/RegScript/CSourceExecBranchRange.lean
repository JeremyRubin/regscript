import RegScript.CSourceExecRangeState

namespace RegScript.CSource.ExecRange
open ReleaseExecHeader Driver
open ReleaseControl (Effects Invoke Directory)
open ExecuteControl (enterBranch)

private theorem cast_limit {x : UInt64} (narrow : x.toNat < 2^32) : x.toUInt32.toUInt64 = x := by
  apply UInt64.toNat_inj.mp
  simp [Nat.mod_eq_of_lt narrow]

/-- A physical IF executes exactly the selected bounded range and then pops
its own frame. This also covers empty arms, which still consume a frame. -/
theorem branchInstruction (e : Effects σ) (call : Invoke σ) (d : Directory) (defn : Bool)
    (outer ords : List Nat) (ifs pos limit width : Nat) (wire tail yes no rest : Bytes)
    (selector : UInt8) (truth : Bool) (u : σ) (a : Machine σ)
    (at_ : At outer ords ifs pos limit a) (floor : Nat) (base : floor ≤ a.depth.toNat) (narrow : limit < 2^32)
    (fits : pos+width+yes.length+no.length ≤ limit) (ifsRoom : ifs < 32) (loopsRoom : ords.length ≤ 4)
    (first : ∀ c, materialize a tail (.ordinary (.branch selector width yes no rest)) (.branch truth u) = some c →
      guarded floor (step e call d defn outer wire) a = some (.more,c))
    (execChild : σ → Option σ)
    (child : ∀ c, At outer ords (ifs+1) (if truth then pos+width else pos+width+yes.length)
      (if truth then pos+width+yes.length else pos+width+yes.length+no.length) c →
      Result (guarded floor (step e call d defn outer wire)) c
        (if truth then pos+width+yes.length else pos+width+yes.length+no.length) (execChild c.payload)) :
    Result (guarded floor (step e call d defn outer wire)) a (pos+width+yes.length+no.length) (execChild u) := by
  let start := pos+width
  let mid := start+yes.length
  let stop := mid+no.length
  have bound : stop < 2^32 := by dsimp [stop,mid,start]; omega
  have mid32 : mid < 2^32 := by dsimp [stop] at bound; omega
  have start64 : start < 2^64 := by dsimp [mid] at mid32; omega
  have midNat : mid.toUInt32.toNat = mid := UInt32.toNat_ofNat_of_lt' mid32
  have stopNat : stop.toUInt32.toNat = stop := UInt32.toNat_ofNat_of_lt' bound
  have plim : a.limit.toUInt32.toUInt64 = a.limit := cast_limit (at_.endPC ▸ narrow)
  have smaller : a.loops ≤ a.depth := by
    rw [UInt32.le_iff_toNat_le, at_.repeatDepth, at_.depth]; omega
  have depth : (a.depth-a.loops).toNat = ifs := by
    rw [UInt32.toNat_sub_of_le _ _ smaller, at_.depth, at_.repeatDepth]; omega
  have space : a.depth.toNat < 36 := by rw [at_.depth]; omega
  let i : Fin 36 := ⟨a.depth.toNat,space⟩
  have idx : Step.wordIndex 36 a.depth = some i := by simp [Step.wordIndex, i, space]
  let word : Native.Execute.FrameEnd.FrameWords := ⟨a.limit.toUInt32,stop.toUInt32,0,0,0⟩
  let c := ScanStack.push {a with payload := u} i word
    (if truth then start.toUInt64 else mid.toUInt32.toUInt64)
    (if truth then mid.toUInt32.toUInt64 else stop.toUInt32.toUInt64) false
  have material : materialize a tail (.ordinary (.branch selector width yes no rest)) (.branch truth u) = some c := by
    simp only [materialize, HeaderControl.branch_limit, depth, ifsRoom, guard, if_true, pure, bind, Option.bind_some,
      enterBranch, FrameBranch.limit_size, idx, at_.pc]
    change some _ = some c
    simp [c, start, mid, stop, word, Nat.mod_eq_of_lt mid32]
  have move := first c material
  have retained := materialize_prefix _ _ _ _ material
  have cd : c.depth.toNat = a.depth.toNat+1 := by
    simp [c, ScanStack.push, UInt32.toNat_add, Nat.mod_eq_of_lt (show a.depth.toNat+1 < 2^32 by omega)]
  have sameLoop : a.loops = c.loops := rfl
  have entered : At outer ords (ifs+1) (if truth then start else mid) (if truth then mid else stop) c := by
    refine ⟨?_, ?_, at_.repeatDepth, ?_, (activeOrds_agree outer sameLoop retained).trans at_.active,
      at_.inLoop, at_.ordinal⟩
    · cases truth <;> simp [c, ScanStack.push, midNat, UInt64.toNat_ofNat_of_lt' start64]
    · cases truth <;> simp [c, ScanStack.push, midNat, stopNat]
    · rw [cd, at_.depth]; omega
  have ran := child c entered
  have cp : c.payload = u := rfl
  rw [cp] at ran
  cases result : execChild u with
  | none => rw [result] at ran; exact Runs.more move ran
  | some v =>
    rw [result] at ran
    obtain ⟨t, path, pc, saved, val⟩ := ran
    have atEnd : t.pos = t.limit :=
      UInt64.toNat_inj.mp (pc.trans (saved.limit ▸ entered.endPC).symm)
    have count : t.depth.toNat = a.depth.toNat+1 := by rw [saved.depth, cd]
    have live : t.depth ≠ 0 := by intro zero; simp [zero] at count
    have old : (t.depth-1).toNat = a.depth.toNat := by
      rw [UInt32.toNat_sub_of_le _ _ (by simp [UInt32.le_iff_toNat_le, count]), count]; rfl
    have top : Step.wordIndex 36 (t.depth-1) = some i := by simp [Step.wordIndex, old, space, i]
    have slot : t.slots.frames i = some word := by
      rw [saved.slots.1 i (by change a.depth.toNat < c.depth.toNat; omega)]
      simp [c, ScanStack.push]
    let z := {t with pos := word.resume.toUInt64, limit := word.parentEnd.toUInt64, depth := t.depth-1}
    have pop : guarded floor (step e call d defn outer wire) t = some (.more,z) := by
      rw [guarded, if_pos (Or.inl (by omega))]
      exact Step.call_if ⟨false,false⟩ _ t i word atEnd live top slot rfl
    refine ⟨z, .more move (path.append (.more pop (.done z))), ?_, ?_, val⟩
    · change stop.toUInt32.toUInt64.toNat = stop
      rw [UInt32.toNat_toUInt64, stopNat]
    · refine ⟨plim, UInt32.toNat_inj.mp old, saved.loops, saved.inLoop, saved.ordinal, ?_, ?_⟩
      · intro j h
        exact (saved.slots.1 j (by rw [cd]; omega)).trans (retained.1 j h)
      · intro j h
        exact (saved.slots.2 j h).trans (retained.2 j h)

end RegScript.CSource.ExecRange

import RegScript.FrameGeometry
import RegScript.NativeRange
import RegScript.NativeSite

namespace RegScript.Native.Execute
open Wire VM

/-- A branch has zero visits left. A repeat retains one physical copy of its
body, the number of visits still including this visit, and the outer ordinal. -/
structure Saved where
  parentEnd : Nat
  resume : Nat
  outerOrdinal : Nat
  repeatLen : Nat
  visitsLeft : Nat

structure State where
  pc : Nat
  limit : Nat
  frames : List Saved
  ordinals : List Nat

def loops (fs : List Saved) := fs.countP (fun f => f.visitsLeft != 0)
def ifs (fs : List Saved) := fs.countP (fun f => f.visitsLeft == 0)

def restore (outer : Nat) (ords : List Nat) :=
  match ords.tail with
  | [] => []
  | _ :: rest => outer :: rest

def resume (s : State) (f : Saved) (fs : List Saved) : State :=
  match f.visitsLeft with
  | 0 => ⟨f.resume, f.parentEnd, fs, s.ordinals⟩
  | 1 => ⟨f.resume, f.parentEnd, fs, restore f.outerOrdinal s.ordinals⟩
  | n+2 => ⟨f.resume - f.repeatLen, f.resume, {f with visitsLeft := n+1} :: fs,
             ((s.ordinals.headD 0 + 1) % 256) :: s.ordinals.tail⟩

/-- Only the termination proof uses this weight. A header schedules at most
255 strictly shorter body visits plus the strictly shorter continuation. -/
private def weight : Nat → Nat
  | 0 => 1
  | n+1 => 257 * (weight n + 1)

private theorem weight_mono {a b : Nat} (h : a ≤ b) : weight a ≤ weight b := by
  induction h with
  | refl => exact Nat.le_refl _
  | step q ih => rw [weight]; omega

private def pending : List Saved → Nat
  | [] => 0
  | f :: fs => (weight f.repeatLen + 1) * (f.visitsLeft - 1) +
      weight (f.parentEnd - f.resume) + 1 + pending fs

private def rank (s : State) := weight (s.limit - s.pc) + pending s.frames

private theorem pop_lt (s : State) (f : Saved) (fs : List Saved)
    (atEnd : s.pc = s.limit) (stack : s.frames = f :: fs) :
    rank (resume s f fs) < rank s := by
  have w := weight_mono (a := f.resume - (f.resume - f.repeatLen)) (b := f.repeatLen) (by omega)
  cases count : f.visitsLeft with
  | zero => simp [rank, resume, stack, pending, atEnd, count, weight]; omega
  | succ n =>
    cases n with
    | zero => simp [rank, resume, stack, pending, atEnd, count, weight]; omega
    | succ left =>
      simp [rank, resume, stack, pending, atEnd, count, weight, Nat.mul_succ]
      omega

private theorem header_lt (pc hi : Nat) (fs : List Saved) (ords : List Nat)
    (k : Nat) (smaller : k < hi - pc) (next : State)
    (bound : rank next ≤ 256 * (weight k + 1) + pending fs) :
    rank next < rank ⟨pc, hi, fs, ords⟩ := by
  have room := weight_mono (show k+1 ≤ hi-pc by omega)
  rw [weight] at room
  simp only [rank] at bound ⊢
  omega

/-- A physical execution step either finishes, fails, or advances the live
machine and its control stack. HERE/SAVE rescan with the physical scanner. -/
def run (ctx : Context) (wire : Bytes) (s : State) (st : Machine) : Option Machine :=
  if _hpc : s.pc = s.limit then
    match _hfs : s.frames with
    | [] => some st
    | f :: fs => run ctx wire (resume s f fs) st
  else
    match _hsrc : rangeBytes wire s.pc s.limit with
    | [] => none
    | header :: tail => do
      let paid ← st.debit 1
      match _hf : CHeader.fromAction header tail with
      | none | some .success => none
      | some (.op args _) =>
        let next ← Walker.stepWithSite (Native.selectAt wire s.ordinals s.pc) ctx s.ordinals s.pc header args paid
        run ctx wire {s with pc := s.pc + 1 + args.length} next
      | some (.loop count body _) =>
        guard (loops s.frames < 4 && count.toNat ≥ 2 && body.length > 0)
        let ready ← paid.debit (units body.length)
        let start := s.pc + 3
        let stop := start + body.length
        let f : Saved := ⟨s.limit, stop, s.ordinals.headD 0, body.length, count.toNat⟩
        run ctx wire ⟨start, stop, f :: s.frames, 0 :: s.ordinals⟩ ready
      | some (.branch sel size yes no _) =>
        guard (ifs s.frames < 32)
        let start := s.pc + size
        let split := start + yes.length
        let stop := split + no.length
        let fs := (⟨s.limit, stop, 0, 0, 0⟩ : Saved) :: s.frames
        match ← paid.source s.ordinals.head? sel with
        | [1] => run ctx wire ⟨start, split, fs, s.ordinals⟩ paid
        | [] => run ctx wire ⟨split, stop, fs, s.ordinals⟩ paid
        | _ => none
termination_by rank s
decreasing_by
  · exact pop_lt s f fs _hpc _hfs
  all_goals
    have lens := congrArg List.length _hsrc
    simp [rangeBytes] at lens
    have part := frame_partitions header tail _ ((CHeader.fromAction_eq header tail).symm.trans _hf)
    let k := s.limit - s.pc - 1
    have covers : tail.length ≤ k := by dsimp [k]; omega
    apply header_lt s.pc s.limit s.frames s.ordinals k (by dsimp [k]; omega)
  · change tail = args ++ _ at part
    have len := congrArg List.length part
    simp only [List.length_append] at len
    have le := weight_mono (show s.limit - (s.pc + 1 + args.length) ≤ k by dsimp [k]; omega)
    simp only [rank]
    omega
  · obtain ⟨pre, hp, hh⟩ := part
    have len := congrArg List.length hh
    simp only [List.length_append, hp] at len
    have wb := weight_mono (a := body.length) (b := k) (by dsimp [k]; omega)
    have wr := weight_mono (a := s.limit - (s.pc + 3 + body.length)) (b := k) (by dsimp [k]; omega)
    have cap : count.toNat - 1 ≤ 254 := by have := count.toNat_lt; omega
    have visits := Nat.mul_le_mul (Nat.add_le_add_right wb 1) cap
    simp only [rank, pending, Nat.add_sub_cancel_left]
    omega
  all_goals
    obtain ⟨pre, hp, hh⟩ := part
    have len := congrArg List.length hh
    simp only [List.length_append] at len
    have wy := weight_mono (a := yes.length) (b := k) (by dsimp [k]; omega)
    have wn := weight_mono (a := no.length) (b := k) (by dsimp [k]; omega)
    have wr := weight_mono (a := s.limit - (s.pc + size + yes.length + no.length)) (b := k) (by dsimp [k]; omega)
    simp [rank, pending]
    omega

end RegScript.Native.Execute

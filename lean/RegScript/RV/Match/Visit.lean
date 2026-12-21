import RegScript.RV.Match.Advance

namespace RegScript.RVPagedMatch
open RV64

set_option maxRecDepth 16384
set_option maxHeartbeats 800000

private def visitRegs (m : Alu) (t : Registers) (first stop current arg : Nat) :=
  let length := m.subWord stop first
  let u := put (put (put t 13 first) 12 current) 10 arg
  let u := put (put u 15 (m.left first 32)) 13 length
  let u := put u 11 (m.right (m.left first 32) 32)
  let u := put (put u 13 (m.left length 32)) 13 (m.right (m.left length 32) 32)
  put u 1 (address 38)

private theorem visitor_step (m : Alu) (t : Registers) (k : Nat) :
    execute m code (k+9) 29 t =
      .read 8 (m.plus (t 18) 152) fun current =>
      .read 8 (m.plus (t 18) 168) fun arg =>
      dispatch code.length (jalrTarget (t 14) 0)
        (visitRegs m t (m.mask (t 10) (2^64-2048)) (t 11) current arg)
        (execute m code k) := by rfl

theorem start_mask {pos : Nat} (cap : pos ≤ 4000000) :
    rv.mask pos (2^64-2048) = pos/2048*2048 := by
  have parts : pos = ((pos/2048) <<< 11) ||| (pos%2048) := by
    rw [← Nat.shiftLeft_add_eq_or_of_lt (by omega), Nat.shiftLeft_eq]
    omega
  have low : pos%2048 &&& (2^64-2048) = 0 := by
    rw [← Nat.and_two_pow_sub_one_eq_mod pos 11, Nat.and_assoc]
    exact Nat.and_zero pos
  change pos &&& (2^64-2048) = _
  conv => lhs; lhs; rw [parts]
  rw [Nat.and_or_distrib_right, low, Nat.or_zero, show 2^64-2048 = (2^53-1) <<< 11 by decide,
    ← Nat.shiftLeft_and_distrib, Nat.and_two_pow_sub_one_of_lt_two_pow (by omega),
    Nat.shiftLeft_eq]

theorem extend_word {n : Nat} (cap : n ≤ 4000000) :
    rv.right (rv.left n 32) 32 = n := by
  change (slli n 32 >>> 32) = _
  rw [slli, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (by omega)]
  omega

private theorem external {visitor : Nat} (target : ReturnAddress code.length visitor)
    (r : Registers) (next : Nat → Registers → Trace) :
    dispatch code.length (jalrTarget visitor 0) r next = .tail visitor r := by
  rw [target_aligned target.fits target.aligned, dispatch,
    if_neg (fun h => h target.aligned), if_neg target.outside]

private theorem visitor_call {s t : Registers} {k out pos n visitor arg current : Nat}
    (record : out+176 ≤ 2^64) (target : ReturnAddress code.length visitor)
    (ctx : arg < 2^64) (buf : current < 2^64) (cap : pos+n ≤ 4000000)
    (output : t 18 = out) (keep : Unchanged s t 10 17)
    (old : t 10 = pos) (stop : t 11 = pos+n) (addressOf : t 14 = visitor) :
    (execute rv code (k+9) 29 t).reaches (visitorEvents out arg current)
      (VisitRequest s visitor arg current pos n) := by
  have move : execute rv code (k+9) 29 t =
      .read 8 (rv.plus out 152) fun cur =>
      .read 8 (rv.plus out 168) fun x =>
        .tail visitor (visitRegs rv t (pos/2048*2048) (pos+n) cur x) := by
    rw [visitor_step, output, old, stop, addressOf, start_mask (by omega)]
    apply congrArg (Trace.read _ _)
    funext cur
    apply congrArg (Trace.read _ _)
    funext x
    exact external target _ _
  rw [move, visitorEvents, Trace.reaches, Trace.reaches, Trace.reaches, VisitRequest]
  refine ⟨rfl, add_fits (by omega), buf, rfl, add_fits (by omega), ctx,
    rfl, rfl, rfl, ?_, rfl, ?_, ?_⟩
  · simp [visitRegs, put]
    exact extend_word (n := pos/2048*2048) (by omega)
  · simp [visitRegs, put]
    rw [sub_small (by omega) cap, extend_word (by omega)]
  · intro i outside other
    simp [visitRegs, put, other, show i ≠ 10 by omega, show i ≠ 11 by omega,
      show i ≠ 12 by omega, show i ≠ 13 by omega, show i ≠ 15 by omega, keep i outside]

/-- At a page boundary or the end of output the visitor receives the
page start and emitted length. Its return address points at word 38. -/
theorem advance_visit {s : Registers} {k out pos n size visitor arg current : Nat}
    (record : out+176 ≤ 2^64) (target : ReturnAddress code.length visitor)
    (ctx : arg < 2^64) (buf : current < 2^64)
    (space : pos+n ≤ size) (cap : size ≤ 4000000)
    (output : s 18 = out) (piece : s 8 = n)
    (visit : Visit visitor (pos+n) size) :
    (execute rv code (k+18) 194 s).reaches
      (advanceEvents out pos n size visitor ++ visitorEvents out arg current)
      (VisitRequest s visitor arg current pos n) := by
  refine advance_dispatch (k := k+8) record target.fits space cap output piece ?_
  intro j t fuel keep old stop addressOf
  rw [if_pos visit] at fuel ⊢
  obtain ⟨i, rfl⟩ : ∃ i, j = i+9 := ⟨j-9, by omega⟩
  exact visitor_call (k := i) (pos := pos) (n := n) record target ctx buf (by omega)
    ((keep 18 (by decide)).trans output) keep old stop addressOf

end RegScript.RVPagedMatch

import RegScript.RVLinkedImages
import RegScript.RVFrame
import RegScript.RVDestinationMemory

/-! The two inlined slot selectors in emit_paged_match use the same
instruction sequence, with different register assignments. Prove
the common operation once with an arbitrary continuation. -/
namespace RegScript.RVPagedMatch
open RV64 RVSlot Zstd

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def code := loadLinked emitPagedMatchBytes 0

def Unchanged (r s : Registers) (lo hi : Nat) : Prop :=
  ∀ j, j < lo ∨ hi < j → s j = r j

theorem Unchanged.refl (r : Registers) (lo hi : Nat) : Unchanged r r lo hi :=
  fun _ _ => rfl

theorem Unchanged.write {r s : Registers} {lo hi d v : Nat}
    (h : Unchanged r s lo hi) (range : lo ≤ d ∧ d ≤ hi) :
    Unchanged r (put s d v) lo hi := by
  intro j outside
  rw [put, if_neg (by omega)]
  exact h j outside

theorem Unchanged.then {r s t : Registers} {lo hi a b : Nat}
    (h : Unchanged r s lo hi) (g : Unchanged s t a b) (range : lo ≤ a ∧ b ≤ hi) :
    Unchanged r t lo hi := fun j outside => (g j (by omega)).trans (h j outside)

private def prefixRegs (m : Alu) (s : Registers) (d i base lo : Nat) :=
  let scaled := m.subWord (m.left i 3) (m.left i 1)
  let delta := m.plus scaled (2^64-384)
  let r := put (put (put s d (m.left i 1)) (d+1) (m.left i 3)) (d+2) base
  let r := put (put (put r (d+1) scaled) d delta) d (m.shift delta 3)
  let r := put r (d+2) (m.plus base (m.shift delta 3))
  put (put r d lo) (d+1) (m.mask scaled 6)

def wideRegs (m : Alu) (r : Registers) (d lo hi : Nat) :=
  put (put (put r (d+2) hi) (d+2) (m.left hi 8)) d (m.join (m.left hi 8) lo)

def finishRegs (m : Alu) (r : Registers) (d word amount : Nat) :=
  let shifted := m.shift word amount
  put (put r d shifted) d (m.mask shifted 63)

def enter (m : Alu) (s : Registers) (d out i threshold : Nat)
    (one two : Registers → Trace) : Trace :=
  .read 8 (m.plus out 16) fun base =>
    let scaled := m.subWord (m.left i 3) (m.left i 1)
    let p := m.plus base (m.shift (m.plus scaled (2^64-384)) 3)
    .read 1 (m.plus p 0) fun lo =>
      let amount := m.mask scaled 6
      let r := prefixRegs m s d i base lo
      if amount < threshold then one r else two r

def late (m : Alu) (s : Registers) (d out i threshold k : Nat)
    (next : Nat → Registers → Trace) : Trace :=
  .read 8 (m.plus out 16) fun base =>
    let scaled := m.subWord (m.left i 3) (m.left i 1)
    let p := m.plus base (m.shift (m.plus scaled (2^64-384)) 3)
    .read 1 (m.plus p 0) fun lo =>
      let amount := m.mask scaled 6
      let r := prefixRegs m s d i base lo
      if amount < threshold then next (k+3) (finishRegs m r d lo amount) else
      .read 1 (m.plus p 1) fun hi =>
        let word := m.join (m.left hi 8) lo
        next k (finishRegs m (wideRegs m r d lo hi) d word amount)

def pick (m : Alu) (s : Registers) (d out i upper threshold k : Nat)
    (next : Nat → Registers → Trace) : Trace :=
  if upper = 0 then next (k+15) s else late m s d out i threshold k next

def destPrep (m : Alu) (s : Registers) :=
  let i := m.right (s 10) 11
  put (put (put s 11 i) 13 (m.right (s 10) 17)) 12 (m.plus i 0)

private theorem destStart (m : Alu) (s : Registers) (k : Nat) :
    execute m code (k+4) 45 s = if m.right (s 10) 17 = 0 then execute m code k 64 (destPrep m s)
      else execute m code k 49 (destPrep m s) := by rfl

private theorem destEnter (m : Alu) (s : Registers) (k : Nat) :
    execute m code (k+10) 49 s = enter m s 12 (s 18) (s 11) (s 23)
      (execute m code k 62) (execute m code k 59) := by rfl

private theorem destOne (m : Alu) (s : Registers) (k : Nat) :
    execute m code (k+2) 62 s =
      execute m code k 64 (finishRegs m s 12 (s 12) (s 13)) := by rfl

private theorem destTwo (m : Alu) (s : Registers) (k : Nat) :
    execute m code (k+5) 59 s =
      .read 1 (m.plus (s 14) 1) fun hi =>
        let word := m.join (m.left hi 8) (s 12)
        execute m code k 64 (finishRegs m (wideRegs m s 12 (s 12) hi) 12 word (s 13)) := by rfl

private theorem destLate (m : Alu) (s : Registers) (k : Nat) :
    execute m code (k+15) 49 s =
      late m s 12 (s 18) (s 11) (s 23) k (fun n => execute m code n 64) := by
  rw [destEnter m s (k+5), enter, late]
  simp only [destOne m _ (k+3), destTwo m _ k]
  rfl

theorem destPick (m : Alu) (s : Registers) (k : Nat) :
    execute m code (k+19) 45 s =
      pick m (destPrep m s) 12 (s 18) (m.right (s 10) 11) (m.right (s 10) 17) (s 23) k
        (fun n => execute m code n 64) := by
  rw [destStart _ _ (k+15), destLate, pick]
  rfl

def sourcePrep (m : Alu) (s : Registers) :=
  let src := m.subWord (s 10) (s 9)
  let i := m.shift src 11
  let r := put (put s 12 src) 13 i
  put (put r 15 (m.shift src 17)) 14 (m.plus i 0)

private theorem sourceStart (m : Alu) (s : Registers) (k : Nat) :
    execute m code (k+5) 71 s =
      if m.shift (m.subWord (s 10) (s 9)) 17 = 0 then execute m code k 91 (sourcePrep m s)
      else execute m code k 76 (sourcePrep m s) := by rfl

private theorem sourceEnter (m : Alu) (s : Registers) (k : Nat) :
    execute m code (k+10) 76 s = enter m s 14 (s 18) (s 13) (s 23)
      (execute m code k 89) (execute m code k 86) := by rfl

private theorem sourceOne (m : Alu) (s : Registers) (k : Nat) :
    execute m code (k+2) 89 s =
      execute m code k 91 (finishRegs m s 14 (s 14) (s 15)) := by rfl

private theorem sourceTwo (m : Alu) (s : Registers) (k : Nat) :
    execute m code (k+5) 86 s =
      .read 1 (m.plus (s 16) 1) fun hi =>
        let word := m.join (m.left hi 8) (s 14)
        execute m code k 91 (finishRegs m (wideRegs m s 14 (s 14) hi) 14 word (s 15)) := by rfl

private theorem sourceLate (m : Alu) (s : Registers) (k : Nat) :
    execute m code (k+15) 76 s =
      late m s 14 (s 18) (s 13) (s 23) k (fun n => execute m code n 91) := by
  rw [sourceEnter m s (k+5), enter, late]
  simp only [sourceOne m _ (k+3), sourceTwo m _ k]
  rfl

theorem sourcePick (m : Alu) (s : Registers) (k : Nat) :
    execute m code (k+20) 71 s =
      let src := m.subWord (s 10) (s 9)
      pick m (sourcePrep m s) 14 (s 18) (m.shift src 11) (m.shift src 17) (s 23) k
        (fun n => execute m code n 91) := by
  rw [sourceStart _ _ (k+15), sourceLate, pick]
  rfl

theorem add_fits {x y : Nat} (fits : x+y < 2^64) : add x y = x+y :=
  Nat.mod_eq_of_lt fits

private theorem low_preserved (s : Registers) (d i base lo : Nat) :
    Unchanged s (prefixRegs rv s d i base lo) d (d+2) := by
  unfold prefixRegs
  repeat first | exact .refl _ _ _ | refine Unchanged.write ?_ (by omega)

private theorem high_preserved (s : Registers) (d i base lo hi : Nat) :
    Unchanged s (wideRegs rv (prefixRegs rv s d i base lo) d lo hi) d (d+2) := by
  unfold wideRegs
  repeat first | exact low_preserved _ _ _ _ _ | refine Unchanged.write ?_ (by omega)

private theorem final_regs {s t : Registers} {d i word : Nat}
    (same : Unchanged s t d (d+2)) (small : word < 65536) :
    let r := finishRegs rv t d word (RVSlot.shift i)
    Unchanged s r d (d+2) ∧ r d = ((word >>> RVSlot.shift i) &&& 63) := by
  refine ⟨(same.write (by omega)).write (by omega), ?_⟩
  have h := machine_result (i := i) small
  have bound : (srlw word (RVSlot.shift i) &&& 63) ≤ 63 := Nat.and_le_right
  rw [add_fits (by omega)] at h
  simpa only [finishRegs, put, if_true, Nat.add_zero, rv] using h

theorem pick_eq {s : Registers} {d out i upper start k : Nat} {next : Nat → Registers → Trace}
    {rest : List Event} {finish : Trace → Prop} {body physical h}
    (ok : admit body physical = some h) (present : i*Native.page < h.size)
    (record : out+160 ≤ 2^64) (backing : start+h.tape.length ≤ 2^64)
    (initial : s d = i) (first : upper = 0 ↔ i < 64)
    (after : ∀ n t, k ≤ n → Unchanged s t d (d+2) → t d = pageSlot wordRead (schedule h) i →
      (next n t).reaches rest finish) :
    (pick rv s d out i upper 3 k next).reaches
      (events (schedule h) out start i ++ rest) finish := by
  have small : i*2048 < 4000000 := Nat.lt_of_lt_of_le present (prefix_bounds ok).2.1
  have room := read_bounds ok present
  simp only [← wire_eq, optimized] at after
  simp only [pick, late, first, events, access_eq]
  by_cases direct : i < 64
  · simp only [direct, if_true, List.nil_append] at after ⊢
    exact after _ _ (by omega) (.refl _ _ _) initial
  unfold width at room
  rw [if_neg direct] at room
  have fits : start + offset i < 2^64 := by split at room <;> omega
  have lo : byteAt (schedule h) (offset i) < 256 := UInt8.toNat_lt _
  simp only [direct, if_false, Trace.reaches, true_and, List.cons_append,
    rv, show subw (slli i 3) (slli i 1) = x i from rfl, machine_offset direct small,
    machine_shift small, add_fits (by omega : out+16 < 2^64), add_fits fits,
    add_fits (by omega : start+offset i+0 < 2^64), Nat.add_zero] at after ⊢
  refine ⟨by omega, lo, ?_⟩
  by_cases one : RVSlot.shift i < 3
  · simp only [one, if_true, List.nil_append] at after ⊢
    have ⟨same, value⟩ := final_regs (i := i)
      (low_preserved s d i start (byteAt (schedule h) (offset i)))
      (by omega : byteAt (schedule h) (offset i) < 65536)
    exact after _ _ (by omega) same value
  · rw [if_neg one] at room
    have hi : byteAt (schedule h) (offset i+1) < 256 := UInt8.toNat_lt _
    obtain ⟨join, bound⟩ := pair lo hi
    simp only [one, if_false, List.cons_append, List.nil_append, Trace.reaches, true_and,
      join] at after ⊢
    refine ⟨add_fits (by omega), hi, ?_⟩
    have ⟨same, value⟩ := final_regs (i := i)
      (high_preserved s d i start (byteAt (schedule h) (offset i))
        (byteAt (schedule h) (offset i+1))) bound
    exact after _ _ (Nat.le_refl _) same value

end RegScript.RVPagedMatch

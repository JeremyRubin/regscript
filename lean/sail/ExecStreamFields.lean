import ExecStreamCursor

/-! The accepted stream encodings give the exact header bytes read by
  the executable. The rest of the wire begins with the selector list. -/
namespace RegScript.RV64.SailProof.ExtensionOp.Stream

open Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open WalkBatch.Extended Extensions StreamingSha

variable {domain : Nat → Prop} {v w t u : Registers} {s : Cpu} {m a c : RAM}
  {text : List Nat} {pc p len start byte fuel site pos off : Nat}
  {bs rest xs : Bytes} {x y z b : UInt8} {f : Fields}

def pack (flag : UInt8) (width count : Nat) (framed : Bool) (size : Nat) : Fields :=
  ⟨if flag < 128 then .update else .finalize, width, flag &&& 127, framed, count, size⟩

def simple (y : UInt8) := y.toNat = 0 ∨ (8 ≤ y.toNat ∧ y.toNat ≤ 192)

abbrev allowed (x z : UInt8) : Prop := if z < 128 then x.toNat = 0 else z &&& 127 ≠ 32

inductive Encoding : Bytes → Fields → Prop where
  | direct (x : UInt8) (fast : 32 ≤ x.toNat) :
      Encoding [x] (pack 160 (x.toNat%32 + 1) (x.toNat/32) false 1)
  | counted (x y : UInt8) (slow : x.toNat < 32) (normal : simple y) :
      Encoding [x,y] (pack 160 (x.toNat+1) (y.toNat%128) (decide (128 ≤ y.toNat)) 2)
  | state (x y z : UInt8) (slow : x.toNat < 32) (extra : ¬ simple y)
      (limit : y.toNat ≤ 199) (ok : allowed x z) (small : y.toNat%8 < 7) :
      Encoding [x,y,z] (pack z (x.toNat+1) (y.toNat%8-1) (decide (128 ≤ y.toNat)) 3)
  | long (x y z b : UInt8) (slow : x.toNat < 32) (extra : ¬ simple y)
      (limit : y.toNat ≤ 199) (ok : allowed x z) (large : y.toNat%8 = 7) (min : 6 ≤ b.toNat) :
      Encoding [x,y,z,b] (pack z (x.toNat+1) b.toNat (decide (128 ≤ y.toNat)) 4)

private theorem guard_ok {p : Prop} [Decidable p] {u : Unit}
    (h : guard p = some u) : p := by
  by_cases bad : p
  · exact bad
  simp [guard, bad] at h

theorem Encoding.split (read : readFields xs = some f) :
    ∃ header tail, xs = header ++ tail ∧ Encoding header f := by
  dsimp only [readFields] at read
  obtain ⟨x,hx,read⟩ := Option.bind_eq_some_iff.mp read
  cases xs with
  | nil => contradiction
  | cons x' xs =>
    have eq : x' = x := Option.some.inj hx
    subst x'
    split at read
    · rename_i fast
      cases read
      exact ⟨[x], xs, rfl, .direct x fast⟩
    rename_i slow
    have low : x.toNat < 32 := by omega
    rw [Nat.mod_eq_of_lt low] at read
    obtain ⟨y,hy,read⟩ := Option.bind_eq_some_iff.mp read
    cases xs with
    | nil => contradiction
    | cons y' ys =>
      have eq : y' = y := Option.some.inj hy
      subst y'
      split at read
      · rename_i normal
        cases read
        exact ⟨[x,y], ys, rfl, .counted x y low normal⟩
      rename_i extra
      obtain ⟨_,limit,read⟩ := Option.bind_eq_some_iff.mp read
      obtain ⟨z,hz,read⟩ := Option.bind_eq_some_iff.mp read
      obtain ⟨_,ok,read⟩ := Option.bind_eq_some_iff.mp read
      cases ys with
      | nil => contradiction
      | cons z' zs =>
        have eq : z' = z := Option.some.inj hz
        subst z'
        split at read
        · rename_i small
          cases read
          exact ⟨[x,y,z], zs, rfl, .state x y z low extra (guard_ok limit) (guard_ok ok) small⟩
        rename_i large
        obtain ⟨b,hb,read⟩ := Option.bind_eq_some_iff.mp read
        obtain ⟨_,min,read⟩ := Option.bind_eq_some_iff.mp read
        cases zs with
        | nil => contradiction
        | cons b' rest =>
          have eq : b' = b := Option.some.inj hb
          subst b'
          have largeCount := guard_ok min
          simp [guard, largeCount] at read
          subst f
          exact ⟨[x,y,z,b], rest, rfl, .long x y z b low extra (guard_ok limit) (guard_ok ok) (by omega) largeCount⟩

def flag (f : Fields) : Nat :=
  f.state.toNat + (match f.mode with | .update => 0 | .finalize => 128)

theorem flag_pack (z : UInt8) (w n h : Nat) (framed : Bool) :
    flag (pack z w n framed h) = z.toNat :=
  (show ∀ i : Fin 256, flag (pack (UInt8.ofFin i) 0 0 false 0) = i.val
    by decide +kernel) z.toFin

theorem Encoding.bounds (h : Encoding xs f) :
    xs.length = f.headerSize ∧ 1 ≤ f.width ∧ f.width ≤ 32 ∧ f.count < 256 := by
  cases h with
  | direct x fast => have := x.toNat_lt; simp [pack]; omega
  | counted | state => simp [pack] <;> omega
  | long _ _ _ b => have := b.toNat_lt; simp [pack]; omega

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ExtensionOp.Stream

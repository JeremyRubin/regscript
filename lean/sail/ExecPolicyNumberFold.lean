import ExecPolicyNumberCode

/-! Reading big-endian bytes keeps the accumulator modulo 2^64.
  This also covers long source spans, including lengths beyond
  the guarded eight-byte register and bank operands. -/
namespace RegScript.RV64.SailProof.PolicyOp.Number

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier

variable {domain : Nat → Prop} {v w t r : Registers} {m : RAM} {s : Cpu} {text : List Nat}
  {pc policy fuel i : Nat} {side : Bool} {xs : Bytes}

structure Live (domain : Nat → Prop) (v w t : Registers) (pc : Nat) (m : RAM)
    (side : Bool) : Prop extends Frame domain v t pc m where
  machine : t 8 = v 10
  dest : t 9 = v 13
  kind : t 18 = v 12
  other : if side then t 20 = w 20 else t 19 = v 11

theorem Live.init (side : Bool) (active : Active domain v w pc m) :
    Live domain v w w pc m side :=
  ⟨active.toFrame, active.machine, active.dest, active.kind, by split; rfl; exact active.reader⟩

theorem Live.temp (live : Live domain v w t pc m side) (d x : Nat) (ok : volatile d = true) :
    Live domain v w (put t d x) pc m side := by
  have same : Preserved t (put t d x) := .put_reg _ _ _ ok
  refine ⟨live.toFrame.put d x (.inl ok), (same 8 rfl).trans live.machine,
    (same 9 rfl).trans live.dest, (same 18 rfl).trans live.kind, ?_⟩
  cases side
  · exact (same 19 rfl).trans live.other
  exact (same 20 rfl).trans live.other

theorem Live.set (live : Live domain v w t pc m side) (x : Nat) :
    Live domain v w (put t (reg side) x) pc m side := by
  cases side <;> exact ⟨live.toFrame.put _ _ (by decide), live.machine, live.dest, live.kind, live.other⟩

abbrev Converted (text : List Nat) (domain : Nat → Prop) (s : Cpu)
    (v w : Registers) (pc policy : Nat) (m : RAM) (side : Bool) (x : UInt64) :=
  ∃ n t, Frame domain v t pc m ∧ t 8 = v 10 ∧ t 9 = v 13 ∧ t 18 = v 12 ∧
    (if side then t 20 = w 20 else t 19 = v 11) ∧ t (reg side) = x.toNat ∧
    Link.AtPC text domain s n (policy+done side) t m

theorem Live.result {x : UInt64} (live : Live domain v w t pc m side)
    (value : t (reg side) = x.toNat)
    (hit : Link.AtPC text domain s fuel (policy+done side) t m) :
    Converted text domain s v w pc policy m side x :=
  ⟨_, _, live.toFrame, live.machine, live.dest, live.kind, live.other, value, hit⟩

theorem joined (a : Nat) (b : UInt8) :
    rv.join (rv.left a.toUInt64.toNat 8) b.toNat = (a*256+b.toNat).toUInt64.toNat := by
  change (((a%2^64) <<< 8) % 2^64 ||| b.toNat) = (a*2^8+b.toNat) % 2^64
  rw [← Nat.shiftLeft_eq, Nat.shiftLeft_add_eq_or_of_lt (show b.toNat < 2^8 from b.toNat_lt),
    Nat.or_mod_two_pow, Nat.mod_eq_of_lt (show b.toNat < 2^64 by have := b.toNat_lt; omega),
    Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.mod_mul_mod]

private theorem Code.loop {b : UInt8} {a : Nat}
    (code : Code (loadLinked text 0) policy side) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (policy+signed side+15) t m)
    (live : Live domain v w t pc m side) (value : SourceOp.Borrow domain m i (b::xs))
    (ptr : t (ptrReg side) = i) (endPtr : t (lengthReg side) = i+(b::xs).length) (acc : t (reg side) = a.toUInt64.toNat) :
    Converted text domain s v w pc policy m side
      ((b::xs).foldl (fun n d => n*256+d.toNat) a).toUInt64 := by
  induction xs generalizing i a b t fuel with
  | _ =>
    have := value.room
    simp only [List.length_cons] at this endPtr
    let u := advance side rv t b.toNat
    have held : Live domain v w u pc m side :=
      ((((live.temp (digitReg side) _ (by cases side <;> rfl)).set _).temp (ptrReg side) _ (by cases side <;> rfl)).set _)
    have next : u (ptrReg side) = i+1 := by
      have step : rv.plus (t (ptrReg side)) 1 = i+1 := by rw [ptr]; exact Nat.mod_eq_of_lt (by omega)
      cases side <;> exact step
    have limit : u (lengthReg side) = t (lengthReg side) := by cases side <;> rfl
    have word : u (reg side) = (a*256+b.toNat).toUInt64.toNat := by
      have eq := joined a b
      rw [← acc] at eq
      cases side <;> exact eq
    have step : Link.AtPC text domain s (fuel+5)
        (if u (ptrReg side) ≠ t (lengthReg side) then policy+signed side+15 else policy+done side) u m := by
      apply hit.then_segment image (by decide)
      rw [code.byte, ptr, show rv.plus i 0 = i from Nat.mod_eq_of_lt (by omega)]
      refine Link.Reaches.load (fun k lo hi =>
        value.mapped k lo (by simp only [List.length_cons]; omega)) (value.bytes 0 b rfl) ?_
      change Link.Reaches domain (if u (ptrReg side) ≠ t (lengthReg side) then _ else _) _ _
      split <;> exact Link.Reaches.tail _ _ _ _
    first
    | rw [List.length_nil] at endPtr
      rw [if_neg (by omega)] at step
      exact held.result word step
    | rename_i c cs ih
      rw [if_pos (by omega)] at step
      exact ih step held value.tail next (by rw [List.length_cons]; omega) word

theorem Code.read (code : Code (loadLinked text 0) policy side) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (policy+signed side+12) t m)
    (live : Live domain v w t pc m side) (span : Pair.Span domain v m 16 i xs)
    (size : t (lengthReg side) = xs.length) (nonempty : xs.length ≠ 0) :
    Converted text domain s v w pc policy m side (VM.unsigned xs).toUInt64 := by
  have := live.stack.top
  have := live.stack.fits 2
  let u := start side rv t i
  have step : Link.AtPC text domain s (fuel+3) (policy+signed side+15) u m := by
    apply hit.then_segment image (by decide)
    rw [code.init, live.sp, show rv.plus (base v) 16 = base v+16 from Nat.mod_eq_of_lt (by omega)]
    exact Link.Reaches.load (fun k lo hi => live.stack.mapped k (by omega) (by omega)) span.pointer
      (Link.Reaches.tail _ _ _ _)
  have held : Live domain v w u pc m side := ((live.set _).temp (ptrReg side) _ (by cases side <;> rfl)).temp (lengthReg side) _ (by cases side <;> rfl)
  have limit : u (lengthReg side) = i+xs.length := by
    rw [show u (lengthReg side) = rv.plus i (t (lengthReg side)) by cases side <;> rfl]
    rw [size]
    exact Nat.mod_eq_of_lt span.value.room
  cases xs with
  | nil => contradiction
  | cons b xs =>
    exact code.loop (a := 0) image step held span.value (by cases side <;> rfl) limit (by cases side <;> rfl)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.Number

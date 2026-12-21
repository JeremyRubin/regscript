import RegScript.Nano.Encoding.UlebWidth
import RegScript.Nano.Circuit.Compile

namespace RegScript.NanoBase.ScheduleToken
open ReleaseBatch UlebSelect Compile

/-- The physical packet for a record or argument keeps the shape of the
operand and its next program cursor. Number and literal data pins may
alias the immutable input bytes. -/
structure Tag where
  argument : Bool
  fieldWidth : Nat
deriving DecidableEq, Repr

structure Edge where
  used : Nat
  remaining : Nat
  tag : Tag
deriving DecidableEq, Repr

structure Pins (n : Nat) where
  bytes : BytePins n
  arities : BytePins n
  cursors : Fin 8 → Fin n
  remaining : Fin 8 → Fin n

def recEdge (bs tail : Bytes) (arity : UInt8) : Edge :=
  let w := bs.length-tail.length
  ⟨w,arity.toNat,⟨false,w⟩⟩

def argEdge (tail rest : Bytes) (more left : Nat) : Edge :=
  let w := tail.length-rest.length
  ⟨1+w+more,left-1,⟨true,w⟩⟩

def parseWith (field : Bytes → Option (Nat × Bytes)) (as : Bytes) (cursors left : Nat) (bs : Bytes) : Option Edge := do
  if left=0 then
    let (id,rest) ← field bs
    let ar ← as[id]?
    return recEdge bs rest ar
  else
    let src::tail := bs | none
    guard (src.toNat ≤ cursors)
    let (v,rest) ← field tail
    if src=0 then
      guard (v≤520 ∧ v≤rest.length)
      return argEdge tail rest v left
    return argEdge tail rest 0 left

def edge := parseWith u32

private def packed := parseWith Uleb.Packet.read

@[csimp] private theorem edge_packed : edge = packed := by
  simp only [edge,packed,Uleb.Packet.read_eq]

private def record (p : Pins n) (ar len : Nat) (next : Edge → Body n) : Body n :=
  if ar=0 then .reject else
  UlebSelect.compile p.bytes len (min (ar-1) (2^32-1)) true (fun id w =>
    select (byteBits (p.arities id)) 0 (fun k => next ⟨w,k,⟨false,w⟩⟩)) 5

private def checkSource (x y : Fin 8 → Fin n) : (k : Nat) → k≤8 → Body n
  | 0, _ => .skip
  | k+1, bound =>
    let next := checkSource x y k (by omega)
    let i : Fin 8 := ⟨k,by omega⟩
    .branch (x i) (.branch (y i) next .reject) (.branch (y i) .skip next)

private theorem source_eq (x y : Fin 8 → Fin n) (k : Nat) (bound : k≤8) (f : Frame n)
    (a b : Nat) (lhs : ∀ i, f (x i) = a.testBit i.val) (rhs : ∀ i, f (y i) = b.testBit i.val) :
    run (checkSource x y k bound) f = if a%2^k ≤ b%2^k then some f else none := by
  induction k with
  | zero => simp [checkSource,run,Nat.mod_one]
  | succ k ih =>
    have ha := Nat.mod_lt a (Nat.two_pow_pos k)
    have hb := Nat.mod_lt b (Nat.two_pow_pos k)
    rw [checkSource,run]
    simp only [lhs,rhs,run,ih (by omega),Nat.testBit_eq_decide_div_mod_eq]
    rw [Nat.mod_pow_succ (x := a),Nat.mod_pow_succ (x := b)]
    rcases Nat.mod_two_eq_zero_or_one (a/2^k) with ax|ax <;>
      rcases Nat.mod_two_eq_zero_or_one (b/2^k) with bx|bx <;> simp [ax,bx] <;> omega

private def argument (p : Pins n) (len left : Nat) (next : Edge → Body n) : Body n :=
  if len=0 then .reject else
  let literal := UlebSelect.compile (fun j => p.bytes (j+1)) (len-1) (min 520 (2^32-1)) true (fun v w =>
    if 1+w+v ≤ len then next ⟨1+w+v,left-1,⟨true,w⟩⟩ else .reject) 5
  let bank := UlebWidth.compile (fun j => p.bytes (j+1)) (len-1) 32 true
    (fun w => next ⟨1+w,left-1,⟨true,w⟩⟩) 5
  .seq (checkSource (p.bytes 0) p.cursors 8 (Nat.le_refl _))
    (select (byteBits (p.bytes 0)) 0 fun source => if source=0 then literal else bank)

def compile (p : Pins n) (ar len : Nat) (next : Edge → Body n) : Body n :=
  select (byteBits p.remaining) 0 fun k =>
    if k=0 then record p ar len next else argument p len k next

structure Encoding (p : Pins n) (f : Frame n) (as bs : Bytes) (count left : UInt8) : Prop where
  wire : Encoded p.bytes f bs
  arity : Encoded p.arities f as
  cursors : ∀ i, f (p.cursors i) = count.toBitVec.getLsbD i.val
  remaining : ∀ i, f (p.remaining i) = left.toBitVec.getLsbD i.val

theorem compile_eq (p : Pins n) (f : Frame n) (as bs : Bytes) (count left : UInt8)
    (next : Edge → Body n) (h : Encoding p f as bs count left) :
    run (compile p as.length bs.length next) f = (edge as count.toNat left.toNat bs).bind
      (fun e => run (next e) f) := by
  rw [compile,select_byte _ _ _ h.remaining]
  unfold edge parseWith
  by_cases rec : left.toNat=0
  · simp only [rec,if_true,record]
    by_cases empty : as.length=0
    · have ha := List.eq_nil_of_length_eq_zero empty
      subst as
      cases u32 bs <;> simp [run]
    · rw [if_neg empty,UlebSelect.bounded_eq _ _ _ _ _ h.wire]
      unfold UlebSelect.bounded
      cases hs : u32 bs with
      | none => rfl
      | some pair =>
        obtain ⟨id,rest⟩ := pair
        by_cases fit : id<as.length
        · have enough : id≤as.length-1 := by omega
          simp only [enough,guard,if_true,pure,bind,Option.bind_some,List.getElem?_eq_getElem fit]
          rw [select_byte _ _ _ (h.arity id fit)]
          rfl
        · have out : ¬id≤as.length-1 := by omega
          simp [out,guard,failure,List.getElem?_eq_none (by omega : as.length≤id)]
  · simp only [rec,if_false,argument]
    cases bs with
    | nil => rfl
    | cons b bs =>
      have head (i) : f (p.bytes 0 i) = b.toBitVec.getLsbD i.val := h.wire 0 (by simp) i
      have tail : Encoded (fun i => p.bytes (i+1)) f bs := fun i hi bit =>
        h.wire (i+1) (by simp [hi]) bit
      rw [if_neg (by simp : (b::bs).length≠0),run,source_eq _ _ _ _ _ b.toNat count.toNat head h.cursors,
        Nat.mod_eq_of_lt b.toNat_lt,Nat.mod_eq_of_lt count.toNat_lt]
      by_cases fit : b.toNat≤count.toNat
      · simp only [fit,guard,if_true,pure,bind,Option.bind_some,List.length_cons,Nat.add_sub_cancel,
          select_byte _ _ _ head]
        by_cases zero : b=0
        · subst b
          simp only [UInt8.toNat_zero,if_true,UlebSelect.bounded_eq _ _ _ _ _ tail,UlebSelect.bounded]
          cases hs : u32 bs with
          | none => rfl
          | some pair =>
            obtain ⟨v,r⟩ := pair
            have len := (u32_suffix hs).length_le
            have extent : 1+(bs.length-r.length)+v ≤ bs.length+1 ↔ v≤r.length := by omega
            by_cases ok : v≤520 <;> by_cases room : v≤r.length <;> simp [ok,room,guard,failure,extent,argEdge,run]
        · have nz : b.toNat ≠ 0 := by intro h0; apply zero; exact UInt8.toNat_inj.mp h0
          simp only [if_neg nz,if_neg zero,UlebWidth.eq_source _ _ _ _ tail]
          cases hs : u32 bs with
          | none => rfl
          | some pair => obtain ⟨v,r⟩ := pair; rfl
      · simp [fit,guard,failure]

/-- The arithmetic proofs for the outer scan use both parts: every live
edge advances and its destination stays inside the payload. -/
theorem bounds (as bs : Bytes) (cursors : Nat) (left : UInt8) (e : Edge)
    (ok : edge as cursors left.toNat bs = some e) :
    0<e.used ∧ e.used≤bs.length ∧ e.remaining<256 ∧ 0<e.tag.fieldWidth ∧ e.tag.fieldWidth≤5 := by
  unfold edge parseWith at ok
  split at ok
  · cases hs : u32 bs with
    | none => simp [hs] at ok
    | some pair =>
      obtain ⟨id,rest⟩ := pair
      cases ha : as[id]? with
      | none => simp [hs,ha] at ok
      | some a =>
        simp [hs,ha] at ok; subst e
        have h := UlebWidth.width_eq hs
        exact ⟨h.2.1,Nat.sub_le _ _,a.toNat_lt,h.2⟩
  · cases bs with
    | nil => contradiction
    | cons b bs =>
      simp only at ok
      by_cases src : b.toNat≤cursors
      · simp only [src,guard,if_true,pure,bind,Option.bind_some] at ok
        cases hs : u32 bs with
        | none => simp [hs] at ok
        | some pair =>
          obtain ⟨v,r⟩ := pair
          have ⟨_,pos,cap⟩ := UlebWidth.width_eq hs
          have size := (u32_suffix hs).length_le
          have rem := left.toNat_lt
          by_cases zero : b=0 <;> by_cases fit : v≤520 ∧ v≤r.length <;>
            simp [hs,zero,fit,failure] at ok
          all_goals subst e; simp only [argEdge,List.length_cons]; omega
      · simp [src,guard,failure] at ok

end RegScript.NanoBase.ScheduleToken

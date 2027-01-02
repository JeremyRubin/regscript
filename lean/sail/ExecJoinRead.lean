import ExecJoinCode
import RegScript.Extensions.StreamingSha

/-! The segment reader owns the descriptor table below the saved
  registers. Empty spans need a length only. On a failed return the
  caller reads neither the span count nor the table. -/
namespace RegScript.RV64.SailProof.ExtensionOp.Join

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open WalkBatch CSource.Charge

variable {domain : Nat → Prop} {s : Cpu} {v w u t : Registers} {m a : RAM}
  {text : List Nat} {pc start writer fuel i n total : Nat} {work : Work}
  {x pre : Bytes} {xs : List Bytes}

structure Caller (domain : Nat → Prop) (v w : Registers) (pc : Nat) (m : RAM) : Prop
    extends Frame domain v w pc m where
  machine : w 8 = v 10
  dest : w 9 = v 13
  table : w 20 = base v+3288

variable {tag : UInt8}

def combine (tag : UInt8) (xs : List Bytes) :=
  if 128 ≤ tag.toNat then (Extensions.StreamingSha.frameParts xs).flatten else xs.flatten

def header (tag : UInt8) (x : Bytes) : Bytes :=
  if 128 ≤ tag.toNat then ReleaseWords.word x.length else []

theorem combine.cons : combine tag (x::xs) = header tag x ++ x ++ combine tag xs := by
  unfold combine header Extensions.StreamingSha.frameParts
  split <;> simp

theorem combine.length : (combine tag xs).length =
    (if 128 ≤ tag.toNat then 8 * xs.length else 0) + xs.flatten.length := by
  unfold combine
  split
  · rw [Extensions.StreamingSha.frameParts_length, Nat.add_comm]
  rw [Nat.zero_add]

structure Live (domain : Nat → Prop) (v w : Registers) (pc : Nat) (m : RAM)
    (tag : UInt8) : Prop extends Caller domain v w pc m where
  mode : w 19 = rv.signed 8 tag.toNat

theorem Live.set (h : Live domain v w pc m tag) (i val : Nat)
    (ok : volatile i = true ∨ i = 1 ∨ i = 18 ∨ 21 ≤ i ∧ i ≤ 24) :
    Live domain v (put w i val) pc m tag := by
  refine ⟨⟨h.put i val ?_, (if_neg ?_).trans h.machine, (if_neg ?_).trans h.dest,
    (if_neg ?_).trans h.table⟩, (if_neg ?_).trans h.mode⟩
  · rcases ok with h|h
    · exact .inl h
    right; simp [slots]; omega
  all_goals rintro rfl; simp [volatile] at ok

theorem Live.saved (h : Live domain v w pc m tag) (regs : Preserved w t)
    (same : ∀ k, base v+3800 ≤ k → k < v 2 → a k = m k) :
    Live domain v t pc a tag :=
  ⟨⟨h.keep regs same, (regs 8 rfl).trans h.machine, (regs 9 rfl).trans h.dest,
    (regs 20 rfl).trans h.table⟩, (regs 19 rfl).trans h.mode⟩

theorem Code.resumeReader {back : Cpu} {ok : Bool}
    (code : Code (loadLinked text 0) start)
    (layout : Layout (loadLinked text 0) start) (image : Link.Image text)
    (call : Caller domain v u pc m)
    (result : Batch.CallResult text domain back u (start+104) a ok)
    (same : ∀ i, base v+3800 ≤ i → i < v 2 → a i = m i) :
    if ok then ∃ n t, Caller domain v t pc a ∧ Link.AtPC text domain back n (start+105) t a
    else PolicyOp.Answer text domain back v pc a false := by
  obtain ⟨_, t, kept, bit, hit⟩ := result
  have held : Caller domain v t pc a := ⟨call.keep kept same, (kept 8 rfl).trans call.machine,
    (kept 9 rfl).trans call.dest, (kept 20 rfl).trans call.table⟩
  have test := code.check t
  cases ok
  · change t 10 = 0 at bit
    rw [if_pos bit] at test
    obtain ⟨_, saved, value, done⟩ := held.finish layout image (hit.then_tail image (by decide) test)
    exact ⟨_, _, saved, value.trans bit, done⟩
  rw [if_neg (show t 10 ≠ 0 by rw [bit]; decide)] at test
  exact ⟨_, t, held, hit.then_tail image (by decide) test⟩

theorem Code.abort (code : Code (loadLinked text 0) start)
    (layout : Layout (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+517) w m) (live : Live domain v w pc m tag) :
    PolicyOp.Answer text domain s v pc m false := by
  have zero := hit.then_tail image (by decide) (code.zero rv w)
  obtain ⟨_, saved, value, done⟩ := (live.set 10 _ (by decide)).finish layout image zero
  exact ⟨_, _, saved, value, done⟩

def Items (domain : Nat → Prop) (v : Registers) (m : RAM) : Nat → List Bytes → Prop
  | _, [] => True
  | i, x::xs => x.length ≤ 520 ∧ readLE m 8 (base v+1248+16 * i) = x.length ∧
    (x.length ≠ 0 → ∃ p, readLE m 8 (base v+1240+16 * i) = p ∧ SourceOp.Borrow domain m p x ∧
      (p+x.length ≤ base v ∨ v 2 ≤ p) ∧ SourceOp.MeterClear (v 10) p x.length) ∧
    Items domain v m (i+1) xs

structure Parts (domain : Nat → Prop) (v : Registers) (m : RAM) (xs : List Bytes) : Prop where
  bound : xs.length ≤ 64
  count : readLE m 8 (base v+3288) = xs.length
  items : Items domain v m 0 xs

theorem Items.bound (items : Items domain v m i xs) : xs.flatten.length ≤ 520*xs.length := by
  induction xs generalizing i with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨size, _, _, rest⟩ := items
    have := ih rest
    rw [List.flatten_cons, List.length_append, List.length_cons]
    omega

theorem Items.keep (items : Items domain v m i xs) (top : base v+3904 = v 2)
    (above : v 2 ≤ v 10) (bound : i+xs.length ≤ 64)
    (same : ∀ k, (k < base v+192 ∨ base v+712 ≤ k) →
      (k < v 10+16 ∨ v 10+24 ≤ k) → a k = m k) :
    Items domain v a i xs := by
  induction xs generalizing i with
  | nil => exact True.intro
  | cons x xs ih =>
    obtain ⟨size, len, value, rest⟩ := items
    rw [List.length_cons] at bound
    refine ⟨size, (read_same _ _ (fun k lo hi => same k (by omega) (by omega))).trans len,
      ?_, ih rest (by omega)⟩
    intro live
    obtain ⟨p, ptr, borrow, away, clear⟩ := value live
    refine ⟨p, (read_same _ _ (fun k lo hi => same k (by omega) (by omega))).trans ptr,
      borrow.keep ?_, away, clear⟩
    unfold SourceOp.MeterClear at clear
    exact fun k lo hi => same k (by omega) (by omega)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ExtensionOp.Join

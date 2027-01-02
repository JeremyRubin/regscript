import WalkPolicySwitch

/-! The shared POLICY entry checks BIP340SCHNORR's three sources
without consuming them. If all three are registers, only 0x54 is valid. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier PackedPolicy

def overlong (kind : UInt8) (bs : Bytes) : Bool :=
  match bs with
  | l::r::q::_ => kind == 36 && l.toNat < 15 && r.toNat < 15 && q.toNat < 15
  | _ => false

namespace LongGuard

def bounds (op : Alu) (w : Registers) (len pos : Nat) :=
  let t := put (put w 11 len) 10 pos
  put (put t 11 (op.minus len pos)) 12 (op.plus 0 3)

def key (op : Alu) (w : Registers) (p x : Nat) :=
  let t := put (put w 11 p) 10 (op.plus p (w 10))
  put (put t 12 x) 11 (op.plus 0 14)

structure Code (code : List Insn) (start : Nat) : Prop where
  kind : ∀ op w, runSegment code op 2 (start+665) w =
    let t := put w 10 (op.plus 0 36)
    if w 14 ≠ op.plus 0 36 then .tail (address (start+682)) t
    else .tail (address (start+667)) t
  size : ∀ op w, runSegment code op 5 (start+667) w =
    .read 8 (op.plus (w 9) 8) fun len =>
    .read 8 (op.plus (w 9) 16) fun pos =>
      let t := bounds op w len pos
      if op.minus len pos < op.plus 0 3 then .tail (address (start+682)) t
      else .tail (address (start+672)) t
  first : ∀ op w, runSegment code op 5 (start+672) w =
    .read 8 (op.plus (w 9) 0) fun p =>
    .read 1 (op.plus (op.plus p (w 10)) 0) fun x =>
      let t := key op w p x
      if op.plus 0 14 < x then .tail (address (start+682)) t else .tail (address (start+677)) t
  second : ∀ op w, runSegment code op 2 (start+677) w =
    .read 1 (op.plus (w 10) 1) fun x =>
      let t := put w 12 x
      if w 11 < x then .tail (address (start+682)) t else .tail (address (start+679)) t
  third : ∀ op w, runSegment code op 3 (start+679) w =
    .read 1 (op.plus (w 10) 2) fun x =>
      let t := put (put w 10 x) 11 (op.plus 0 15)
      if x < op.plus 0 15 then .tail (address (start+65)) t else .tail (address (start+682)) t
  reject : ∀ op w, runSegment code op 2 (start+65) w =
    .tail (address (start+154)) (put w 10 (op.plus 0 0))

def ReadyCall (text : List Nat) (domain : Nat → Prop) (s : Cpu) (v : Registers)
    (pc start : Nat) (b kind : UInt8) (m : RAM) :=
  ∃ cost w, Live domain v pc b kind w m ∧ Link.AtPC text domain s cost (start+682) w m

variable {domain : Nat → Prop} {s : Cpu} {v w : Registers} {m : RAM}
  {text : List Nat} {pc p len start fuel : Nat} {b kind l r q : UInt8} {bs : Bytes}

private theorem Code.sources (code : Code (loadLinked text 0) start) (exit : ScanExit text start)
    (h : Caller domain v pc p len) (input : OperandReader (v 12) p len m (l::r::q::bs))
    (hit : Link.AtPC text domain s fuel (start+672) w m)
    (live : Live domain v pc b 36 w m) (pos : w 10 = len-(l::r::q::bs).length) :
    if overlong 36 (l::r::q::bs) then Status text domain s v pc m 0
    else ReadyCall text domain s v pc start b 36 m := by
  let i := len-(l::r::q::bs).length
  let t := key rv w p l.toNat
  have small : i+3 ≤ len := by
    have := input.remaining
    simp only [i, List.length_cons] at *
    omega
  have := input.range
  have ptr : rv.plus p (w 10) = p + i := by
    rw [show w 10 = i from pos]; exact Nat.mod_eq_of_lt (by omega)
  have first : Link.AtPC text domain s (fuel+5)
      (if 14 < l.toNat then start+682 else start+677) t m := by
    apply hit.then_segment exit.image (by decide)
    rw [code.first, live.rd,
      show rv.plus (v 12) 0 = v 12 from Nat.mod_eq_of_lt (h.fits 12)]
    refine Link.Reaches.load (fun i lo hi => h.header i (by omega) (by omega)) input.data ?_
    rw [ptr, show rv.plus (p + i) 0 = p + i from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun j lo hi => h.program j (by omega) (by omega)) input.head ?_
    dsimp only
    rw [show rv.plus 0 14 = 14 from rfl]
    split <;> exact Link.Reaches.tail _ _ _ _
  have held : Live domain v pc b 36 t m := by
    unfold t key
    iterate 4 refine Live.set ?_ _ _ (by decide)
    exact live
  simp only [overlong, beq_self_eq_true, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq]
  by_cases keyLong : 14 < l.toNat
  · rw [if_pos keyLong] at first
    rw [if_neg (by omega)]
    exact ⟨_, _, held, first⟩
  rw [if_neg keyLong] at first
  have addr : t 10 = p + i := ptr
  have second : Link.AtPC text domain s (fuel+5+2)
      (if 14 < r.toNat then start+682 else start+679) (put t 12 r.toNat) m := by
    apply first.then_segment exit.image (by decide)
    rw [code.second, addr, show rv.plus (p + i) 1 = p + i+1 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun j lo hi => h.program j (by omega) (by omega))
      (input.bytes 1 r rfl) ?_
    dsimp only
    rw [show t 11 = 14 from rfl]
    split <;> exact Link.Reaches.tail _ _ _ _
  have kept := held.set 12 r.toNat (by decide)
  by_cases sigLong : 14 < r.toNat
  · rw [if_pos sigLong] at second
    rw [if_neg (by omega)]
    exact ⟨_, _, kept, second⟩
  rw [if_neg sigLong] at second
  let u := put (put (put t 12 r.toNat) 10 q.toNat) 11 15
  have third : Link.AtPC text domain s (fuel+5+2+3)
      (if q.toNat < 15 then start+65 else start+682) u m := by
    apply second.then_segment exit.image (by decide)
    rw [code.third, show put t 12 r.toNat 10 = p + i from addr,
      show rv.plus (p + i) 2 = p + i+2 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun j lo hi => h.program j (by omega) (by omega))
      (input.bytes 2 q rfl) ?_
    dsimp only
    rw [show rv.plus 0 15 = 15 from rfl]
    split <;> exact Link.Reaches.tail _ _ _ _
  have last : Live domain v pc b 36 u m :=
    (kept.set 10 _ (by decide)).set 11 _ (by decide)
  by_cases reject : q.toNat < 15
  · rw [if_pos reject] at third
    rw [if_pos (by omega)]
    exact exit.packed (third.then_tail exit.image (by decide) (code.reject rv u))
      (last.toFrame.write 10 _ (by decide))
  rw [if_neg reject] at third
  rw [if_neg (by omega)]
  exact ⟨_, _, last, third⟩

theorem Code.run (code : Code (loadLinked text 0) start) (exit : ScanExit text start)
    (hit : Link.AtPC text domain s fuel (start+665) w m)
    (live : Live domain v pc b kind w m) (h : Caller domain v pc p len)
    (input : OperandReader (v 12) p len m bs) :
    if overlong kind bs then Status text domain s v pc m 0
    else ReadyCall text domain s v pc start b kind m := by
  have test := code.kind rv w
  dsimp only at test
  rw [live.kind, show rv.plus 0 36 = 36 from rfl] at test
  have first := live.set 10 36 (by decide)
  by_cases sig : kind = 36
  case neg =>
    have ne : kind.toNat ≠ 36 := fun eq => sig (UInt8.toNat_inj.mp eq)
    rw [if_pos ne] at test
    rw [if_neg (by unfold overlong; split <;> simp [sig])]
    exact ⟨_, _, first, hit.then_tail exit.image (by decide) test⟩
  subst kind
  rw [if_neg (fun ne => ne rfl)] at test
  have next := hit.then_tail exit.image (by decide) test
  let t := put w 10 36
  let u := bounds rv t len (len-bs.length)
  have branch : Link.AtPC text domain s (fuel+2+5)
      (if bs.length < 3 then start+682 else start+672) u m := by
    have := input.room
    have := input.remaining
    have := input.fits
    apply next.then_segment exit.image (by decide)
    rw [code.size, first.rd,
      show rv.plus (v 12) 8 = v 12+8 from Nat.mod_eq_of_lt (by omega),
      show rv.plus (v 12) 16 = v 12+16 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun i lo hi => h.header i (by omega) (by omega)) input.size ?_
    refine Link.Reaches.load (fun i lo hi => h.header i (by omega) (by omega)) input.pos ?_
    have left : rv.minus len (len-bs.length) = bs.length := by
      change (len + 2^64 - (len-bs.length)) % 2^64 = _
      omega
    dsimp only
    rw [left, show rv.plus 0 3 = 3 from rfl]
    split <;> exact Link.Reaches.tail _ _ _ _
  have held : Live domain v pc b 36 u m := by
    unfold u bounds
    iterate 4 refine Live.set ?_ _ _ (by decide)
    exact first
  have position : u 10 = len-bs.length := rfl
  match bs with
  | [] | [_] | [_,_] => exact ⟨_, _, held, branch⟩
  | l::r::q::rest =>
    rw [if_neg (by simp)] at branch
    exact code.sources exit h input branch held position

end LongGuard

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight

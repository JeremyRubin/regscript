import WalkHash

/-! The unsigned comparison after subtracting eight accepts zero
  and counts of eight or more, and rejects nonminimal extended counts. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Hash

variable {domain : Nat → Prop} {v u w : Registers} {pc p len start site byte take fuel : Nat}
  {m a : RAM} {s : Cpu} {text : List Nat} {bs : List UInt8} {b tag : UInt8}

theorem count_minimal (b : UInt8) :
    minimal rv b.toNat = if b.toNat = 0 ∨ 7 < b.toNat then 1 else 0 :=
  (show ∀ i : Fin 256, minimal rv i.val = if i.val = 0 ∨ 7 < i.val then 1 else 0
    by decide +kernel) b.toFin

def checked (op : Alu) (w : Registers) (x : Nat) :=
  put (put (put w 10 x) 10 (op.plus x (2^64-8))) 10 (minimal op x)

theorem checked_value (op : Alu) (w : Registers) (x : Nat) :
    checked op w x 10 = minimal op x := rfl

private theorem Reader.checked (r : Reader text start site byte take)
    (h : Caller domain v pc p len) (hit : Link.AtPC text domain s fuel (site+29) w a)
    (n : Nested layout domain v pc u m w a) (link : u 1 = address (start+161))
    (rd : u 8 = v 12) (input : OperandReader (v 12) p len a bs)
    (field : readLE a 1 (base v+40) = b.toNat)
    (status : w 10 = if b.toNat = 0 ∨ 7 < b.toNat then 1 else 0) :
    OperandStep text domain s v pc p len m (extended (b::bs)) := by
  rw [extended]
  split
  · rename_i ok
    rw [if_pos ok] at status
    exact r.accept h hit n link rd status input field
  rename_i bad
  rw [if_neg bad] at status
  exact r.reject h hit n link status

private theorem Reader.check (r : Reader text start site byte take)
    (h : Caller domain v pc p len) (hit : Link.AtPC text domain s fuel (site+26) w a)
    (n : Nested layout domain v pc u m w a) (link : u 1 = address (start+161))
    (rd : u 8 = v 12) (dst : w 8 = base v+40) (input : OperandReader (v 12) p len a bs)
    (field : readLE a 1 (base v+40) = b.toNat) :
    OperandStep text domain s v pc p len m (extended (b::bs)) := by
  have regs (op : Alu) : Nested layout domain v pc u m (Hash.checked op w b.toNat) a := by
    unfold Hash.checked
    iterate 3 refine Nested.write ?_ _ _ (by decide)
    exact n
  have back : Link.AtPC text domain s (fuel+3) (site+29) (Hash.checked rv w b.toNat) a := by
    have := h.room
    have := h.top
    have := h.fits 2
    apply hit.then_segment r.leaf.toImage (by decide)
    rw [r.code.check, dst, show rv.plus (base v+40) 0 = base v+40 from Nat.mod_eq_of_lt (by omega)]
    exact Link.Reaches.load (fun i lo hi => h.stack i (by omega) (by omega)) field
      (Link.Reaches.tail _ _ _ _)
  exact r.checked h back (regs rv) link rd input field
    ((checked_value rv w b.toNat).trans (count_minimal b))

theorem Reader.extra (r : Reader text start site byte take)
    (h : Caller domain v pc p len) (hit : Link.AtPC text domain s fuel (site+21) w a)
    (n : Nested layout domain v pc u m w a) (link : u 1 = address (start+161))
    (rd : u 8 = v 12) (dst : w 8 = base v+40) (reader : w 9 = v 12)
    (input : OperandReader (v 12) p len a bs) :
    OperandStep text domain s v pc p len m (extended bs) := by
  have setup := r.code.second rv w
  rw [Replay.direct_call r.code.extra] at setup
  have call := hit.then_tail r.leaf.toImage (by decide) setup
  have args : Nested layout domain v pc u m (put (second rv w) 1 (address (site+25))) a := by
    unfold second
    iterate 3 refine Nested.write ?_ _ _ (by decide)
    exact n
  have ptr : rv.plus (w 9) 0 = v 12 := by rw [reader]; exact Nat.mod_eq_of_lt (h.fits 12)
  have count : rv.plus (w 8) 0 = base v+40 := by
    rw [dst]; exact Nat.mod_eq_of_lt (by have := h.top; have := h.fits 2; omega)
  obtain ⟨t, abi, live, status, back, rest⟩ := args.byte r.leaf call (next := site+25) rfl
    ptr count (layout.outer h (by decide)) h input
  have test := r.code.ok t
  cases bs with
  | nil =>
    have zero : t 10 = 0 := status
    rw [if_pos zero] at test
    exact r.reject h (back.then_tail r.leaf.toImage (by decide) test) live link zero
  | cons b tail =>
    have one : t 10 = 1 := status
    rw [if_neg (by omega)] at test
    exact r.check h (back.then_tail r.leaf.toImage (by decide) test) live link rd
      ((abi 8 rfl).trans dst) rest (read_store _ _ _ _ b.toNat_lt)

end Hash

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch

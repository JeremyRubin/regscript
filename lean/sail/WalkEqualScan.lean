import WalkEqualTag

/-! Complete the packed equality scan at the walk caller. The
  special header 0xcf is handled before the operand switch. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Equality

variable {domain : Nat → Prop} {v u w : Registers} {pc p len start site byte take fuel : Nat}
  {m a : RAM} {s : Cpu} {text : List Nat} {bs : List UInt8} {b tag : UInt8}

def scan : List UInt8 → Option Wire.Frame
  | [] => none
  | tag :: tail => tagged tag tail

theorem span_eq (k : Nat) (bs : List UInt8) :
    Wire.span k bs = if k ≤ bs.length then some (bs.take k, bs.drop k) else none := by
  simp only [Wire.span, List.length_take, show min k bs.length = k ↔ k ≤ bs.length by omega]

theorem scan_eq (ordinary : b ≠ 0xcf) :
    ReleaseEqualFields.frame b bs = scan bs := by
  cases bs with
  | nil => simp [ReleaseEqualFields.frame, ordinary, scan]
  | cons tag tail =>
    by_cases scalar : tag.toNat < 128
    · simp [ReleaseEqualFields.frame, ordinary, scalar, scan, tagged]
    by_cases escape : tag = 255
    · subst tag
      cases tail with
      | nil => simp [ReleaseEqualFields.frame, ordinary, scan, tagged, longLiteral]
      | cons n rest =>
        by_cases small : n.toNat < 127
        · simp [ReleaseEqualFields.frame, ordinary, scan, tagged, longLiteral, small]
        by_cases fits : n.toNat ≤ rest.length <;>
          simp [ReleaseEqualFields.frame, ordinary, scan, tagged, longLiteral, small,
            literal, span_eq, fits]
    by_cases fits : tag.toNat-128 ≤ tail.length <;>
      simp [ReleaseEqualFields.frame, ordinary, scalar, escape, scan, tagged, literal, span_eq, fits]

theorem Reader.read (r : Reader text start site byte take) (h : Caller domain v pc p len)
    (hit : Link.AtPC text domain s fuel site u a)
    (frame : Frame domain v pc u a) (link : u 1 = address (start+523))
    (input : OperandReader (v 12) p len a bs) (same : Outside v a m)
    (rd : u 10 = v 12) (output : u 11 = base v+24) :
    OperandStep text domain s v pc p len m (scan bs) := by
  obtain ⟨n, data, next⟩ := layout.push r.code.push r.leaf.toImage hit frame h same input
  let w := put u 2 (layout.bottom v)
  have setup := r.code.first rv w
  rw [Replay.direct_call r.code.tag] at setup
  have call := next.then_tail r.leaf.toImage (by decide) setup
  have args : Nested layout domain v pc u m (put (first rv w) 1 (address (site+8)))
      (layout.saved v u a) := by
    unfold first
    iterate 3 refine Nested.write ?_ _ _ (by decide)
    exact n
  have reader : rv.plus (w 10) 0 = v 12 := by
    change rv.plus (u 10) 0 = v 12
    rw [rd]; exact Nat.mod_eq_of_lt (h.fits 12)
  have ptr : rv.plus (w 11) 0 = base v+24 := by
    change rv.plus (u 11) 0 = base v+24
    rw [output]
    exact Nat.mod_eq_of_lt (by have := h.top; have := h.fits 2; omega)
  obtain ⟨t, abi, live, status, back, rest⟩ := args.byte r.leaf call (next := site+8)
    rfl rd output (layout.outer h (by decide)) h data
  have test := r.code.test t
  cases bs with
  | nil =>
    have zero : t 10 = 0 := status
    rw [if_pos zero] at test
    exact r.finish h (back.then_tail r.leaf.toImage (by decide) test) live link zero
  | cons tag tail =>
    have one : t 10 = 1 := status
    rw [if_neg (by omega)] at test
    exact r.classify h (back.then_tail r.leaf.toImage (by decide) test) live link rest
      ((abi 8 rfl).trans reader) ((abi 9 rfl).trans ptr) (read_store _ _ _ _ tag.toNat_lt)

theorem Reader.run (r : Reader text start site byte take) :
    Parses text (start+519) bs (scan bs) := by
  intro domain s fuel pc p len v w a m hit frame h input same rd
  have setup := r.code.args rv w
  rw [Replay.direct_call r.code.call] at setup
  have call := hit.then_tail r.leaf.toImage (by decide) setup
  have live : Frame domain v pc (put (args rv w) 1 (address (start+523))) a := by
    unfold args
    iterate 3 refine Frame.write ?_ _ _ (by decide)
    exact frame
  refine r.read h call live rfl input same ?_ ?_
  · change rv.plus (w 12) 0 = v 12
    rw [rd]; exact Nat.mod_eq_of_lt (h.fits 12)
  change rv.plus (w 2) 24 = base v+24
  rw [frame.sp]; exact Nat.mod_eq_of_lt (by have := h.top; have := h.fits 2; omega)

theorem Reader.rule (r : Reader text start site byte take)
    (family : b.toNat / 16 = 12) (ordinary : b ≠ 0xcf) : Special text start b bs := by
  obtain ⟨loop, c, d, e, branch⟩ := no_control (b := b) (by rw [family]; decide)
  constructor
  · rw [handler, if_neg loop, if_neg (no_extended (by rw [family]; decide) ordinary), family]; rfl
  intro dir current depth
  have eq : ReleaseRange.physical Extensions.reader dir current depth b bs = ReleaseEqualFields.frame b bs := by
    have mem : b.toNat / 16 ∈ [0, 4, 7, 9, 10, 12, 15] := by rw [family]; decide
    rw [ReleaseRange.physical, Extensions.reader, ordinary_opcode mem ordinary]
    simp only [Extensions.Packing.scan_ordinary mem, family]
    cases ok : ReleaseEqualFields.frame b bs <;>
      simp [ReleaseControl.frame, family, c, d, e, branch, ok] <;> rfl
  rw [eq, scan_eq ordinary, family]
  exact r.run

end Equality

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch

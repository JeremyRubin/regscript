import WalkBankCursor

/-! Resolve both selector parities and prove the compiled XOR and
  zero test implement the release bank equality check. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Bank

variable {domain : Nat → Prop} {v u w t : Registers} {pc p len start site byte take word cursor fuel : Nat}
  {m a z : RAM} {s : Cpu} {text : List Nat} {bs banks wire : List UInt8} {b k age : UInt8}
  {d id dst selector arg : Nat}
  {slot offset next resultPC : Nat} {tail : Option Bytes}

private theorem equal (b : UInt8) (bound : id < 256) :
    rv.ltU (rv.xor (rv.signed 32 b.toNat) id) 1 = if b = id.toUInt8 then 1 else 0 := by
  have val : id.toUInt8.toNat = id := Nat.mod_eq_of_lt bound
  have bv := b.toNat_lt
  have iff : (b.toNat ^^^ id) < 1 ↔ b = id.toUInt8 := by
    rw [← UInt8.toNat_inj, val]
    constructor
    · intro lt
      have eq : (b.toNat ^^^ id) = 0 := by omega
      have also := congrArg (fun j => j ^^^ id) eq
      simpa [Nat.xor_assoc] using also
    intro eq
    rw [eq, Nat.xor_self]
    decide
  change sltu ((sx 32 b.toNat) ^^^ id) 1 = _
  simp only [sltu, sx, if_pos (show b.toNat < 2^(32-1) by omega), iff]

theorem Reader.compare (r : Reader text start site byte take word cursor)
    (h : Caller domain v pc p len) (hit : Link.AtPC text domain s fuel (site+62) w a)
    (n : Nested layout domain v pc u m w a) (link : u 1 = address (start+423))
    (input : OperandReader (v 12) p len a bs)
    (got : readLE a 4 (layout.bottom v+4) = b.toNat) (want : readLE a 1 (layout.bottom v+15) = id) :
    Step text domain s v pc p len m wire (if b = id.toUInt8 then some bs else none) := by
  obtain ⟨lo, hi, limit⟩ := scratch h
  have := h.room
  have fits : id < 256 := want ▸ read_fits a 1 (layout.bottom v+15)
  let t := result rv w b.toNat id
  have next : Link.AtPC text domain s (fuel+5) (site+73) t a := by
    apply hit.then_segment r.exit_.image (by decide)
    rw [r.relative.compare, n.sp,
      show rv.plus (layout.bottom v) 4 = layout.bottom v+4 from Nat.mod_eq_of_lt (by omega),
      show rv.plus (layout.bottom v) 15 = layout.bottom v+15 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun i l g => h.stack i (by omega) (by omega)) got ?_
    refine Link.Reaches.load (fun i l g => h.stack i (by omega) (by omega)) want ?_
    exact Link.Reaches.tail _ _ _ _
  have live : Nested layout domain v pc u m t a := by
    unfold t result
    iterate 4 refine Nested.write ?_ _ _ (by decide)
    exact n
  have value : t 10 = if b = id.toUInt8 then 1 else 0 := equal b fits
  apply r.finish h next live link
  rw [value]
  split
  · exact ⟨rfl,input⟩
  rfl

theorem Reader.lookup (r : Reader text start site byte take word cursor)
    (h : Caller domain v pc p len) (hit : Link.AtPC text domain s fuel cursor w a)
    (n : Nested layout domain v pc u m w a) (link : u 1 = address (start+423))
    (fields : Bindings domain v m d banks) (input : OperandReader (v 12) p len a bs)
    (pool : w 10 = d) (src : w 11 = rv.signed 32 selector)
    (out : w 13 = layout.bottom v+4) (skip : w 14 = 0) (back : w 1 = address (site+61))
    (want : readLE a 1 (layout.bottom v+15) = id) :
    Step text domain s v pc p len m wire
      (if selector ≠ 0 ∧ banks[(selector-1)/2]? = some id.toUInt8 then some bs else none) := by
  by_cases nz : selector ≠ 0
  · obtain ⟨live, savedPool, step⟩ := r.count hit n fields pool src nz
    by_cases valid : selector ≤ 2*banks.length
    · rw [if_pos valid] at step
      have inside : (selector-1)/2 < banks.length := by omega
      let b := banks[(selector-1)/2]
      have found : banks[(selector-1)/2]? = some b := List.getElem?_eq_getElem inside
      obtain ⟨t, active, next⟩ := r.bind h step live fields savedPool src out skip back nz valid found
      have := h.reader
      have := h.bytes
      obtain ⟨_, _, _⟩ := scratch h
      have got : readLE (storeLE a 4 (layout.bottom v+4) b.toNat) 4 (layout.bottom v+4) =
          b.toNat := read_store _ _ _ _ (by have := b.toNat_lt; omega)
      have saved : readLE (storeLE a 4 (layout.bottom v+4) b.toNat) 1 (layout.bottom v+15) =
          id := (read_disjoint _ _ _ _ _ _ (by omega)).trans want
      have data : OperandReader (v 12) p len (storeLE a 4 (layout.bottom v+4) b.toNat) bs :=
        input.keep fun i region => store_outside _ _ _ _ _ (by omega)
      simp only [found, and_iff_right nz, Option.some.injEq]
      exact r.compare h next active link data got saved
    rw [if_neg valid] at step
    rw [if_neg (by rw [List.getElem?_eq_none (by omega)]; simp)]
    exact r.miss h step live link back
  have zero : selector = 0 := by omega
  rw [if_neg (fun ok => nz ok.1)]
  obtain ⟨_, code⟩ := r.cursor
  have test := code.nonzero w
  rw [if_pos (show w 11 = 0 by rw [src,zero]; rfl)] at test
  exact r.miss h (hit.then_tail r.exit_.image (by decide) test) n link back

end Bank

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch

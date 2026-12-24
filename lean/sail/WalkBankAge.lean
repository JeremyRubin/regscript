import WalkBankRelative

/-! Check the age tag dispatch and all four operand lengths. The
  one-byte extension has no output slot, whereas the long distance
  call returns directly to the shared epilogue. -/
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

theorem Reader.shortAge (r : Reader text start site byte take word cursor)
    (h : Caller domain v pc p len) (hit : Link.AtPC text domain s fuel (site+34) w a)
    (n : Nested layout domain v pc u m w a) (link : u 1 = address (start+575))
    (input : OperandReader (v 12) p len a bs) (rd : w 8 = v 12) :
    Step text domain s v pc p len m wire bs.tail? := by
  have call := r.code.skip rv w
  rw [Replay.direct_call r.code.take] at call
  have first := hit.then_tail r.exit_.image (by decide) call
  let t := put (skip rv w) 1 (address (site+39))
  have live : Nested layout domain v pc u m t a := by
    unfold t skip
    iterate 4 refine Nested.write ?_ _ _ (by decide)
    exact n
  have reader : t 10 = v 12 := by
    change rv.plus (w 8) 0 = _
    rw [rd]; exact Nat.mod_eq_of_lt (h.fits 12)
  obtain ⟨j, abi, out⟩ := operand_skip r.take first (pc := site+39) (k := 1)
    rfl reader rfl rfl h.header input
  cases bs with
  | nil =>
    rw [if_neg (by decide)] at out
    have last := out.2.then_tail r.exit_.image (by decide) (r.code.back j)
    exact r.finish h last (live.resume abi) link out.1
  | cons x xs =>
    rw [if_pos (by simp)] at out
    have last := out.2.1.then_tail r.exit_.image (by decide) (r.code.back j)
    exact r.finish h last ((live.resume abi).advance h) link ⟨out.1, out.2.2⟩

theorem Reader.farAge (r : Reader text start site byte take word cursor)
    (h : Caller domain v pc p len) (hit : Link.AtPC text domain s fuel (site+69) w a)
    (n : Nested layout domain v pc u m w a) (link : u 1 = address (start+575))
    (input : OperandReader (v 12) p len a bs) (rd : w 8 = v 12) :
    Step text domain s v pc p len m wire ((ReleaseBatch.u32 bs).map Prod.snd) := by
  have read := r.wordRead h hit n input rd (by decide) r.code.distance r.code.read
  obtain ⟨t, z, _, _, live, _, status, back, more⟩ := read
  apply r.finish h back live link
  cases parsed : ReleaseBatch.u32 bs with
  | none =>
    rw [parsed] at status
    exact status
  | some x =>
    obtain ⟨arg, rest⟩ := x
    rw [parsed] at status
    exact ⟨status, (more arg rest parsed).1⟩

theorem Reader.otherAge (r : Reader text start site byte take word cursor)
    (h : Caller domain v pc p len) (hit : Link.AtPC text domain s fuel (site+40) w a)
    (n : Nested layout domain v pc u m w a) (link : u 1 = address (start+575))
    (fields : Bindings domain v m d banks) (input : OperandReader (v 12) p len a bs)
    (rd : w 8 = v 12) (machine : w 9 = v 10) (want : readLE a 1 (layout.bottom v+15) = id)
    (value : w 10 = age.toNat) (other : ¬ (240 ≤ age.toNat ∧ age.toNat ≤ 247)) :
    Step text domain s v pc p len m wire (extension banks id age bs) := by
  have far := r.code.far rv w
  let t := put w 11 (rv.plus 0 255)
  have live : Nested layout domain v pc u m t a := n.write 11 _ (by decide)
  have eq : w 10 = t 11 ↔ age = 255 := by
    rw [value, ← UInt8.toNat_inj]; rfl
  dsimp only at far
  unfold extension
  rw [if_neg other]
  by_cases maxAge : age = 255
  · rw [if_pos (eq.mpr maxAge)] at far
    rw [if_neg (by rw [maxAge]; decide), if_pos maxAge]
    exact r.farAge h (hit.then_tail r.exit_.image (by decide) far) live link input rd
  rw [if_neg (mt eq.mp maxAge)] at far
  have next := hit.then_tail r.exit_.image (by decide) far
  have rel := r.code.relative rv t
  have same : t 10 = put t 11 (rv.plus 0 248) 11 ↔ age = 248 := by
    rw [← UInt8.toNat_inj, ← value]; rfl
  dsimp only at rel
  have now := live.write 11 (rv.plus 0 248) (by decide)
  by_cases relative : age = 248
  · rw [if_neg (fun ne => ne (same.mpr relative))] at rel
    rw [if_pos relative]
    exact r.relativeScan h (next.then_tail r.exit_.image (by decide) rel) now link
      fields input rd machine want
  rw [if_pos (mt same.mp relative)] at rel
  rw [if_neg relative, if_neg maxAge]
  exact r.ok h (next.then_tail r.exit_.image (by decide) rel) now link input

theorem Reader.extensionScan (r : Reader text start site byte take word cursor)
    (h : Caller domain v pc p len) (hit : Link.AtPC text domain s fuel (site+30) w a)
    (n : Nested layout domain v pc u m w a) (link : u 1 = address (start+575))
    (fields : Bindings domain v m d banks) (input : OperandReader (v 12) p len a bs)
    (rd : w 8 = v 12) (machine : w 9 = v 10) (want : readLE a 1 (layout.bottom v+15) = id)
    (tag : readLE a 1 (layout.bottom v+14) = age.toNat) :
    Step text domain s v pc p len m wire (extension banks id age bs) := by
  let t := aged rv w age.toNat
  have live : Nested layout domain v pc u m t a := by
    unfold t aged
    iterate 3 refine Nested.write ?_ _ _ (by decide)
    exact n
  have eq : t 11 = t 12 ↔ 240 ≤ age.toNat ∧ age.toNat ≤ 247 :=
    (show ∀ i : Fin 256, rv.mask i.val 248 = rv.plus 0 240 ↔
      240 ≤ i.val ∧ i.val ≤ 247 by decide +kernel) age.toFin
  have next : Link.AtPC text domain s (fuel+4) (if t 11 ≠ t 12 then site+40 else site+34) t a := by
    obtain ⟨_, _, _⟩ := scratch h
    have := h.room
    apply hit.then_segment r.exit_.image (by decide)
    rw [r.code.short, n.sp,
      show rv.plus (layout.bottom v) 14 = layout.bottom v+14 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun i lo hi => h.stack i (by omega) (by omega)) tag ?_
    dsimp only
    unfold t
    split <;> exact Link.Reaches.tail _ _ _ _
  by_cases small : 240 ≤ age.toNat ∧ age.toNat ≤ 247
  · rw [if_neg (fun ne => ne (eq.mpr small))] at next
    rw [extension, if_pos small]
    exact r.shortAge h next live link input rd
  rw [if_pos (mt eq.mp small)] at next
  exact r.otherAge h next live link fields input rd machine want rfl small

theorem Reader.ageScan (r : Reader text start site byte take word cursor)
    (h : Caller domain v pc p len) (hit : Link.AtPC text domain s fuel (site+25) w a)
    (n : Nested layout domain v pc u m w a) (link : u 1 = address (start+575))
    (fields : Bindings domain v m d banks) (input : OperandReader (v 12) p len a bs)
    (rd : w 8 = v 12) (machine : w 9 = v 10) (want : readLE a 1 (layout.bottom v+15) = id) :
    Step text domain s v pc p len m wire
      (match (generalizing := false) bs with | [] => none | age::rest => extension banks id age rest) := by
  have read := r.test (wire := wire) h link r.code.age
    (r.byteRead h hit n input rd (by decide) r.code.age)
  cases bs with
  | nil => exact read
  | cons age rest =>
    obtain ⟨t, z, _, saved, live, same, next, data, value⟩ := read
    have old : readLE z 1 (layout.bottom v+15) = id :=
      (read_same _ _ fun i l g => same i (by omega) (by omega) (by omega)).trans want
    exact r.extensionScan (age := age) h next live link fields data
      ((saved 8 (by decide) rfl).trans rd) ((saved 9 (by decide) rfl).trans machine) old value

end Bank

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch

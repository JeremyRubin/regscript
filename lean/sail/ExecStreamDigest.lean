import ExecStreamDigestRequest

/-! The implicit IV branch passes the prepared vector to the installed
  digest callback. Its output is exactly 32 bytes, independently of
  the requested truncation applied later by the writer. -/
namespace RegScript.RV64.SailProof.ExtensionOp.Stream

noncomputable section

open Verifier SegmentOp

set_option maxRecDepth 16384
set_option maxHeartbeats 1200000

variable {domain : Nat → Prop} {text : List Nat} {s : Cpu} {m a z : RAM} {v w t u : Registers}
  {start fuel sp ptr i n p table : Nat} {svc : Link.Services} {x : Bytes} {parts : List Bytes}
  {framed : Bool}

theorem DigestCode.run (code : DigestCode (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+455) w m)
    (stack : Mapped domain 3800 (w 2)) (room : w 2+3800 < 2^64)
    (count : w 18 = parts.length) (bound : parts.length ≤ 64) (size : w 11 = 8*parts.length)
    (framing : rv.mask (w 15) 1 = framed.toNat)
    (data : Descriptors domain m (w 2+192) parts (fun p len => p+len ≤ w 2 ∨ w 2+3800 ≤ p))
    (mapped : Mapped domain 352 (w 8)) (fits : w 8+352 ≤ 2^64)
    (field : readLE m 8 (w 8+8) = table) (slots : Mapped domain 72 table)
    (limit : table+72 ≤ 2^64) (context : readLE m 8 table = svc.user)
    (target : readLE m 8 (table+40) = address svc.digestPC)
    (away : table+72 ≤ w 2 ∨ w 2+3800 ≤ table)
    (good : svc.context.sha256 = Hash.sha256) :
    Link.ThroughServices text domain svc (fun back =>
      ∃ t a n, Link.AtPC text domain back n (start+519) t a ∧ Restores w t ∧ t 13 = 32 ∧
        SourceOp.Borrow domain a (w 2+17) (Hash.sha256
          ((if framed then Extensions.StreamingSha.frameParts parts else parts).flatten)) ∧
        ∀ i, (i < w 2+17 ∨ w 2+49 ≤ i) → (i < w 2+1240 ∨ w 2+3800 ≤ i) → a i = m i) s := by
  let v := tableRegs w table (address svc.digestPC)
  have entry : Link.AtPC text domain s (fuel+3) (start+458) v m := by
    apply hit.then_segment image (by decide)
    rw [code.table, show rv.plus (w 8) 8 = w 8+8 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun i lo hi => mapped i (by omega) (by omega)) field ?_
    rw [show rv.plus table 40 = table+40 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun i lo hi => slots i (by omega) (by omega)) target ?_
    rw [if_neg (show address svc.digestPC ≠ 0 by unfold address origin; omega)]
    exact Link.Reaches.tail _ _ _ _
  have held : Preserved w v := Preserved.trans
    (.put_reg w 10 table rfl) (.put_reg _ 14 _ rfl)
  obtain ⟨q, a, ticks, ready, keep, user, pc, out, length, args, same⟩ :=
    Digest.request code image entry stack room rfl count bound size framing data rfl slots
      limit context away
  have word : address svc.digestPC < 2^64 := by
    rw [← target]
    exact read_fits _ _ _
  let u := put q 1 (address (start+551))
  have call : Link.AtPC text domain s (ticks+1) svc.digestPC u a := by
    apply ready.then_segment image (by decide)
    rw [code.invoke, pc, show v 14 = address svc.digestPC from rfl,
      target_aligned word (by unfold address origin; omega), dispatch_zero]
    exact Link.Reaches.tail _ _ _ _
  let vector := if framed then Digest.pairs parts else parts
  have service := Link.ServiceCall.digest (h := svc) (domain := domain) (w := u) (m := a)
    (parts := vector) (pc := start+551) rfl user length args
  have message : vector.flatten =
      (if framed then Extensions.StreamingSha.frameParts parts else parts).flatten := by
    cases framed
    · rfl
    exact Digest.pairs.flatten _
  rw [show u 13 = w 2+17 from out, good, message, Hash.sha256_length,
    decide_eq_true (by decide)] at service
  refine .call call service ?_
  intro back t z state memory saved status writes
  have check : Link.AtPC text domain back 1 (start+552) t z := by
    apply image.segment (by decide) state memory
    rw [code.result, status, if_neg (by decide)]
    exact Link.Reaches.tail _ _ _ _
  refine .done ⟨_, z, _, check.then_tail image (by decide) (code.size rv t), ?_, rfl,
    writes.borrow (by omega) (fun k lo hi => stack k (by omega) (by omega))
      (Hash.sha256_length _), fun i dst scratch => (writes.1 i dst).trans (same i scratch)⟩
  intro i link silent
  have ne : i ≠ 13 := by rintro rfl; contradiction
  have fixed := saved i link silent
  rw [sizeRegs, put, if_neg ne, fixed]
  unfold u
  rw [put, if_neg link]
  exact (held.trans keep) i silent

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ExtensionOp.Stream

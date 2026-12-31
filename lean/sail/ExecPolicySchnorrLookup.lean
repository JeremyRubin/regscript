import ExecPolicySchnorrClaim

/-! The selector below 14 is always a register. The lookup returns
  its span in the policy frame without overwriting the saved verdict. -/
namespace RegScript.RV64.SailProof.PolicyOp.Schnorr

noncomputable section

set_option maxRecDepth 4096
set_option maxHeartbeats 600000

variable {domain : Nat → Prop} {s : Cpu} {v w t : Registers} {m : RAM}
  {text : List Nat} {pc policy source fuel : Nat} {bit : Bool} {xs : Bytes}

theorem ClaimCode.run (code : ClaimCode (loadLinked text 0) policy source)
    (layout : Layout (loadLinked text 0) policy) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (policy+1007) w m)
    (live : Active domain v w pc m) (small : v 13 < 14) (room : v 10+352 ≤ 2^64)
    (value : readLE m 1 (base v+543) = bit.toNat)
    (resolve : ∀ {u n}, SourceOp.Args u (policy+1012) (v 13).toUInt8 →
      u 10 = v 10 → u 12 = base v+544 → Link.AtPC text domain s n source u m →
      SourceOp.Reads text domain s u (policy+1012) m (some xs)) :
    ∃ a, (∀ i, i < base v+544 ∨ base v+560 ≤ i → a i = m i) ∧
      Answer text domain s v pc a (xs == ReleaseWords.predicate bit) := by
  let u := put (claimArgs rv w) 1 (address (policy+1012))
  have := live.stack.top
  have := live.stack.fits 2
  have machine : u 10 = v 10 := by
    change rv.plus (w 8) 0 = _
    rw [live.machine]
    exact Nat.mod_eq_of_lt (live.stack.fits 10)
  have dst : u 12 = base v+544 := by
    change rv.plus (w 2) 544 = _
    rw [live.sp]
    exact Nat.mod_eq_of_lt (by omega)
  have args : SourceOp.Args u (policy+1012) (v 13).toUInt8 := by
    refine ⟨rfl, code.room, ?_, by omega, by omega⟩
    change rv.mask (w 9) 255 = _
    rw [live.dest]
    exact (show ∀ i : Fin 14, rv.mask i.val 255 = i.val.toUInt8.toNat by decide) ⟨_,small⟩
  have entry : Active domain v u pc m := by
    refine ⟨?_, live.machine, live.dest, live.kind, live.reader⟩
    unfold u claimArgs
    iterate 4 refine Frame.put ?_ _ _ (by decide)
    exact live.toFrame
  have setup := code.setup rv w
  rw [Replay.direct_call code.target] at setup
  obtain ⟨p,⟨fuel2,t,kept,one,back⟩,bytes,clear⟩ :=
    resolve args machine dst (hit.then_tail image (by decide) setup)
  let a := SourceOp.output u p xs.length m
  have same (i : Nat) (away : i < base v+544 ∨ base v+560 ≤ i) : a i = m i :=
    SourceOp.output.keep (by omega)
  have active : Active domain v t pc a := entry.keep kept (fun i lo _ => same i (by omega))
  have := bytes.room
  have fields := SourceOp.output.fields (v := u) (m := m)
    (show p < 2^64 by omega) (show xs.length < 2^64 by omega)
  rw [dst] at fields
  rw [machine] at clear
  have span : Pair.Span domain v a 544 p xs := ⟨fields.1,fields.2,bytes,clear⟩
  have stored : readLE a 1 (base v+543) = bit.toNat :=
    (read_same _ _ (fun i lo hi => same i (by omega))).trans value
  let r := put (put t 11 1) 10 0
  have current : Active domain v r pc a :=
    active.keep ((Preserved.put_reg _ _ _ rfl).trans (.put_reg _ _ _ rfl)) (fun _ _ _ => rfl)
  have step := code.status t
  rw [one] at step
  have next : Link.AtPC text domain s (fuel2+3) (policy+1015) r a :=
    back.then_tail image (by decide) step
  exact ⟨a,same,code.check layout image next current rfl span stored⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.Schnorr

import Zstd.Build.ScatterCopy

/-! One frequency accounts for a run of repeated writes. Preserve the
    remainder of the same walk for the next symbol, and compose effects
    in RAM in the order of the wire model's zip. -/
namespace RegScript.RV64.SailProof.ZstdOp.Build

open Verifier ZstdFse

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 600000

/-- No starting position is required if no positive symbols remain.
    In particular, all slots may have been reserved for rare symbols. -/
def ScatterOrder (log high pos left cap : Nat) (slots : List Nat) : Prop :=
  left ≠ 0 → pos < high ∧ walk log high pos left cap = some slots

variable {domain : Nat → Prop} {w t : Registers} {log high symbol fuel : Nat}
  {s : Cpu} {m : RAM} {freq : List Int} {cap : Nat} {slots tail : List Nat}

private theorem place_cons (w : Registers) (p x : Nat) (slots xs : List Nat) (m : RAM) :
    place w ((p :: slots).zip (x :: xs)) m =
      place w (slots.zip xs) (storeLE m 1 (sym w p) x) := rfl

private theorem ScatterState.repeat (reg : ScatterState w t log high symbol)
    (hit : Link.AtPC text domain s fuel (ZstdPC.buildFse+44) t m) (h : Frame domain w log freq)
    (data : Frequencies w m freq) (small : symbol < 53) (limit : high ≤ 2^log)
    (count : t 7 ≤ 512) (copies : Nat) (left : t 28 + (copies+1) = t 7)
    (order : ScatterOrder log high (t 17) (copies+1+tail.length) cap slots) :
    ∃ k u a rem rest, k + 3*rem ≤ 5*(copies+1) + 3*cap ∧
      Link.AtPC text domain s (fuel+k) (ZstdPC.buildFse+52) u a ∧
      Frequencies w a freq ∧ ScatterState w u log high symbol ∧
      ScatterOrder log high (u 17) tail.length rem rest ∧
      place w (rest.zip tail) a =
        place w (slots.zip (List.replicate (copies+1) symbol ++ tail)) m := by
  induction copies generalizing t fuel m cap slots with
  | zero =>
    obtain ⟨below, walk⟩ := order (by omega)
    rw [show 0+1+tail.length = tail.length+1 by omega] at walk
    obtain ⟨k,u,rem,rest,cost,eq,hit',data',reg',_,_,safe,next⟩ :=
      reg.copy hit h data small (by omega) limit below walk
    rw [if_neg (by omega)] at hit'
    refine ⟨k,u,_,rem,rest,by omega,hit',data',reg',fun _ => ⟨safe,next⟩,?_⟩
    rw [eq]; rfl
  | succ copies ih =>
    obtain ⟨below, walk⟩ := order (by omega)
    rw [show copies.succ+1+tail.length = copies+1+tail.length+1 by omega] at walk
    obtain ⟨k,u,rem,rest,cost,eq,hit',data',reg',same,advance,safe,next⟩ :=
      reg.copy hit h data small (by omega) limit below walk
    rw [if_pos (by omega)] at hit'
    obtain ⟨j,v,a,cap',slots',cost',done,data'',reg'',tailOrder,result⟩ :=
      ih reg' hit' data' (by omega) (by omega)
        (cap := rem) (slots := rest) (fun _ => ⟨safe,next⟩)
    refine ⟨k+j,v,a,cap',slots',by omega,?_,data'',reg'',tailOrder,?_⟩
    · rw [← Nat.add_assoc]; exact done
    rw [eq, List.replicate_succ, List.cons_append, place_cons]
    exact result

/-- The load has already tested the signed halfword. A positive count
    takes the clear and exit instructions around the inner loop. -/
theorem ScatterState.copies (reg : ScatterState w t log high symbol)
    (h : Frame domain w log freq) (data : Frequencies w m freq)
    (small : symbol < 53) (limit : high ≤ 2^log)
    {n : Nat} (count : n ≤ 512) (word : n ≠ 0 → t 7 = n)
    (hit : Link.AtPC text domain s fuel (if n = 0 then ZstdPC.buildFse+37 else ZstdPC.buildFse+43) t m)
    (order : ScatterOrder log high (t 17) (n+tail.length) cap slots) :
    ∃ k u a rem rest, k + 3*rem ≤ 2 + 5*n + 3*cap ∧
      Link.AtPC text domain s (fuel+k) (ZstdPC.buildFse+37) u a ∧
      Frequencies w a freq ∧ ScatterState w u log high symbol ∧
      ScatterOrder log high (u 17) tail.length rem rest ∧
      place w (rest.zip tail) a =
        place w (slots.zip (List.replicate n symbol ++ tail)) m := by
  cases n with
  | zero =>
    rw [if_pos rfl] at hit
    rw [Nat.zero_add] at order
    exact ⟨0,t,m,cap,slots,by omega,hit,data,reg,order,rfl⟩
  | succ n =>
    rw [if_neg (Nat.succ_ne_zero _)] at hit
    have ready := hit.then_tail verifier_image (by decide) (zstd_build_scatter.clear rv t)
    let r := put t 28 (rv.plus 0 0)
    have cleared : ScatterState w r log high symbol := by
      apply reg.keep
      intro i free
      simp at free
      rw [show r i = t i from if_neg (by omega)]
    have same : r 7 = n+1 := word (Nat.succ_ne_zero _)
    have zero : r 28 = 0 := rfl
    obtain ⟨k,u,a,rem,rest,cost,done,result⟩ :=
      cleared.repeat ready h data small limit (by omega) n (by omega) order
    have exit := done.then_tail verifier_image (by decide) (zstd_build_scatter.done rv u)
    refine ⟨1+k+1,u,a,rem,rest,by omega,?_,result⟩
    rw [← Nat.add_assoc, ← Nat.add_assoc]
    exact exit

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Build

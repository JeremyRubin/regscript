import ExecHashChainRead

/-! The indexed selector borrows one byte from the resolved register.
  Resident verification has no external read callback. -/
namespace RegScript.RV64.SailProof.HashOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1400000

open Verifier

variable {domain : Nat → Prop} {v w : Registers} {s : Cpu} {m : RAM} {text : List Nat}
  {pc start fuel byte source take segments p len : Nat} {xs tail : Bytes}
  {seed digit stop packed : UInt8}

theorem ChainReadCode.lookupDigit {i workspace : Nat}
    (code : ChainReadCode (loadLinked text 0) start byte source take segments)
    (layout : Layout (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+209) w m) (live : Active domain v w pc m)
    (room : v 10+64 < 2^64) (machine : Mapped domain 65 (v 10))
    (slot : readLE m 8 (v 10) = workspace)
    (ws : workspace < 2^64) (mapped : Mapped domain 8 workspace)
    (resident : readLE m 8 workspace = 0) (ordinal : readLE m 1 (v 10+64) = i)
    (ptr : readLE m 8 (base v+1208) = p) (size : readLE m 8 (base v+1216) = xs.length)
    (value : SourceOp.Borrow domain m p xs) :
    match xs[i]? with
    | none => PolicyOp.Answer text domain s v pc m false
    | some b =>
      ∃ n t, Active domain v t pc m ∧ t 19 = b.toNat ∧
        Link.AtPC text domain s n (start+239) t m := by
  let r := put (put w 11 i) 10 xs.length
  have ready : Active domain v r pc m := (live.put 11 i (by decide)).put 10 xs.length (by decide)
  have := live.stack.top
  have next : Link.AtPC text domain s (fuel+3)
      (if i ≥ xs.length then start+337 else start+212) r m := by
    apply hit.then_segment image (by decide)
    rw [code.bound, live.machine, live.slot 1216 (by decide),
      show rv.plus (v 10) 64 = v 10+64 from Nat.mod_eq_of_lt room]
    refine Link.Reaches.load (fun k lo hi => machine k (by omega) (by omega)) ordinal ?_
    refine Link.Reaches.load (fun k lo hi => live.stack.mapped k (by omega) (by omega)) size ?_
    dsimp only
    split <;> exact Link.Reaches.tail _ _ _ _
  cases found : xs[i]? with
  | none =>
    have beyond : i ≥ xs.length := List.getElem?_eq_none_iff.mp found
    rw [if_pos beyond] at next
    exact ready.toFrame.abort layout image next
  | some b =>
    have inside := (List.getElem?_eq_some_iff.mp found).choose
    rw [if_neg (Nat.not_le_of_gt inside)] at next
    have := value.room
    let t := chainLookup rv r p workspace 0 b.toNat
    have addr : rv.plus (rv.plus p (r 11)) 0 = p + i := by
      have eq : rv.plus p (r 11) = p + i := Nat.mod_eq_of_lt (show p + i < 2^64 by omega)
      rw [eq]
      exact Nat.mod_eq_of_lt (by omega)
    have loaded : Link.AtPC text domain s (fuel+3+6) (start+239) t m := by
      apply next.then_segment image (by decide)
      rw [code.lookup, ready.slot 1208 (by decide), ready.machineAddr]
      refine Link.Reaches.load (fun k lo hi => live.stack.mapped k (by omega) (by omega)) ptr ?_
      refine Link.Reaches.load (fun k lo hi => machine k (by omega) (by omega)) slot ?_
      rw [show rv.plus workspace 0 = workspace from Nat.mod_eq_of_lt ws, addr]
      refine Link.Reaches.load mapped resident ?_
      refine Link.Reaches.load (fun k lo hi => value.mapped k (by omega) (by omega))
        (value.bytes _ _ found) ?_
      exact Link.Reaches.tail _ _ _ _
    refine ⟨_, _, ?_, rfl, loaded⟩
    unfold t chainLookup
    iterate 5 refine Active.put ?_ _ _ (by decide)
    exact ready

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.HashOp

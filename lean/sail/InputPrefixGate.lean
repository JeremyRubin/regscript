import InputPrefix
import InputPrefixCode
import RegScript.RV.Verifier.Entry

/-! Follow valid argument checks to the first witness load. Read the
  callback from the RAM left by the receipt and workspace stores. -/
namespace RegScript.RV64.SailProof.Input

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {text : List Nat} {domain : Nat → Prop} {s : Cpu} {m a : RAM}
  {r w t : Registers} {start fuel len stream wire bytes callback : Nat}

theorem clearTrace.run {p pc : Nat} (nonnull : p ≠ 0) (room : p+20 ≤ 2^64) :
    Link.Reaches domain (clearTrace rv p (.tail (address pc) r)) m
      ⟨address pc, r, Verifier.clearReceipt m p⟩ := by
  have addr (i : Nat) (small : i ≤ 16) : rv.plus p i = p + i := Nat.mod_eq_of_lt (by omega)
  rw [clearTrace, Verifier.clearReceipt, if_neg nonnull, addr 16 (by decide), addr 0 (by decide),
    addr 4 (by decide), addr 8 (by decide), addr 12 (by decide)]
  iterate 5 refine Link.Reaches.store rfl ?_
  exact Link.Reaches.tail _ _ _ _

def resetRegs (r : Registers) := put r 17 (rv.plus (r 10) 2047)
def gateRegs (r : Registers) (callback : Nat) := put (countRegs rv (resetRegs r)) 28 callback

theorem PrefixCode.initialize (code : PrefixCode (loadLinked text 0) start)
    (image : Link.Image text) (ready : Ready s r (ptr start)) (ram : Covers s m domain)
    (bounds : Verifier.Inputs r)
    (workspace : r 10 ≠ 0) (verifier : r 11 ≠ 0) :
    Link.AtPC text domain s 10 (start+10) (resetRegs r) (Verifier.initial m r) := by
  have cleared : Link.AtPC text domain s 6 (start+6) r (Verifier.clearReceipt m (r 16)) := by
    by_cases output : r 16 = 0
    · have empty : Link.AtPC text domain s 1 (start+6) r m := by
        apply image.segment (by decide) ready ram
        rw [code.output, if_pos output]
        exact Link.Reaches.tail _ _ _ _
      rw [Verifier.clearReceipt, if_pos output]
      exact empty.weaken 5
    have first : Link.AtPC text domain s 1 (start+1) r m := by
      apply image.segment (by decide) ready ram
      rw [code.output, if_neg output]
      exact Link.Reaches.tail _ _ _ _
    apply first.then_segment image (k := 5) (by decide)
    rw [code.clear]
    exact clearTrace.run output bounds.receipt
  have gate := code.workspace rv r
  rw [if_neg workspace] at gate
  have next := cleared.then_tail image (by decide) gate
  have reset : rv.plus (resetRegs r 17) 1021 = r 10+3068 := by
    have := bounds.workspace
    change ((r 10+2047)%2^64+1021)%2^64 = _
    omega
  unfold resetRegs at reset
  apply next.then_segment image (k := 3) (by decide)
  rw [code.reset, Verifier.initial, Verifier.resetWorkspace, if_neg workspace]
  dsimp only
  rw [reset, if_neg verifier]
  exact Link.Reaches.store rfl (Link.Reaches.tail _ _ _ _)

private theorem countTest (n : Nat) (ok : n = 3 ∨ n = 4) :
    ¬ rv.plus n (2^64-5) < rv.plus 0 (2^64-2) := by
  rcases ok with rfl | rfl <;> decide

private theorem countOK (w : Registers) (ok : w 13 = 3 ∨ w 13 = 4) :
    ¬ countRegs rv w 5 < countRegs rv w 6 := by
  have reduce (op : Alu) :
      (countRegs op w 5 < countRegs op w 6) = (op.plus (w 13) (2^64-5) < op.plus 0 (2^64-2)) := rfl
  rw [reduce]
  exact countTest (w 13) ok

theorem PrefixCode.gate (code : PrefixCode (loadLinked text 0) start)
    (image : Link.Image text) (ready : Ready s r (ptr start)) (ram : Covers s m domain)
    (bounds : Verifier.Inputs r)
    (args : PrefixInput domain (Verifier.initial m r) r stream len wire bytes callback) :
    Link.AtPC text domain s 17 (start+17) (gateRegs r callback) (Verifier.initial m r) := by
  have init := code.initialize image ready ram bounds args.workspace args.verifier
  have test := code.count rv (resetRegs r)
  dsimp only at test
  let t := countRegs rv (resetRegs r)
  rw [if_neg (countOK (resetRegs r) args.count)] at test
  have more := init.then_tail image (by decide) test
  have check := code.items rv t
  rw [if_neg (show t 12 ≠ 0 from args.items)] at check
  have next := more.then_tail image (by decide) check
  apply next.then_segment image (k := 2) (by decide)
  have src : rv.plus (t 11) 24 = r 11+24 := by
    change rv.plus (r 11) 24 = _
    have := bounds.verifier
    exact Nat.mod_eq_of_lt (by omega)
  rw [code.callback, src]
  refine Link.Reaches.load args.slot args.auth ?_
  rw [if_neg args.nonnull]
  exact Link.Reaches.tail _ _ _ _

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Input

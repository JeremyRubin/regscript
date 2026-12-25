import ExecPolicyCurveExplicitMemory
import ExecPolicyCurveExplicitReturn

/-! Execute the explicit LOADCURVE path. Only a structurally valid and
  funded descriptor reaches the domain callback. -/
namespace RegScript.RV64.SailProof.PolicyOp.Curve

noncomputable section

set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

open Verifier WalkBatch CSource.Charge

variable {domain : Nat → Prop} {s : Cpu} {v w t : Registers} {m a : RAM}
  {text : List Nat} {pc policy take fuel p len table target user : Nat}
  {work : Work} {width : UInt8} {fields rest : Bytes}

theorem ExplicitCode.prepare (code : ExplicitCode (loadLinked text 0) policy take)
    (layout : Layout (loadLinked text 0) policy) (leaf : Link.Leaf text take rsTakeBytes)
    (hit : Link.AtPC text domain s fuel (policy+426) w m) (live : Live domain v w pc m)
    (state : VerifyMachine domain v m work)
    (header : Mapped domain 24 (v 11)) (above : v 2 ≤ v 11) (below : v 11+24 ≤ v 10)
    (input : OperandReader (v 11) p len m (fields++rest)) (apart : p+len ≤ base v ∨ v 2 ≤ p)
    (nonnull : p ≠ 0) (bound : (width::(fields++rest)).length ≤ len)
    (pos : w 9 = len-(width::(fields++rest)).length) (size : w 10 = width.toNat)
    (savedWidth : readLE m 1 (base v+560) = width.toNat)
    (data : SourceOp.Borrow domain m (p+(len-(width::(fields++rest)).length)) (width::fields))
    (positive : 1 ≤ width.toNat) (small : width.toNat ≤ 66) (count : fields.length = 6*width.toNat)
    (ptr : readLE m 8 (v 10+8) = table) :
    if fields.head? = some 0 ∨ work.remaining.toNat < explicitFee width.toNat then
      Answer text domain s v pc (fieldRAM v m p len fields rest) false
    else
      let a := paidFields v m p len width fields rest work
      ∃ n t, Live domain v t pc a ∧ t 9 = len-(width::(fields++rest)).length ∧
        t 18 = fields.length ∧ t 12 = table ∧ t 11 = p ∧
        readLE a 1 (base v+560) = width.toNat ∧ Link.AtPC text domain s n (policy+455) t a := by
  have image := leaf.toImage
  have := live.stack.top
  have := state.above
  obtain ⟨_, t, live', start, next⟩ := code.consume leaf hit live size small count header above input
  obtain ⟨pointer, length, value⟩ := fieldRAM.span live.stack above input apart nonnull bound data
  have first := code.checkHead layout image next live' pointer value (by omega)
  by_cases zero : fields.head? = some 0
  · rw [if_pos zero] at first
    rwa [if_pos (Or.inl zero)]
  rw [if_neg zero] at first
  obtain ⟨u, current, start', step⟩ := first
  let z := fieldRAM v m p len fields rest
  have held (i : Nat) (lo : v 10 ≤ i) (_hi : i < v 10+360) : z i = m i :=
    fieldRAM.keep live.stack i (by omega) (by omega)
  have keepWidth : readLE z 1 (base v+560) = width.toNat := by
    refine (read_same _ _ ?_).trans savedWidth
    exact fun i lo hi => Take.outside _ _ _ _ _ _ _ _ (by omega) (.inr (by omega))
  have priced := code.checkPrice layout image step current (state.keep held)
    small keepWidth (length.trans count)
  by_cases short : work.remaining.toNat < explicitFee width.toNat
  · rw [if_pos short] at priced
    rwa [if_pos (Or.inr short)]
  rw [if_neg short] at priced
  rw [if_neg (by simp [zero, short])]
  obtain ⟨r, active, start'', length', balance, price, funded⟩ := priced
  have advanced := fieldRAM.reader live.stack input above apart
  have tablePtr : readLE z 8 (v 10+8) = table :=
    (read_same _ _ (fun i lo hi => held i (by omega) (by omega))).trans ptr
  obtain ⟨out, kept, offset, len', tab, wire, finish⟩ :=
    code.debit image funded active (state.keep held) header balance price
      (Nat.le_of_not_gt short) tablePtr advanced.data
  exact ⟨_, out, kept, offset.trans (start''.trans (start'.trans (start.trans pos))),
    len'.trans (length'.trans count.symm), tab, wire,
    (read_same _ _ (fun i lo hi => receipt_outside _ _ _ _ (by omega))).trans keepWidth, finish⟩

theorem ExplicitCode.run {h : Link.Services} (code : ExplicitCode (loadLinked text 0) policy take)
    (layout : Layout (loadLinked text 0) policy) (leaf : Link.Leaf text take rsTakeBytes)
    (hit : Link.AtPC text domain s fuel (policy+426) w m) (live : Live domain v w pc m)
    (state : VerifyMachine domain v m work)
    (header : Mapped domain 24 (v 11)) (above : v 2 ≤ v 11) (below : v 11+24 ≤ v 10)
    (input : OperandReader (v 11) p len m (fields++rest)) (apart : p+len ≤ base v ∨ v 2 ≤ p)
    (nonnull : p ≠ 0) (bound : (width::(fields++rest)).length ≤ len)
    (pos : w 9 = len-(width::(fields++rest)).length) (size : w 10 = width.toNat)
    (savedWidth : readLE m 1 (base v+560) = width.toNat)
    (data : SourceOp.Borrow domain m (p+(len-(width::(fields++rest)).length)) (width::fields))
    (positive : 1 ≤ width.toNat) (small : width.toNat ≤ 66) (count : fields.length = 6*width.toNat)
    (ptr : readLE m 8 (v 10+8) = table)
    (room : table+56 < 2^64) (mapped : Mapped domain 8 table)
    (slot : Mapped domain 8 (table+56))
    (context : readLE m 8 table = h.user) (service : readLE m 8 (table+56) = address h.domainPC)
    (outside : (loadLinked text 0).length ≤ h.domainPC)
    (stack : table+64 ≤ base v ∨ v 11+24 ≤ table) (machine : table+64 ≤ v 10 ∨ v 10+360 ≤ table)
    (safe : p+len ≤ v 10 ∨ v 10+360 ≤ p) :
    if fields.head? = some 0 ∨ work.remaining.toNat < explicitFee width.toNat then
      Answer text domain s v pc (fieldRAM v m p len fields rest) false
    else
      let a := paidFields v m p len width fields rest work
      let start := p+(len-(width::(fields++rest)).length)
      Link.ThroughServices text domain h (fun back =>
        if h.domain width.toNat fields then
          Answer text domain back v pc (installExplicit v a width start (fields.length+1)) true
        else Answer text domain back v pc a false) s := by
  have ready := code.prepare layout leaf hit live state header above below input apart nonnull
    bound pos size savedWidth data positive small count ptr
  split
  · rwa [if_pos (by assumption)] at ready
  rw [if_neg (by assumption)] at ready
  obtain ⟨_, t, active, start, size', tablePtr, wire, stored, next⟩ := ready
  let a := paidFields v m p len width fields rest work
  have := live.stack.top
  have kept (i : Nat) (lo : table ≤ i) (hi : i < table+64) : a i = m i :=
    paidFields.keep live.stack i (by omega) (by omega) (by omega)
  have lookup := code.lookup layout leaf.toImage next active tablePtr room slot
    ((read_same _ _ (fun i lo hi => kept i (by omega) (by omega))).trans service)
  rw [if_neg (show address h.domainPC ≠ 0 by unfold address origin; omega)] at lookup
  obtain ⟨u, held, start', size'', wire', slotPtr, dest, invoke⟩ := lookup
  have fits := data.room
  rw [show (width::fields).length = fields.length+1 from rfl, ← Nat.add_assoc] at fits
  obtain ⟨r, frame, args, request⟩ :=
    code.invoke leaf.toImage invoke held (start'.trans start) (size''.trans size') (wire'.trans wire)
      fits slotPtr (by omega) mapped
      ((read_same _ _ (fun i lo hi => kept i (by omega) (by omega))).trans context) dest outside
  exact code.service layout leaf.toImage request frame args positive small count
    (paidFields.descriptor live.stack input apart safe bound data) state.room state.above stored

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.Curve

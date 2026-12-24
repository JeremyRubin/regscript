import WalkPacked
import WalkFlat

/-! Ordinary instructions and packed REPEAT share the next two tests. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

structure Common (code : List Insn) (start : Nat) : Prop where
  policy : ∀ op w, runSegment code op 2 (start+115) w =
    let t := put w 10 (op.plus 0 11)
    if w 14 = op.plus 0 11 then .tail (address (start+168)) t else .tail (address (start+117)) t
  loop : ∀ op w, runSegment code op 2 (start+117) w =
    let t := put w 10 (op.plus 0 5)
    if w 14 ≠ op.plus 0 5 then .tail (address (start+191)) t else .tail (address (start+119)) t

def commonHandler (b : UInt8) :=
  if b.toNat / 16 = 11 then 168 else if b.toNat / 16 = 5 then 119 else 191

def AtHandler (text : List Nat) (domain : Nat → Prop) (s : Cpu) (start pc : Nat)
    (v w : Registers) (m : RAM) (offset : Nat) :=
  ∃ cost t, Stable w t ∧ Frame domain v pc t m ∧ Link.AtPC text domain s cost (start+offset) t m

variable {domain : Nat → Prop} {v w t : Registers} {pc p len start d fuel addr : Nat}
  {m a : RAM} {s : Cpu} {text bytes : List Nat} {work : CSource.Charge.Work} {calls : UInt32}
  {b : UInt8} {bs : List UInt8}

private theorem Stable.put10 {n : Nat} (h : Stable w t) : Stable w (put t 10 n) := by
  intro i e x y z
  rw [put, if_neg x, h i e x y z]

theorem Common.enter (code : Common (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+115) t m) (keep : Stable w t)
    (frame : Frame domain v pc t m) (upper : w 14 = hi b) :
    AtHandler text domain s start pc v w m (commonHandler b) := by
  have nibble : t 14 = b.toNat / 16 := by
    rw [keep 14 (by decide) (by decide) (by decide) (by decide), upper]
    exact Nat.shiftRight_eq_div_pow _ _
  have policy := code.policy rv t
  dsimp only at policy
  rw [nibble, show rv.plus 0 11 = 11 by rfl] at policy
  have next (value : Nat) : Frame domain v pc (put t 10 value) m :=
    frame.keep (Stable.restores (w := t) (fun _ _ x _ _ => if_neg x)) (fun _ _ _ => rfl)
  unfold commonHandler
  split
  · rename_i yes
    rw [if_pos yes] at policy
    exact ⟨_, _, keep.put10, next _, hit.then_tail image (by decide) policy⟩
  rename_i other
  rw [if_neg other] at policy
  have step := hit.then_tail image (by decide) policy
  have loop := code.loop rv (put t 10 11)
  dsimp only at loop
  rw [show put t 10 11 14 = b.toNat / 16 from nibble, show rv.plus 0 5 = 5 by rfl] at loop
  have final : Frame domain v pc (put (put t 10 11) 10 5) m :=
    (next 11).keep (Stable.restores (w := put t 10 11) (fun _ _ x _ _ => if_neg x))
      (fun _ _ _ => rfl)
  split
  · rename_i repeat_
    rw [if_neg (fun ne => ne repeat_)] at loop
    exact ⟨_, _, keep.put10.put10, final, step.then_tail image (by decide) loop⟩
  rename_i base_
  rw [if_pos base_] at loop
  exact ⟨_, _, keep.put10.put10, final, step.then_tail image (by decide) loop⟩

structure Headers (text bytes : List Nat) (addr start : Nat) : Prop
    extends Packed text bytes addr start where
  marker : Marker (loadLinked text 0) start
  common : Common (loadLinked text 0) start

theorem Headers.flat (code : Headers text bytes addr start) : Flat text start :=
  ⟨code.image, code.push, code.marker, code.cost, code.pop⟩

/-- Immediate markers are handled by Flat.run and Packed.scan/execute.
Every other byte reaches an instruction handler after any debit. -/
abbrev Pending (d : Nat) (b : UInt8) :=
  (d = 0 → ¬ early b) ∧ (d ≠ 0 → handler b ≠ 161)

def offset (d : Nat) (b : UInt8) :=
  if d = 0 ∨ b = 0x50 then commonHandler b else handler b

private theorem Headers.ordinary (code : Headers text bytes addr start)
    (hit : Link.AtPC text domain s fuel (start+63) t m)
    (frame : Frame domain v pc t m) (scratch : Scratch w t) (pool : w 7 = 0)
    (upper : w 14 = hi b) :
    AtHandler text domain s start pc v w m (offset 0 b) := by
  have branch := code.dispatch.pooled t
  rw [if_pos ((scratch 7 (by decide) (by decide) (by decide)).trans pool)] at branch
  rw [offset, if_pos (.inl rfl)]
  exact code.common.enter code.image (hit.then_tail code.image (by decide) branch)
    (fun i _ => scratch i) frame upper

private theorem Headers.pooled (code : Headers text bytes addr start) (pool : d ≠ 0)
    (normal : Pending d b) (upper : w 14 = hi b)
    (after : Routed text domain s start pc v w m b bs) :
    AtHandler text domain s start pc v w m (offset d b) := by
  rw [Routed, if_neg (normal.2 pool)] at after
  by_cases repeat_ : b = 0x50
  · subst b
    obtain ⟨_, u, keep, frame, hit⟩ := after
    rw [offset, if_pos (.inr rfl)]
    exact code.common.enter code.image hit keep frame upper
  rw [offset, if_neg (not_or.mpr ⟨pool, repeat_⟩)]
  exact after

theorem Headers.scan (code : Headers text bytes addr start) (entry : Ready s v (ptr start))
    (ram : Covers s m domain) (h : Caller domain v pc p len)
    (input : OperandReader (v 12) p len m (b::bs))
    (bound : v 10+360 ≤ 2^64) (field : Mapped domain 8 (v 10+352))
    (pointer : readLE (consumed v len b bs m) 8 (v 10+352) = d)
    (scan : v 11 ≠ 0) (normal : Pending d b)
    (table : d ≠ 0 → Link.Rodata domain addr bytes m ∧ Protected v) :
    AtHandler text domain s start pc v (fetched v p len d b bs)
      (consumed v len b bs m) (offset d b) := by
  by_cases pool : d = 0
  · rw [pool] at normal pointer ⊢
    have result := code.flat.run (work := ⟨0,0⟩) (calls := 0) entry ram h input bound field
      pointer (fun _ exec => False.elim (scan exec))
    rw [FlatResult, if_neg (normal.1 rfl)] at result
    obtain ⟨_, t, scratch, hit⟩ := result
    rw [if_pos scan] at hit
    exact code.ordinary hit (h.frame scratch.restores) scratch rfl rfl
  obtain ⟨rom, safe⟩ := table pool
  exact code.pooled pool normal rfl
    (code.toPacked.scan entry ram h input bound field pointer pool scan rom safe)

open CSource.Charge

theorem Headers.execute (code : Headers text bytes addr start) (entry : Ready s v (ptr start))
    (ram : Covers s m domain) (h : Caller domain v pc p len)
    (input : OperandReader (v 12) p len m (b::bs))
    (bound : v 10+360 ≤ 2^64) (field : Mapped domain 8 (v 10+352))
    (pointer : readLE (consumed v len b bs m) 8 (v 10+352) = d)
    (exec : v 11 = 0) (normal : Pending d b)
    (meter : Meter domain v (consumed v len b bs m) work calls)
    (nz : work.remaining.toNat ≠ 0) (sep : SeparateMeter v)
    (table : d ≠ 0 → Link.Rodata domain addr bytes m ∧ Protected v) :
    debit 1 work = some (true, Batch.unitCost work) ∧
    AtHandler text domain s start pc v (fetched v p len d b bs)
      (Batch.update v (consumed v len b bs m) (Batch.unitCost work) (calls+1)) (offset d b) := by
  by_cases pool : d = 0
  · rw [pool] at normal pointer ⊢
    have result := code.flat.run entry ram h input bound field pointer (fun _ _ => meter)
    rw [FlatResult, if_neg (normal.1 rfl)] at result
    obtain ⟨_, t, scratch, hit⟩ := result
    rw [if_neg (show ¬ v 11 ≠ 0 from fun ne => ne exec), Charged, if_neg nz] at hit
    have keep : Scratch (fetched v p len 0 b bs) (paid t work calls) :=
      fun i x y z => (paid_scratch t work calls i x y z).trans (scratch i x y z)
    exact ⟨hit.1, code.ordinary hit.2 ((h.frame scratch.restores).update sep) keep rfl rfl⟩
  have result := code.toPacked.execute entry ram h input bound field pointer pool exec meter
    (fun _ => ⟨(table pool).1, (table pool).2, sep⟩)
  rw [Executed, if_neg nz] at result
  exact ⟨result.1, code.pooled pool normal rfl result.2⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch

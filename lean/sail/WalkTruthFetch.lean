import WalkTruthReturn

/-! Compose source selection and branch testing. A missing source
  returns through the failure path before either span word is loaded. -/
namespace RegScript.RV64.SailProof.WalkBatch.Conditional

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {domain : Nat → Prop} {v u w t r : Registers} {s : Cpu} {m a z : RAM}
  {text : List Nat} {pc start source byte compact fuel p len n pos mid stop : Nat}
  {sel b : UInt8} {bs : List UInt8} {acc : Bool}
variable {yes : Bool}
variable {ord : Option Nat} {value : Option (List UInt8)} {d : Nat}

theorem TruthCode.fetched (code : TruthCode (loadLinked text 0) start source)
    (image : Link.Image text)
    (live : Nested layout domain v pc u m w a) (h : Caller domain v pc p len)
    (cursor : readLE a 8 (v 12+16) = pos)
    (call : SourceCall v w start n mid stop sel) (stack : Stack domain v) (small : n < 36)
    (data : SourceOp.Inputs domain w a ord)
    (read : SourceOp.Reads text domain s w (start+628) a value) :
    Evaluated text domain s v pc u m start n pos mid stop
      (value.bind (ReleaseControl.branchTruth sel)) := by
  cases value with
  | none =>
    obtain ⟨_, t, saved, zero, hit⟩ := read
    have step := code.success t
    rw [if_pos zero] at step
    exact ⟨a, t, live.resume saved, cursor, fun ne => (ne rfl).elim,
      _, t, .refl _, hit.then_tail image (by decide) step⟩
  | some bs =>
    obtain ⟨_, back, borrow, _⟩ := read
    exact code.returned image live h cursor call stack small data back borrow

/-- The selector and length readers can change scratch and the cursor
  before the source call. A resolver must work in that updated RAM. -/
def Resolve (text : List Nat) (domain : Nat → Prop) (v : Registers) (m : RAM)
    (source : Nat) (ord : Option Nat) (sel : UInt8) (value : Option (List UInt8)) :=
  ∀ {a t s fuel pc}, Outside v a m → t 10 = v 10 → t 12 = layout.bottom v+8 →
    SourceOp.Code (loadLinked text 0) source → Link.Image text →
    Link.AtPC text domain s fuel source t a → SourceOp.Args t pc sel →
    SourceOp.Inputs domain t a ord → SourceOp.Reads text domain s t pc a value

theorem Resolve.keep (resolve : Resolve text domain v m source ord sel value)
    (same : Outside v a m) : Resolve text domain v a source ord sel value :=
  fun later => resolve (later.trans same)

theorem Resolve.immediate (kind : SourceOp.Immediate sel) :
    Resolve text domain v m source ord sel (SourceOp.immediateValue ord sel) :=
  fun _ _ _ code image step abi data => code.immediate image step abi data kind

theorem TruthCode.evaluate (code : TruthCode (loadLinked text 0) start source)
    (image : Link.Image text)
    (select : SourceOp.Code (loadLinked text 0) source)
    (hit : Link.AtPC text domain s fuel (start+620) w a)
    (live : Nested layout domain v pc u m w a) (h : Caller domain v pc p len)
    (cursor : readLE a 8 (v 12+16) = pos)
    (fields : Target v w n mid stop) (stack : Stack domain v) (small : n < 36)
    (machine : w 10 = v 10) (room : v 10+360 ≤ 2^64) (cond : w 13 = sel.toNat)
    (inputs : ∀ t : Registers, t 10 = v 10 → t 12 = layout.bottom v+8 →
      SourceOp.Inputs domain t a ord)
    (same : Outside v a m) (resolve : Resolve text domain v m source ord sel value) :
    Evaluated text domain s v pc u m start n pos mid stop
      (value.bind (ReleaseControl.branchTruth sel)) := by
  obtain ⟨t, next, call, step⟩ :=
    code.sourceCall image hit live h fields stack small machine room cond
  have data := inputs t call.machine call.out
  exact code.fetched image next h cursor call stack small data
    (resolve same call.machine call.out select image step call.abi data)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Conditional

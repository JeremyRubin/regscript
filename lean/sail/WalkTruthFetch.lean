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

/-- The selector and length readers can change scratch and the cursor
  before the source call. A resolver must work in that updated RAM. -/
def Resolve (text : List Nat) (domain : Nat → Prop) (v : Registers) (m : RAM)
    (source : Nat) (ord : Option Nat) (sel : UInt8) (value : Option (List UInt8)) :=
  ∀ {a t s fuel pc}, Outside v a m → t 10 = v 10 → t 12 = base v+40 →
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
    (hit : Link.AtPC text domain s fuel (start+496) w a)
    (live : Frame domain v pc w a) (h : Caller domain v pc p len)
    (cursor : readLE a 8 (v 12+16) = pos)
    (fields : Target v w a n mid stop)
    (machine : w 18 = v 10) (room : v 10+352 ≤ 2^64)
    (cond : readLE a 1 (base v+39) = sel.toNat)
    (inputs : ∀ t : Registers, t 10 = v 10 → t 12 = base v+40 →
      SourceOp.Inputs domain t a ord)
    (same : Outside v a m) (resolve : Resolve text domain v m source ord sel value) :
    Evaluated text domain s v pc a start n pos mid stop
      (value.bind (ReleaseControl.branchTruth sel)) := by
  obtain ⟨u, next, call, saved, step⟩ :=
    code.sourceCall image hit live h fields machine room cond
  have data := inputs u call.machine call.out
  have read := resolve same call.machine call.out select image step call.abi data
  cases value with
  | none =>
    obtain ⟨_, t, held, zero, hit⟩ := read
    have test := code.success t
    rw [if_pos zero] at test
    have frame := next.keep (t := t) (a := a) (fun i _ q => held i q) (fun _ _ _ => rfl)
    exact ⟨a, t, frame, fun _ _ _ => rfl, cursor, saved.keep held,
      _, t, .refl _, hit.then_tail image (by decide) test⟩
  | some bs =>
    obtain ⟨_, back, borrow, _⟩ := read
    exact code.returned image next h cursor saved call back borrow

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Conditional

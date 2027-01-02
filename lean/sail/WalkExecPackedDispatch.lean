import WalkExecMoveRead

/-! Execution of the packed kind switch. The slice and product paths
  call directly with the argument registers set by the switch. Bank operations
  reject destination 15 before the call. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier

variable {domain : Nat → Prop} {s : Cpu} {v : Registers} {m : RAM} {text : List Nat}
  {pc p len start byte policy slice product bank d : Nat} {b kind : UInt8} {bs : List UInt8}

/-- The route is the offset selected by the already linked switch. -/
def packedHandler (policy slice product bank route : Nat) :=
  if route = 321 then slice else if route = 415 then product else if route = 458 then bank
  else policy

def packedResume (start route : Nat) :=
  start + (if route = 321 then 411 else if route = 415 then 453 else if route = 458 then 534
    else 541)

structure PackedRoute (code : List Insn) (start branch setup dest : Nat) : Prop where
  mode : ∀ w, runSegment code rv 1 (start+branch) w =
    if w 14 = 0 then .tail (address (start+setup)) w else .tail (address (start+branch+1)) w
  call : Replay.callTarget code (start+setup) = some (address dest)

structure PackedCode (text : List Nat) (start byte policy slice product bank : Nat) : Prop where
  shared : MoveCode text start byte policy
  sliceRoute : PackedRoute (loadLinked text 0) start 321 409 slice
  productRoute : PackedRoute (loadLinked text 0) start 415 451 product
  bankRoute : ∃ scan, Bank.Entry (loadLinked text 0) start scan
  bankCall : Replay.callTarget (loadLinked text 0) (start+532) = some (address bank)
  back : ∀ route op w, runSegment (loadLinked text 0) op 1 (packedResume start route) w =
    .tail (address (start+144)) w

private theorem PackedRoute.transfer {branch setup dest : Nat}
    (code : PackedRoute (loadLinked text 0) start branch setup dest)
    (image : Link.Image text) (caller : Caller domain v pc p len) (execute : v 11 = 0)
    (ordinary : branch = 321 ∨ branch = 415)
    (selected : PackedPolicy.At text domain s v pc start b kind m branch) :
    ∃ k t, PackedCall domain v t pc (start+setup+2) b kind m ∧
      Link.AtPC text domain s k dest t m := by
  obtain ⟨_, w, live, machine, hit⟩ := selected
  have shape : branch ≠ 144 ∧ branch ≠ 491 := by omega
  rw [if_neg shape.1, if_neg shape.2] at live machine
  have mode := code.mode w
  rw [live.flag, if_pos execute] at mode
  have next := hit.then_tail image (by decide) mode
  exact PackedCall.invoke image code.call caller live.toFrame machine live.rd live.kind live.dst next

def PackedDispatch (text : List Nat) (domain : Nat → Prop) (s : Cpu) (v : Registers)
    (pc start policy slice product bank route : Nat) (b kind : UInt8) (m : RAM) :=
  if route = 458 ∧ b.toNat % 16 = 15 then Status text domain s v pc m 0
  else ∃ k t, PackedCall domain v t pc (packedResume start route) b kind m ∧
    Link.AtPC text domain s k (packedHandler policy slice product bank route) t m

private theorem PackedCode.bankTransfer (code : PackedCode text start byte policy slice product bank)
    (caller : Caller domain v pc p len) (execute : v 11 = 0)
    (selected : PackedPolicy.At text domain s v pc start b kind m 458) :
    PackedDispatch text domain s v pc start policy slice product bank 458 b kind m := by
  obtain ⟨_, w, live, machine, hit⟩ := selected
  obtain ⟨_, entry⟩ := code.bankRoute
  have image := code.shared.exit.image
  have dst := entry.dst rv w
  dsimp only at dst
  rw [live.dst, show lo b = b.toNat % 16 from Nat.and_two_pow_sub_one_eq_mod _ 4,
    show rv.plus 0 15 = 15 by rfl] at dst
  let t := put w 15 15
  have keep : PackedPolicy.Live domain v pc b kind t m := live.set 15 15 (by decide)
  unfold PackedDispatch
  by_cases top : b.toNat % 16 = 15
  · rw [if_pos ⟨rfl, top⟩]
    rw [if_pos top] at dst
    have next := hit.then_tail image (by decide) dst
    exact code.shared.exit.packed (next.then_tail image (by decide) (entry.reject rv t))
      (keep.toFrame.write 10 0 (by decide))
  rw [if_neg (fun h => top h.2)]
  rw [if_neg top] at dst
  have mode := entry.mode t
  rw [keep.flag, if_pos execute] at mode
  have next := (hit.then_tail image (by decide) dst).then_tail image (by decide) mode
  exact PackedCall.invoke image code.bankCall caller keep.toFrame machine keep.rd keep.kind keep.dst next

theorem PackedCode.dispatch (code : PackedCode text start byte policy slice product bank)
    (hit : AtHandler text domain s start pc v (fetched v p len b (kind::bs)) m (handler b))
    (caller : Caller domain v pc p len) (execute : v 11 = 0)
    (input : OperandReader (v 12) p len m (kind::bs))
    (family : b.toNat / 16 = 11)
    (normal : PackedPolicy.target kind ≠ 144) :
    ∃ a, Outside v a m ∧ OperandReader (v 12) p len a bs ∧
      PackedDispatch text domain s v pc start policy slice product bank
        (PackedPolicy.target kind) b kind a := by
  have other := notExtended normal
  obtain ⟨a, same, data, selected⟩ := code.shared.readKind hit caller input family other
  refine ⟨a, same, data, ?_⟩
  have image := code.shared.exit.image
  rcases PackedPolicy.cases_target kind with h | h | h | h | h <;> rw [h] at selected ⊢
  · exact code.sliceRoute.transfer image caller execute (by decide) selected
  · exact code.productRoute.transfer image caller execute (by decide) selected
  · exact code.bankTransfer caller execute selected
  · exact False.elim (normal h)
  exact code.shared.transfer selected caller execute

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight

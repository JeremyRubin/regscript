import WalkPolicyScan

/-! In execution mode the packed POLICY route rejoins the effect
  call at +536. It takes its destination from s0, the low nibble
  of the header, and leaves the caller's reader in a1. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier

variable {domain : Nat → Prop} {s : Cpu} {v w t : Registers} {m a : RAM}
  {text : List Nat} {pc p len start byte policy fuel d : Nat} {b : UInt8} {bs : List UInt8}

def moveSetup (op : Alu) (w : Registers) :=
  put (put w 10 (op.plus (w 18) 0)) 12 (op.plus (w 13) 0)

structure MoveCode (text : List Nat) (start byte policy : Nat) : Prop where
  leaf : Link.Leaf text byte rsByteBytes
  exit : ScanExit text start
  read : Selector.Code (loadLinked text 0) start byte (start+270) 8
  switch : PackedPolicy.Switch (loadLinked text 0) start
  mode : ∀ w, runSegment (loadLinked text 0) rv 1 (start+564) w =
    if w 14 = 0 then .tail (address (start+580)) w else .tail (address (start+565)) w
  setup : ∀ op w, runSegment (loadLinked text 0) op 3 (start+580) w =
    .tail (address (start+443)) (moveSetup op w)
  destination : ∀ op w, runSegment (loadLinked text 0) op 2 (start+443) w =
    .tail (address (start+536)) (put w 13 (op.plus (w 8) 0))
  call : Replay.callTarget (loadLinked text 0) (start+536) = some (address policy)

structure MoveCall (domain : Nat → Prop) (v t : Registers) (pc start : Nat)
    (b : UInt8) (m : RAM) : Prop extends Frame domain v pc t m where
  fits : ∀ i, t i < 2^64
  resume : t 1 = address (start+538)
  machine : t 10 = v 10
  reader : t 11 = v 12
  kind : t 12 = 21
  dst : t 13 = b.toNat % 16

theorem MoveCode.transfer (code : MoveCode text start byte policy)
    (selected : PackedPolicy.At text domain s v pc start b 0x15 m (PackedPolicy.target 0x15))
    (caller : Caller domain v pc p len) (execute : v 11 = 0) :
    ∃ k t, MoveCall domain v t pc start b m ∧ Link.AtPC text domain s k policy t m := by
  rw [show PackedPolicy.target 0x15 = 564 by decide +kernel] at selected
  obtain ⟨_, w, live, _, hit⟩ := selected
  have mode := code.mode w
  rw [live.mode, if_pos execute] at mode
  have image := code.exit.image
  have next := hit.then_tail image (by decide) mode
  have setup := next.then_tail image (by decide) (code.setup rv w)
  have atCall := setup.then_tail image (by decide) (code.destination rv _)
  have entry := atCall.then_tail image (by decide) (Replay.direct_call code.call _)
  let t := put (put (moveSetup rv w) 13 (rv.plus (w 8) 0)) 1 (address (start+538))
  have frame : Frame domain v pc t m := by
    unfold t moveSetup
    iterate 4 refine Frame.write ?_ _ _ (by decide)
    exact live.toFrame
  refine ⟨_, t, ⟨frame, ?_, rfl, ?_, live.rd, ?_, ?_⟩, entry⟩
  · obtain ⟨_, _, ready, _⟩ := entry
    exact frame.nested_fits caller.fits (.refl _) ready
  · change rv.plus (w 18) 0 = _
    rw [live.machine]
    exact Nat.mod_eq_of_lt (caller.fits 10)
  · change rv.plus (w 13) 0 = _
    rw [live.kind]
    rfl
  change rv.plus (w 8) 0 = _
  have low : lo b = b.toNat % 16 := Nat.and_two_pow_sub_one_eq_mod _ 4
  rw [live.dst, low]
  exact Nat.mod_eq_of_lt (by omega)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight

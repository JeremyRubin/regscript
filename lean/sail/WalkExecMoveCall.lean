import WalkPolicyScan

/-! All packed callees receive machine, reader, kind, and destination.
  The shared policy route reaches its call via two jumps. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier

variable {domain : Nat → Prop} {s : Cpu} {v w t : Registers} {m a : RAM}
  {text : List Nat} {pc p len start byte policy fuel d : Nat} {b kind : UInt8} {bs : List UInt8}

def packedArguments (op : Alu) (w : Registers) :=
  put (Bank.arguments op w) 13 (op.plus (w 8) 0)

structure MoveCode (text : List Nat) (start byte policy : Nat) : Prop where
  leaf : Link.Leaf text byte rsByteBytes
  exit : ScanExit text start
  read : Selector.Code (loadLinked text 0) start byte (start+270) 8
  switch : PackedPolicy.Switch (loadLinked text 0) start
  mode : ∀ w, runSegment (loadLinked text 0) rv 1 (start+564) w =
    if w 14 = 0 then .tail (address (start+580)) w else .tail (address (start+565)) w
  setup : ∀ op w, runSegment (loadLinked text 0) op 3 (start+580) w =
    .tail (address (start+443)) (Bank.arguments op w)
  destination : ∀ op w, runSegment (loadLinked text 0) op 2 (start+443) w =
    .tail (address (start+536)) (put w 13 (op.plus (w 8) 0))
  call : Replay.callTarget (loadLinked text 0) (start+536) = some (address policy)

structure PackedCall (domain : Nat → Prop) (v t : Registers) (pc ret : Nat)
    (b k : UInt8) (m : RAM) : Prop extends Frame domain v pc t m where
  fits : ∀ i, t i < 2^64
  resume : t 1 = address ret
  machine : t 10 = v 10
  reader : t 11 = v 12
  kind : t 12 = k.toNat
  dst : t 13 = b.toNat % 16

theorem PackedCall.invoke {site dest : Nat} (image : Link.Image text)
    (target : Replay.callTarget (loadLinked text 0) site = some (address dest))
    (caller : Caller domain v pc p len) (live : PackedPolicy.Live domain v pc b kind w m)
    (atCall : Link.AtPC text domain s fuel site (packedArguments rv w) m) :
    ∃ k t, PackedCall domain v t pc (site+2) b kind m ∧ Link.AtPC text domain s k dest t m := by
  have entry := atCall.then_tail image (by decide) (Replay.direct_call target _)
  let t := put (packedArguments rv w) 1 (address (site+2))
  have frame : Frame domain v pc t m := by
    unfold t packedArguments Bank.arguments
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
    exact Nat.mod_eq_of_lt (Nat.lt_trans kind.toNat_lt (by decide))
  change rv.plus (w 8) 0 = _
  have low : lo b = b.toNat % 16 := Nat.and_two_pow_sub_one_eq_mod _ 4
  rw [live.dst, low]
  exact Nat.mod_eq_of_lt (by omega)

theorem MoveCode.transfer (code : MoveCode text start byte policy)
    (selected : PackedPolicy.At text domain s v pc start b kind m 564)
    (caller : Caller domain v pc p len) (execute : v 11 = 0) :
    ∃ k t, PackedCall domain v t pc (start+538) b kind m ∧ Link.AtPC text domain s k policy t m := by
  obtain ⟨_, w, live, _, hit⟩ := selected
  have mode := code.mode w
  rw [live.mode, if_pos execute] at mode
  have image := code.exit.image
  have next := hit.then_tail image (by decide) mode
  have setup := next.then_tail image (by decide) (code.setup rv w)
  have atCall := setup.then_tail image (by decide) (code.destination rv _)
  exact PackedCall.invoke image code.call caller live atCall

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight

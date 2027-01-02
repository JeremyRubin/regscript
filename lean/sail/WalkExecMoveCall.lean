import WalkPolicyScan

/-! All packed callees receive machine, reader, kind, and destination.
  Only the shared policy route reloads the saved arguments. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier

variable {domain : Nat → Prop} {s : Cpu} {v w t : Registers} {m a : RAM}
  {text : List Nat} {pc p len start byte policy fuel d : Nat} {b kind : UInt8} {bs : List UInt8}

def packedArguments (op : Alu) (w : Registers) :=
  let t := put (put w 10 (op.plus (w 19) 0)) 11 (op.plus (w 18) 0)
  put (put t 12 (op.plus (w 13) 0)) 13 (op.plus (w 9) 0)

structure MoveCode (text : List Nat) (start byte policy : Nat) : Prop where
  leaf : Link.Leaf text byte rsByteBytes
  exit : ScanExit text start
  read : Selector.Code (loadLinked text 0) start byte (start+245) 24
  switch : PackedPolicy.Switch (loadLinked text 0) start
  mode : ∀ w, runSegment (loadLinked text 0) rv 1 (start+491) w =
    if w 8 = 0 then .tail (address (start+535)) w else .tail (address (start+492)) w
  setup : ∀ op w, runSegment (loadLinked text 0) op 4 (start+535) w =
    .tail (address (start+539)) (packedArguments op w)
  call : Replay.callTarget (loadLinked text 0) (start+539) = some (address policy)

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
    (caller : Caller domain v pc p len) (frame : Frame domain v pc w m)
    (machine : w 10 = v 10) (reader : w 11 = v 12) (selector : w 12 = kind.toNat)
    (dst : w 13 = lo b) (atCall : Link.AtPC text domain s fuel site w m) :
    ∃ k t, PackedCall domain v t pc (site+2) b kind m ∧ Link.AtPC text domain s k dest t m := by
  have entry := atCall.then_tail image (by decide) (Replay.direct_call target _)
  have saved := frame.write 1 (address (site+2)) (by decide)
  have low := dst.trans (show lo b = b.toNat % 16 from Nat.and_two_pow_sub_one_eq_mod _ 4)
  refine ⟨_, _, ⟨saved, ?_, rfl, machine, reader, selector, low⟩, entry⟩
  obtain ⟨_, _, ready, _⟩ := entry
  exact saved.nested_fits caller.fits (.refl _) ready

theorem MoveCode.transfer (code : MoveCode text start byte policy)
    (selected : PackedPolicy.At text domain s v pc start b kind m 491)
    (caller : Caller domain v pc p len) (execute : v 11 = 0) :
    ∃ k t, PackedCall domain v t pc (start+541) b kind m ∧ Link.AtPC text domain s k policy t m := by
  obtain ⟨_, w, live, _, hit⟩ := selected
  change PackedPolicy.SharedLive domain v pc b kind w m at live
  have mode := code.mode w
  rw [live.mode, if_pos execute] at mode
  have image := code.exit.image
  have next := hit.then_tail image (by decide) mode
  have setup := next.then_tail image (by decide) (code.setup rv w)
  have saved : Frame domain v pc (packedArguments rv w) m := by
    unfold packedArguments
    iterate 4 refine Frame.write ?_ _ _ (by decide)
    exact live.toFrame
  refine PackedCall.invoke image code.call caller saved ?_ ?_ ?_ ?_ setup
  · change rv.plus (w 19) 0 = _
    rw [live.machine]
    exact Nat.mod_eq_of_lt (caller.fits 10)
  · change rv.plus (w 18) 0 = _
    rw [live.rd]
    exact Nat.mod_eq_of_lt (caller.fits 12)
  · change rv.plus (w 13) 0 = _
    rw [live.kind]
    exact Nat.mod_eq_of_lt (Nat.lt_trans kind.toNat_lt (by decide))
  change rv.plus (w 9) 0 = _
  rw [live.dst, show lo b = b.toNat % 16 from Nat.and_two_pow_sub_one_eq_mod _ 4]
  exact Nat.mod_eq_of_lt (by omega)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight

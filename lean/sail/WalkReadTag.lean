import WalkSpecial

/-! The DIGITS and REDUCE scans first fetch a tag into the same
local byte. The caller's high spill area must survive the byte call. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def tagArgs (op : Alu) (w : Registers) :=
  let t := put w 11 (op.plus (w 2) 24)
  put (put t 8 (op.plus (w 12) 0)) 10 (op.plus (w 12) 0)

structure ReadTag (text : List Nat) (start site byte : Nat) : Prop where
  leaf : Link.Leaf text byte rsByteBytes
  exit_ : ScanExit text start
  setup : ∀ op w, runSegment (loadLinked text 0) op 5 site w =
    runSegment (loadLinked text 0) op 2 (site+3) (tagArgs op w)
  call : Replay.callTarget (loadLinked text 0) (site+3) = some (address byte)
  test : ∀ w, runSegment (loadLinked text 0) rv 1 (site+5) w =
    if w 10 = 0 then .tail (address (start+154)) w else .tail (address (site+6)) w

variable {domain : Nat → Prop} {v w : Registers} {pc p len start site byte fuel : Nat}
  {m a : RAM} {s : Cpu} {text : List Nat} {bs : List UInt8} {b : UInt8}

theorem Outside.local (same : Outside v a m) (h : Caller domain v pc p len) {dst : Nat}
    (low : dst < 56) : Outside v (localByte v len dst bs a) m := by
  have := h.top
  have := h.room
  intro i stack cursor
  exact (localByte.outside i (by omega) cursor).trans (same i stack cursor)

theorem ReadTag.run (code : ReadTag text start site byte)
    (hit : Link.AtPC text domain s fuel site w a)
    (frame : Frame domain v pc w a) (h : Caller domain v pc p len)
    (input : OperandReader (v 12) p len a bs) (same : Outside v a m) (rd : w 12 = v 12) :
    match bs with
    | [] => OperandStep text domain s v pc p len m none
    | x :: xs => ∃ n t z, Link.AtPC text domain s n (site+6) t z ∧
        Frame domain v pc t z ∧ t 8 = v 12 ∧ readLE z 1 (base v+24) = x.toNat ∧
        OperandReader (v 12) p len z xs ∧ Outside v z m := by
  have setup := code.setup rv w
  rw [Replay.direct_call code.call] at setup
  have call := hit.then_tail code.leaf.toImage (by decide) setup
  have args : Frame domain v pc (put (tagArgs rv w) 1 (address (site+5))) a := by
    unfold tagArgs
    iterate 4 refine Frame.write ?_ _ _ (by decide)
    exact frame
  have reader : rv.plus (w 12) 0 = v 12 := by rw [rd]; exact Nat.mod_eq_of_lt (h.fits 12)
  have dst : rv.plus (w 2) 24 = base v+24 := by
    rw [frame.sp]
    exact Nat.mod_eq_of_lt (by have := h.top; have := h.fits 2; omega)
  obtain ⟨t, abi, live, status, back, rest⟩ := args.byte code.leaf call (next := site+5) rfl
    reader dst (by decide) h input
  have test := code.test t
  cases bs with
  | nil =>
    have zero : t 10 = 0 := status
    rw [if_pos zero] at test
    have out := code.exit_.packed (back.then_tail code.leaf.toImage (by decide) test) live
    rw [zero] at out
    exact ⟨a, same, out⟩
  | cons x xs =>
    have one : t 10 = 1 := status
    rw [if_neg (by omega)] at test
    exact ⟨_, t, _, back.then_tail code.leaf.toImage (by decide) test, live,
      (abi 8 rfl).trans reader, localByte.value, rest, same.local h (by decide)⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch

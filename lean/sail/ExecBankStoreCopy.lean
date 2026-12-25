import ExecBankStoreLength

/-! A zero-length store skips memmove but writes its length field.
  All other stores run the linked copy and restore the same caller. -/
namespace RegScript.RV64.SailProof.BankStore

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

open PushOp

variable {text : List Nat} {domain : Nat → Prop} {s : Cpu} {m a : RAM} {v w t : Registers}
  {start fuel pc pool row ptr len n first count arena lengths fwd i dest : Nat}
  {b : ReleaseDirectory.Bank} {xs : List UInt8}

structure CopyCode (code : List Insn) (start : Nat) : Prop where
  empty : ∀ op w, runSegment code op 1 (start+46) w =
    if w 14 = 0 then .tail (address (start+51)) w else .tail (address (start+47)) w
  setup : ∀ op w, runSegment code op 2 (start+47) w =
    .tail (address (start+49)) (put (put w 11 (op.plus (w 13) 0)) 12 (op.plus (w 14) 0))
  call : Replay.callTarget code (start+49) = some (address 49154)

theorem CopyCode.run (code : CopyCode (loadLinked text 0) start)
    (layout : Layout (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+46) w m)
    (payload : Payload domain v w pc m ptr xs.length dest)
    (value : SourceOp.Borrow domain m ptr xs)
    (room : dest + xs.length ≤ 2^64) (mapped : Mapped domain xs.length dest)
    (apart : ∀ i, base v ≤ i → i < v 2 → i < dest ∨ dest+xs.length ≤ i) :
    Link.ThroughMoves text domain (fun back =>
      Batch.CallResult text domain back v pc (Link.moveBytes m dest ptr xs.length) true) s := by
  have branch := code.empty rv w
  rw [payload.size] at branch
  by_cases empty : xs.length = 0
  · rw [if_pos empty] at branch
    have noWrite : Link.moveBytes m dest ptr xs.length = m :=
      funext fun k => if_neg (by omega)
    rw [noWrite]
    exact .done (layout.finish payload.toFrame image
      (hit.then_tail image (by decide) branch) (ok := true) payload.ok)
  rw [if_neg empty] at branch
  have next := hit.then_tail image (by decide) branch
  let r := put (put (put w 11 ptr) 12 xs.length) 1 (address (start+51))
  have := value.room
  have invoke : Link.AtPC text domain s (fuel+5) 49154 r m := by
    have args := next.then_tail image (by decide) (code.setup rv w)
    apply args.then_tail image (k := 2) (by decide)
    rw [Replay.direct_call code.call, payload.data, payload.size,
      show rv.plus ptr 0 = ptr from Nat.mod_eq_of_lt (by omega),
      show rv.plus xs.length 0 = xs.length from Nat.mod_eq_of_lt (by omega)]
  have slot : r 10 = dest := payload.slot
  have abi : Link.MoveCall domain r (start+51) := by
    refine ⟨rfl, ?_, ?_, Nat.le_of_lt value.room, value.mapped⟩
    · rw [slot]; exact room
    rw [slot]; exact mapped
  refine .call invoke abi ?_
  intro back u ready mem same
  rw [slot] at mem
  have restore : Restores w u := by
    intro i ra q
    rw [same i ra q]
    have ne : i ≠ 11 ∧ i ≠ 12 := by simp [volatile] at q; omega
    simp only [r, put, ne, ra, ↓reduceIte]
  have frame : Frame domain v u pc (Link.moveBytes m dest ptr xs.length) :=
    payload.restored restore fun k lo hi => if_neg (by have := apart k lo hi; omega)
  exact .done ⟨_, layout.resume frame image ready mem (ok := true)
    ((restore 8 (by decide) rfl).trans payload.ok)⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.BankStore

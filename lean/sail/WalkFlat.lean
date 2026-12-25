import WalkMarker

/-! An ordinary leaf may return a success marker even in execution
mode with no budget left. Only nonmarkers reach the scan/debit split. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open CSource.Charge

structure Flat (text : List Nat) (start : Nat) : Prop where
  image : Link.Image text
  push : Entry (loadLinked text 0) start
  marker : Marker (loadLinked text 0) start
  cost : Debit (loadLinked text 0) start
  pop : Link.Epilogue (loadLinked text 0) (start+161) 80 slots

variable {domain : Nat → Prop} {v w : Registers} {pc p len start fuel : Nat}
  {m : RAM} {s : Cpu} {text : List Nat} {b : UInt8} {bs : List UInt8}
  {work : Work} {calls : UInt32}

def FlatResult (text : List Nat) (domain : Nat → Prop) (s : Cpu) (start pc : Nat)
    (v w : Registers) (m : RAM) (b : UInt8) (bs : List UInt8) (work : Work) (calls : UInt32) :=
  if early b then
    Wire.frame b bs = some .success ∧
      ∃ cost t, Preserved v t ∧ t 10 = 2 ∧ Link.AtPC text domain s cost pc t m
  else
    ∃ cost t, Scratch w t ∧
      if v 11 ≠ 0 then Link.AtPC text domain s cost (start+63) t m
      else Charged text domain s start pc cost v t m work calls

private theorem Flat.fromMarker (code : Flat text start)
    (hit : Link.AtPC text domain s fuel (start+99) w m)
    (hdr : w 15 = b.toNat) (upper : w 14 = hi b) (lower : w 8 = lo b)
    (mode : w 11 = v 11) (machine : w 18 = v 10)
    (frame : ∀ t, Scratch w t → Frame domain v pc t m)
    (meter : ¬ early b → v 11 = 0 → Meter domain v m work calls) :
    FlatResult text domain s start pc v w m b bs work calls := by
  obtain ⟨cost, t, scratch, status, after⟩ := code.marker.path code.image hit hdr upper lower
  unfold FlatResult
  split
  · rename_i marked
    rw [if_pos marked] at after
    obtain ⟨u, abi, value, done⟩ := (frame t scratch).finish code.pop code.image after
      (Restores.refl _) (fun _ _ _ => rfl)
    exact ⟨early_frame b bs marked, _, u, abi, value.trans status, done⟩
  rename_i normal
  rw [if_neg normal] at after
  have test := code.push.scan t
  rw [scratch 11 (by decide) (by decide) (by decide), mode] at test
  refine ⟨cost+1, t, scratch, ?_⟩
  split
  · rename_i scan
    rw [if_pos scan] at test
    exact after.then_tail code.image (by decide) test
  rename_i exec
  rw [if_neg exec] at test
  have arg := (scratch 18 (by decide) (by decide) (by decide)).trans machine
  exact code.cost.run code.image code.pop (after.then_tail code.image (by decide) test)
    (frame t scratch) arg (meter normal (by omega))

theorem Flat.run (code : Flat text start) (entry : Ready s v (ptr start))
    (ram : Covers s m domain) (h : Caller domain v pc p len)
    (input : OperandReader (v 12) p len m (b::bs))
    (bound : v 10+360 ≤ 2^64) (field : Mapped domain 8 (v 10+352))
    (null : readLE (consumed v len b bs m) 8 (v 10+352) = 0)
    (meter : ¬ early b → v 11 = 0 → Meter domain v (consumed v len b bs m) work calls) :
    FlatResult text domain s start pc v (fetched v p len 0 b bs)
      (consumed v len b bs m) b bs work calls := by
  have begin_ := code.push.enter code.image entry ram h input
  have read := code.push.readHeader code.image begin_ h input bound field null
  rw [if_pos rfl] at read
  exact code.fromMarker read rfl rfl rfl rfl rfl
    (fun _ scratch => h.frame scratch.restores) meter

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch

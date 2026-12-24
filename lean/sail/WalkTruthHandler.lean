import WalkTruthLengths

/-! Enter a well-framed packed IF after its dispatch debit.
  Use the checked frame counters and the actual selector and
  CompactSize reads before invoking the execution helper. -/
namespace RegScript.RV64.SailProof.WalkBatch.Conditional

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open BatchId Verifier

variable {domain : Nat → Prop} {v u w t r : Registers} {s : Cpu} {m a z : RAM}
  {text : List Nat} {pc start source byte compact fuel p len n pos mid stop : Nat}
  {sel b : UInt8} {bs : List UInt8} {acc : Bool}
variable {yes : Bool}
variable {ord : Option Nat} {value : Option (List UInt8)} {d : Nat}
variable {left right i j : Nat} {rest body : List UInt8}
variable {addr : Nat} {bytes : List Nat}

theorem Execution.selector (code : Execution text start byte compact source)
    (h : Caller domain v pc p len) (stack : Stack domain v)
    (apart : v 12+472 ≤ v 2-256 ∨ v 2 ≤ v 12)
    (small : n < 36) (fits : len < 2^32) (depth : readLE m 4 (v 12+460) = n)
    (env : Environment domain v m ord) (resolve : Resolve text domain v m source ord sel value)
    (execute : v 11 = 0)
    (hit : Link.AtPC text domain s fuel (start+233) w m)
    (live : Frame domain v pc w m) (rd : w 12 = v 12)
    (mode : w 11 = v 11) (machine : w 18 = v 10)
    (input : OperandReader (v 12) p len m (sel::bs))
    (first : VM.readCompact bs = some (left, rest))
    (second : VM.readCompact rest = some (right, body)) (valid : left+right ≤ body.length) :
    BranchReply text domain s v pc m n len (len-body.length)
      (len-body.length+left) (len-body.length+left+right) (value.bind (ReleaseControl.branchTruth sel)) := by
  obtain ⟨t, frame, ok, back, data, reader, flag, saved⟩ :=
    code.reader.selectorByte h hit live input rd mode
  change t 10 = 1 at ok
  have check := code.reader.prefix_.test t
  rw [if_neg (by omega)] at check
  have next := back.then_tail code.reader.exit_.image (by decide) check
  have := h.top
  have := h.room
  have same : Outside v (localByte v len 23 (sel::bs) m) m :=
    fun k lo hi => localByte.outside k (by omega) hi
  have count : readLE (localByte v len 23 (sel::bs) m) 4 (v 12+460) = n :=
    (read_same _ _ (fun k lo hi => same k (by omega) (by omega))).trans depth
  exact (code.lengths h stack apart small fits count (env.keep same) (resolve.keep same) execute next
    frame reader flag (saved.trans machine) localByte.value data first second valid).before same

theorem Execution.handler (code : Execution text start byte compact source)
    (headers : Headers text bytes addr start)
    (h : Caller domain v pc p len) (stack : Stack domain v)
    (apart : v 12+472 ≤ v 2-256 ∨ v 2 ≤ v 12)
    (fits : len < 2^32) (depth : readLE m 4 (v 12+460) = i+j)
    (loops : readLE m 4 (v 12+464) = j) (room : i < 32) (limited : j ≤ 4)
    (env : Environment domain v m ord) (resolve : Resolve text domain v m source ord sel value)
    (execute : v 11 = 0) (pool : d ≠ 0)
    (entered : AtHandler text domain s start pc v (fetched v p len d 0x53 (sel::bs)) m
      (WalkBatch.offset d 0x53))
    (input : OperandReader (v 12) p len m (sel::bs))
    (first : VM.readCompact bs = some (left, rest))
    (second : VM.readCompact rest = some (right, body)) (valid : left+right ≤ body.length) :
    BranchReply text domain s v pc m (i+j) len (len-body.length)
      (len-body.length+left) (len-body.length+left+right) (value.bind (ReleaseControl.branchTruth sel)) := by
  rw [WalkBatch.offset, if_neg (not_or.mpr ⟨pool, by decide⟩),
    show WalkBatch.handler 0x53 = 226 by decide] at entered
  obtain ⟨_, w, keep, frame, hit⟩ := entered
  have group := headers.dispatch.group rv w
  dsimp only at group
  have hdr : w 15 = rv.plus 0 83 := keep 15 (by decide) (by decide) (by decide) (by decide)
  rw [if_neg (fun ne => ne hdr)] at group
  have next := hit.then_tail headers.image (by decide) group
  have reader : w 12 = v 12 := keep 12 (by decide) (by decide) (by decide) (by decide)
  have flag : w 11 = v 11 := keep 11 (by decide) (by decide) (by decide) (by decide)
  have saved : w 18 = v 10 := keep 18 (by decide) (by decide) (by decide) (by decide)
  obtain ⟨live, rd, mode, machine, step⟩ := code.reader.checkDepth next
    (frame.write 10 _ (by decide)) stack (Nat.le_of_lt room) limited reader depth loops
  rw [if_neg (by omega)] at step
  exact code.selector h stack apart (by omega) fits depth env resolve execute step live rd
    (mode.trans flag) (machine.trans saved) input first second valid

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Conditional

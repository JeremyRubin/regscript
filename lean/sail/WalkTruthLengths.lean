import WalkTruthEnter

/-! Fetch both CompactSize lengths through the linked readers.
  The selector byte and first size survive the second read.
  Keep the machine register live until the branch call. -/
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

theorem Execution.call (code : Execution text start byte compact source)
    (h : Caller domain v pc p len) (stack : Stack domain v)
    (apart : v 12+472 ≤ v 2-256 ∨ v 2 ≤ v 12)
    (small : n < 36) (fits : len < 2^32) (depth : readLE m 4 (v 12+460) = n)
    (env : Environment domain v m ord) (resolve : Resolve text domain v m source ord sel value)
    (execute : v 11 = 0)
    (hit : Link.AtPC text domain s fuel (start+250) w m)
    (live : Frame domain v pc w m) (rd : w 8 = v 12) (mode : w 9 = v 11)
    (machine : w 18 = v 10) (selector : readLE m 1 (base v+23) = sel.toNat)
    (first : readLE m 8 (base v+24) = left)
    (second : readLE m 8 (base v+8) = right)
    (input : OperandReader (v 12) p len m bs) (valid : left+right ≤ bs.length) :
    BranchReply text domain s v pc m n len (len-bs.length)
      (len-bs.length+left) (len-bs.length+left+right) (value.bind (ReleaseControl.branchTruth sel)) := by
  obtain ⟨_, ready, back, saved, reader, slot, l, r, flag, ptr, selReg, next⟩ :=
    code.reader.startBranch h hit live stack small depth rd mode first second
  rw [machine, show rv.plus (v 10) 0 = v 10 from Nat.mod_eq_of_lt (h.fits 10)] at ptr
  exact code.enter h stack apart small fits depth env resolve next ready back saved slot reader
    l r (flag.trans execute) ptr (selReg.trans selector) input valid

theorem Execution.lengths (code : Execution text start byte compact source)
    (h : Caller domain v pc p len) (stack : Stack domain v)
    (apart : v 12+472 ≤ v 2-256 ∨ v 2 ≤ v 12)
    (small : n < 36) (fits : len < 2^32) (depth : readLE m 4 (v 12+460) = n)
    (env : Environment domain v m ord) (resolve : Resolve text domain v m source ord sel value)
    (execute : v 11 = 0)
    (hit : Link.AtPC text domain s fuel (start+240) w m)
    (live : Frame domain v pc w m) (rd : w 8 = v 12) (mode : w 9 = v 11)
    (machine : w 18 = v 10) (selector : readLE m 1 (base v+23) = sel.toNat)
    (input : OperandReader (v 12) p len m bs)
    (first : VM.readCompact bs = some (left, rest))
    (second : VM.readCompact rest = some (right, body)) (valid : left+right ≤ body.length) :
    BranchReply text domain s v pc m n len (len-body.length)
      (len-body.length+left) (len-body.length+left+right) (value.bind (ReleaseControl.branchTruth sel)) := by
  have startLeft := code.reader.length h hit live input rd mode (by decide) code.reader.prefix_.yes
  rw [first] at startLeft
  obtain ⟨_, t, frame, same, rd', mode', machine', next, data, val⟩ := startLeft
  have startRight := code.reader.length h next frame data rd' mode' (by decide) code.reader.prefix_.no
  rw [second] at startRight
  obtain ⟨_, r, held, changed, rd'', mode'', machine'', last, range, size⟩ := startRight
  have := h.top
  have := h.room
  have := h.reader
  have keep := changed.trans same
  apply BranchReply.before _ keep
  refine code.call h stack apart small fits ?_ (env.keep keep) (resolve.keep keep) execute last held rd'' mode''
    (machine''.trans (machine'.trans machine)) ?_ ?_ size range valid
  · exact (read_same _ _ (fun k lo hi => keep k (by omega) (by omega))).trans depth
  · refine (read_same _ _ ?_).trans selector
    intro k lo hi
    rw [Verifier.Compact.outside k (by omega) (by omega),
      Verifier.Compact.outside k (by omega) (by omega)]
  exact (read_same _ _ (fun k lo hi =>
    Verifier.Compact.outside k (by omega) (by omega))).trans val

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Conditional

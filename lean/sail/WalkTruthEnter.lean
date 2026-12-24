import WalkTruthExit

/-! Use the same two range checks as the scan. In execution mode
  a well-framed instruction reaches source selection after the
  helper saves its registers. -/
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

structure Execution (text : List Nat) (start byte compact source : Nat) : Prop where
  reader : Reader text start byte compact
  truth : TruthCode (loadLinked text 0) start source
  select : SourceOp.Code (loadLinked text 0) source

def outcome (sel : UInt8) (ord : Option Nat) :=
  (SourceOp.immediateValue ord sel).bind (ReleaseControl.branchTruth sel)

structure Environment (domain : Nat → Prop) (v : Registers) (m : RAM) (ord : Option Nat) : Prop where
  room : v 10+360 ≤ 2^64
  inputs : ∀ {a}, Outside v a m → ∀ t : Registers, t 10 = v 10 → t 12 = layout.bottom v+8 →
    SourceOp.Inputs domain t a ord

theorem Environment.keep (env : Environment domain v m ord) (same : Outside v a m) :
    Environment domain v a ord :=
  ⟨env.room, fun later => env.inputs (later.trans same)⟩

private theorem Execution.choose (code : Execution text start byte compact source)
    (h : Caller domain v pc p len) (stack : Stack domain v)
    (apart : v 12+472 ≤ v 2-256 ∨ v 2 ≤ v 12)
    (small : n < 36) (fits : len < 2^32) (depth : readLE m 4 (v 12+460) = n)
    (env : Environment domain v m ord) (resolve : Resolve text domain v m source ord sel value)
    (hit : Link.AtPC text domain s fuel (start+604) r a)
    (held : Nested layout domain v pc u m r a) (back : u 1 = address (start+264))
    (saved : u 8 = v 12) (slot : r 12 = v 12+12*n+24) (rd : r 11 = v 12)
    (middle : r 14 = pos+left) (other : r 15 = right) (exec : r 16 = 0)
    (machine : r 10 = v 10) (cond : r 13 = sel.toNat) (splitPC : r 8 = pos+left)
    (cursor : readLE a 8 (v 12+16) = pos) (size : readLE m 8 (v 12+8) = len)
    (within : pos+left+right ≤ len) :
    BranchReply text domain s v pc m n len pos (pos+left) (pos+left+right) (value.bind (ReleaseControl.branchTruth sel)) := by
  have image := code.reader.exit_.image
  have mode := code.reader.enter.scan rv r
  rw [if_pos exec] at mode
  have step := hit.then_tail image (by decide) mode
  have resume : rv.plus (r 14) (r 15) = pos+left+right := by
    rw [middle, other]
    exact Nat.mod_eq_of_lt (by omega)
  have fields : Target v (put r 9 (rv.plus (r 14) (r 15))) n
      (pos+left) (pos+left+right) :=
    ⟨rd, slot, splitPC, resume⟩
  have test := code.truth.evaluate image code.select step (held.write 9 _ (by decide))
    h cursor fields stack small machine env.room cond (env.inputs held.same) held.same resolve
  exact test.exit code.reader code.truth h stack apart small fits within back saved size depth

theorem Execution.enter (code : Execution text start byte compact source)
    (h : Caller domain v pc p len) (stack : Stack domain v)
    (apart : v 12+472 ≤ v 2-256 ∨ v 2 ≤ v 12)
    (small : n < 36) (fits : len < 2^32) (depth : readLE m 4 (v 12+460) = n)
    (env : Environment domain v m ord) (resolve : Resolve text domain v m source ord sel value)
    (hit : Link.AtPC text domain s fuel (start+583) w m)
    (live : Frame domain v pc w m) (back : w 1 = address (start+264))
    (saved : w 8 = v 12) (slot : w 12 = v 12+12*n+24) (rd : w 11 = v 12)
    (size : w 14 = left) (other : w 15 = right) (exec : w 16 = 0)
    (machine : w 10 = v 10) (cond : w 13 = sel.toNat)
    (input : OperandReader (v 12) p len m bs) (valid : left+right ≤ bs.length) :
    BranchReply text domain s v pc m n len (len-bs.length)
      (len-bs.length+left) (len-bs.length+left+right) (value.bind (ReleaseControl.branchTruth sel)) := by
  have := input.remaining
  have image := code.reader.exit_.image
  obtain ⟨frame, first⟩ := code.reader.checkFirst hit live stack fits rd size input
  rw [if_pos (by omega)] at first
  obtain ⟨active, data, next⟩ := layout.push code.reader.enter.push image first frame h
    (m := m) (fun _ _ _ => rfl) input
  let t := put (bounds rv w len (len-bs.length)) 2 (layout.bottom v)
  obtain ⟨held, middle, splitPC, passed⟩ :=
    code.reader.checkSecond (w := t) next active fits rfl rfl size other (by omega) data
  rw [if_pos (by omega)] at passed
  exact code.choose (r := splitAt rv t) h stack apart small fits depth env resolve passed held
    back saved slot rd middle other exec machine cond splitPC data.pos input.size (by omega)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Conditional

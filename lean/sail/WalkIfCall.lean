import WalkIfEnter

/-! Scan IF in place, retaining the shared invalid exits for oversized arms. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Conditional

open Native.Scan

variable {domain : Nat → Prop} {v u w t : Registers} {pc p len start byte compact fuel : Nat}
  {m a z : RAM} {s : Cpu} {text : List Nat} {bs rest wire : List UInt8} {fs : List Saved}
  {n pos yes no d addr : Nat} {cond : UInt8} {bytes : List Nat}
  {mid stop : Nat}

theorem bounds.fields (op : Alu) (w : Registers) (len pos yes : Nat) :
    let t := bounds op w len pos yes
    t 11 = len ∧ t 13 = pos ∧ t 14 = yes ∧ t 9 = w 9 ∧ t 8 = w 8 ∧ t 18 = w 18 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem splitAt.fields (op : Alu) (w : Registers) (no : Nat) :
    let t := splitAt op w no
    t 11 = w 11 ∧ t 9 = w 9 ∧ t 8 = w 8 ∧ t 18 = w 18 ∧ t 12 = no :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem slotRegs.fields (op : Alu) (w : Registers) (n : Nat) :
    let t := slotRegs op w n
    t 11 = w 11 ∧ t 9 = w 9 ∧ t 19 = w 19 ∧ t 18 = w 18 :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem Reader.call (r : Reader text start byte compact)
    (h : Caller domain v pc p len) (hit : Link.AtPC text domain s fuel (start+211) w a)
    (live : Frame domain v pc w a) (stack : Stack domain v) (apart : v 12+472 ≤ v 2-4000 ∨ v 2 ≤ v 12)
    (small : fs.length < 36) (fits : len < 2^32) (fields : ScanStack v a fs)
    (input : OperandReader (v 12) p len a bs) (rd : w 9 = v 12)
    (mode : w 8 = v 11) (scanning : v 11 ≠ 0)
    (firstSize : readLE a 8 (base v+24) = yes)
    (secondSize : readLE a 8 (base v+16) = no) :
    ScanReply text domain s v pc a (arms len fs yes no bs) := by
  obtain ⟨f, first⟩ := r.checkFirst h hit live stack fits rd firstSize input
  have remaining := input.remaining
  unfold arms
  by_cases l : yes ≤ bs.length
  · rw [if_pos l]
    rw [if_neg (by omega)] at first
    obtain ⟨size, cursor, count, saved, flag, _⟩ := bounds.fields rv w len (len-bs.length) yes
    obtain ⟨g, splitPC, middle, second⟩ := r.checkSecond
      (len := len) (pos := len-bs.length) (yes := yes) h first f fits size cursor count
      (by omega) secondSize
    by_cases right : no ≤ bs.length-yes
    · rw [if_pos right]
      rw [if_neg (by omega)] at second
      let t := bounds rv w len (len-bs.length) yes
      obtain ⟨limit, src, mode', _, other⟩ := splitAt.fields rv t no
      obtain ⟨out, _, left, _⟩ := slotRegs.fields rv (splitAt rv t no) fs.length
      obtain ⟨frame, slot, reader, resume, step⟩ :=
        r.prepare (no := no) second g stack small fields.depth (src.trans (saved.trans rd))
          (mode'.trans (flag.trans mode)) middle other (by omega)
      rw [if_neg scanning] at step
      exact r.accept h step frame stack apart small fits fields slot reader
        (out.trans (limit.trans size)) resume (left.trans splitPC) (by omega) input.pos
    rw [if_neg right]
    rw [if_pos (by omega)] at second
    exact r.reject (second.then_tail r.exit_.image (by decide) (r.prefix_.full rv _))
      (g.write 10 _ (by decide)) rfl
  rw [if_neg l]
  rw [if_pos (by omega)] at first
  exact r.reject (first.then_tail r.exit_.image (by decide) (r.prefix_.full rv _))
    (f.write 10 _ (by decide)) rfl

end Conditional

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch

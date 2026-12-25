import ExecSegmentPluralStart
import ExecSegmentPluralLoop

/-! Link shortening and copying. The outputs are exactly the selected
  suffix and its old bytes remain available to later consumers. -/
namespace RegScript.RV64.SailProof.SegmentOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {domain : Nat → Prop} {valid : Nat → Nat → Prop} {s : Cpu}
  {v w t u : Registers} {m a z : RAM} {text : List Nat}
  {start pc fuel p pool lengths arena i n k f j first : Nat}
  {b : ReleaseDirectory.Bank} {bank : ReleaseMachine.Bank} {banks : List ReleaseMachine.Bank}
  {sel : UInt8} {xs : Bytes} {values : List Bytes}

def PluralSuccess (text : List Nat) (domain : Nat → Prop) (s : Cpu) (v : Registers)
    (pc start : Nat) (m : RAM) (i n pool k : Nat) (bank : ReleaseMachine.Bank)
    (valid : Nat → Nat → Prop) :=
  ∃ fuel t a, Live domain v t pc a i (n+k) ∧ PluralWrites v pool n k a m ∧
    readLE a 4 (pool+12) = bank.values.length-k ∧
    Descriptors domain a (v 12+16*n) (bank.values.drop (bank.values.length-k)) valid ∧
    Link.AtPC text domain s fuel (start+60) t a

theorem PluralCode.suffix (code : PluralCode (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+81) w m)
    (live : Live domain v w pc m i n)
    (input : PluralInput domain v m pool lengths arena banks valid)
    (row : FirstRow domain v m pool lengths arena bank b first valid)
    (ptr : w 10 = pool) (tag : w 11 = 127+k) (amt : w 24 = k)
    (size : w 16 = bank.values.length)
    (positive : 0 < k) (enough : k ≤ bank.values.length) (limit : n+k ≤ 64) :
    PluralSuccess text domain s v pc start m i n pool k bank valid := by
  let off := bank.values.length-k
  let a := storeLE m 4 (pool+12) off
  let suffix := bank.values.drop off
  obtain ⟨t, prepared, short⟩ :=
    code.readRow image hit live input row.data ptr tag amt size positive enough
  have changed : PluralWrites v pool 0 64 a m :=
    fun r _ outside => store_outside _ _ _ _ r (by omega)
  have enter := short.then_tail image (by decide) (code.beginLoop rv t)
  have cursor := prepared.cursor input row.data positive enough limit
  have items (d : Nat) (xs : Bytes) (item : suffix[d]? = some xs) :
      bank.values[off+d]? = some xs := by
    rw [← List.getElem?_drop]
    exact item
  have count : suffix.length = k := by
    unfold suffix off
    rw [List.length_drop]
    omega
  have ne : suffix ≠ [] := by intro eq; rw [eq, List.length_nil] at count; omega
  obtain ⟨_, _, z, current, later, spans, done⟩ :=
    code.copy image enter cursor input changed row items ne (by rw [count]) limit
  have := input.before
  have := row.data.countBound
  refine ⟨_, _, z, current, ?_, ?_, spans, done⟩
  · intro r outside away
    exact (later r outside).trans (store_outside _ _ _ _ r (by omega))
  exact (read_same _ _ (fun r lo hi => later r (by omega))).trans
    (read_store _ _ _ _ (by change bank.values.length-k < 2^32; omega))

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.SegmentOp

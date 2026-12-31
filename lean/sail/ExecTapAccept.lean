import ExecTapActivity

/-! The funded route debits exactly once and consumes the specified prefix. Frame scratch, the bank cursor, and the four counter words are its only possible writes. -/
namespace RegScript.RV64.SailProof.ExtensionOp.Tap

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1900000

open Verifier Extensions

variable {domain : Nat → Prop} {v w t u r : Registers} {s : Cpu} {m a z : RAM}
  {text : List Nat} {pc fuel start byte operand word sha update writer : Nat}
  {sp machine pool idx p q n i : Nat} {xs ys : Bytes}
  {first : Bool} {post : Cpu → Prop} {raw : RAM} {len depth cap count : Nat}
  {siblings : List Bytes}
  {row storage offset : Nat}
  {d : Ring}
  {id banks : Nat} {b : ReleaseDirectory.Bank}

open CSource.Charge WalkBatch WalkBatch.Preflight
variable {work : Work}

theorem Code.accept (code : Code (loadLinked text 0) start byte operand word sha writer)
    (image : Link.Image text) (stream : Sha.Resume.Code (loadLinked text 0) sha update)
    (compress : Sha.Update.Code (loadLinked text 0) update)
    (hit : Link.AtPC text domain s fuel (start+67) w m)
    (live : Active domain v w pc m d depth) (meter : Meter domain v m work)
    (fee : w 11 = Compute.path 128 depth 0) (balance : w 12 = work.remaining.toNat)
    (available : w 10 = count) (funded : Compute.path 128 depth 0 ≤ work.remaining.toNat)
    (data : SourceOp.Row domain m d.row storage b idx count)
    (node : Node domain (base v) m p xs) (clear : SourceOp.MeterClear (v 10) p xs.length)
    (cells : Siblings domain (base v) (paid v m work depth) (v 10) d idx siblings)
    (ro : Constants domain m) (short : depth ≤ 128) (enough : depth ≤ count)
    (len : siblings.length = depth)
    (above : v 2 ≤ d.row) (below : d.row+16 ≤ v 10)
    (ring : p+32 ≤ d.row+8 ∨ d.row+16 ≤ p)
    (counters : p+32 ≤ v 10+28 ∨ v 10+36 ≤ p)
    (resume : ∀ back f t a q, Link.AtPC text domain back f (start+197) t a →
      Output domain v t pc a q (siblings.foldl TapPath.parent xs) →
      ((q = p ∧ siblings.foldl TapPath.parent xs = xs) ∨ q = base v+33) →
      (∀ j, (j < base v-720 ∨ base v+168 ≤ j) → (j < d.row+8 ∨ d.row+16 ≤ j) →
        a j = hashReceipt v (paid v m work depth) depth (3*depth) j) →
      readLE a 4 (d.row+8) = newHead (Deque.index idx depth d.cap) depth count →
      readLE a 4 (d.row+12) = count-depth → Link.ThroughMemory text domain post back) :
    Link.ThroughMemory text domain post s := by
  obtain ⟨r,entered,charged,cursor,avail⟩ := code.pay image hit live meter fee balance
    available funded data
  have := live.stack.top
  have := live.stack.space.below
  have := meter.high
  have src := node.paid (n := depth) live.stack meter clear
  have fresh : Constants domain (paid v m work depth) :=
    ro.keep (fun j lo => paid.keep (by omega))
  have countEq : readLE (paid v m work depth) 4 (d.row+12) = count :=
    (read_same _ _ (fun j lo hi => paid.keep (by omega))).trans data.countEq
  refine code.root image stream compress entered charged cursor avail src cells fresh countEq
    data.countBound short enough len ?_
  intro back f t a q done out location same
  have inside : Deque.index idx depth d.cap < 520000 := Nat.lt_of_lt_of_le
    (Deque.index_lt cells.inside (by rw [← len]; exact cells.enough)) cells.small
  have free : q+32 ≤ d.row+8 ∨ d.row+16 ≤ q := by
    rcases location with h|h <;> omega
  have off : q+32 ≤ v 10+28 ∨ v 10+36 ≤ q := by
    rcases location with h|h <;> omega
  obtain ⟨u,next,result⟩ := code.publish image done out meter above below short data.countBound
    inside free off
  obtain ⟨head,amount⟩ := published.fields (depth := depth) (m := a) below inside data.countBound
  exact resume _ _ _ _ _ next result location (fun _ => published.agrees below (by omega) same)
    head amount

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ExtensionOp.Tap

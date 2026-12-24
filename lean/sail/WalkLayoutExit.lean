import WalkDescriptorScan

/-! The implicit bank path still has the routine count in s2. With
  declared banks the verifier reloads that count from deque state. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Preflight

open Native.Scan CSource.ReleaseScan

variable {domain : Nat → Prop} {v r w t u : Registers} {s : Cpu} {m a z : RAM}
  {text bytes : List Nat} {origin len site fuel dest pc reader slot i j n value size : Nat}
  {xs ys tail : ReleaseDirectory.Wire} {b : Compute.Byte}
  {result : Option (Nat × ReleaseDirectory.Wire)} {word byte addr : Nat}
  {program : List UInt8} {dir : ReleaseControl.Directory}
  {field : ReleaseDirectory.Descriptor} {fields : List ReleaseDirectory.Descriptor}
variable {first : Bool} {part : FieldPart}
variable {lo hi : Compute.Byte}
variable {answer : Option (ReleaseDirectory.Descriptor × ReleaseDirectory.Wire)}
variable {caller : Registers} {total : Nat}
variable {batch : Option (List ReleaseDirectory.Descriptor × ReleaseDirectory.Wire)}
variable {take cost : Nat} {plan : NanoBase.DirectorySpans.Plan}
variable {hdr : Compute.Header} {banks : List ReleaseDirectory.Bank} {used : Nat}
variable {implicitBank : Bool} {banksLeft offset cap codeWord cursor : Nat}

def bankEndPC (site : Nat) (implicitBank : Bool) :=
  if implicitBank then site-148 else site-143

def checkRoutines (op : Alu) (w : Registers) := put w 21 (op.addWord (w 18) 0)

def loadRoutines (op : Alu) (w : Registers) (n : Nat) :=
  checkRoutines op (put w 18 (op.signed 32 n))

structure BankEnd (code : List Insn) (site : Nat) : Prop where
  implicitCount : ∀ op w, runSegment code op 2 (site-148) w =
    let t := checkRoutines op w
    if t 21 ≠ 0 then .tail (address (site-140)) t else .tail (address (site-146)) t
  empty : ∀ w, runSegment code rv 1 (site-146) w = .tail (address (site-40)) w
  explicitCount : ∀ op w, runSegment code op 3 (site-143) w =
    .read 4 (op.plus (w 20) 0) fun n =>
    let t := loadRoutines op w n
    if t 21 = 0 then .tail (address (site-40)) t else .tail (address (site-140)) t

theorem TableArgs.countAddress (args : TableArgs domain v w) (bounds : FieldBounds domain v origin len) :
    rv.plus (w 20) 0 = v 2+9728 := by
  have := bounds.room
  have := args.state
  have := args.base
  exact (Nat.mod_eq_of_lt (show w 20+0 < 2^64 by omega)).trans (by omega)

private theorem signedCount (small : n ≤ 255) :
    rv.signed 32 n = n ∧ rv.addWord n 0 = n := by
  have sign : rv.signed 32 n = n := if_pos (by omega)
  refine ⟨sign, ?_⟩
  change sx 32 ((n+0) % 2^32) = n
  rw [Nat.mod_eq_of_lt (by omega)]
  exact sign


private theorem reloadFacts (op : Alu) (w : Registers) (n : Nat) :
    let t := loadRoutines op w n
    FieldSaved w t ∧ t 18 = op.signed 32 n ∧ t 21 = op.addWord (op.signed 32 n) 0 :=
  ⟨((FieldSaved.refl w).write 18 _ (by decide)).write 21 _ (by decide), rfl, rfl⟩

theorem BankEnd.explicit (code : BankEnd (loadLinked text 0) site) (image : Link.Image text)
    (args : TableArgs domain v w) (bounds : FieldBounds domain v origin len)
    (hit : Link.AtPC text domain s fuel (site-143) w m)
    (loaded : readLE m 4 (v 2+9728) = n) (small : n ≤ 255) :
    ∃ t, Link.AtPC text domain s (fuel+3) (fieldsPC site n) t m ∧
      FieldSaved w t ∧ t 18 = n ∧ t 21 = n := by
  obtain ⟨same, count, test⟩ := reloadFacts rv w n
  rw [(signedCount small).1, (signedCount small).2] at test
  refine ⟨_, ?_, same, count.trans (signedCount small).1, test⟩
  apply hit.then_segment image (by decide)
  rw [code.explicitCount, args.countAddress bounds]
  refine Link.Reaches.load (fun k lo hi => bounds.stack k (by omega) (by omega)) loaded ?_
  dsimp only
  rw [test, fieldsPC]
  split <;> exact Link.Reaches.tail _ _ _ _

theorem BankEnd.implicitPath (code : BankEnd (loadLinked text 0) site) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (site-148) w m)
    (count : w 18 = n) (small : n ≤ 255) :
    ∃ steps t, Link.AtPC text domain s steps (fieldsPC site n) t m ∧
      FieldSaved w t ∧ t 18 = n ∧ t 21 = n := by
  have test : checkRoutines rv w 21 = n := by
    change rv.addWord (w 18) 0 = n
    rw [count, (signedCount small).2]
  have branch := code.implicitCount rv w
  dsimp only at branch
  rw [test] at branch
  have same := (FieldSaved.refl w).write 21 (rv.addWord (w 18) 0) (by decide)
  unfold fieldsPC
  split
  · rename_i empty
    rw [if_neg (fun ne => ne empty)] at branch
    have skip := hit.then_tail image (by decide) branch
    exact ⟨_, _, skip.then_tail image (by decide) (code.empty _), same, count, test⟩
  · rename_i positive
    rw [if_pos positive] at branch
    exact ⟨_, _, hit.then_tail image (by decide) branch, same, count, test⟩


theorem BankEnd.enter (code : BankEnd (loadLinked text 0) site) (image : Link.Image text)
    (args : TableArgs domain v w) (bounds : FieldBounds domain v origin len)
    (hit : Link.AtPC text domain s fuel (bankEndPC site implicitBank) w m)
    (count : implicitBank = true → w 18 = n)
    (loaded : readLE m 4 (v 2+9728) = n) (small : n ≤ 255)
    (lenReg : w 9 = len) (input : FieldReader v m origin len xs) :
    ∃ t, FieldSaved w t ∧ AtFields text domain s v t m site origin len n xs := by
  have run : ∃ steps t, Link.AtPC text domain s steps (fieldsPC site n) t m ∧
      FieldSaved w t ∧ t 18 = n ∧ t 21 = n := by
    cases implicitBank
    · exact ⟨_, code.explicit image args bounds hit loaded small⟩
    exact code.implicitPath image hit (count rfl) small
  obtain ⟨_, t, next, same, size, test⟩ := run
  exact ⟨t, same, same.args args next, bounds, ⟨_, next⟩, fun _ => ⟨size, test⟩, small,
    (same 9 rfl (by decide)).trans lenReg, input⟩

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch

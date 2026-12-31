import Zstd.Sequence.Reuse
import Zstd.Sequence.Calls

/-! All three table calls test a0 before falling through. A failed
    call keeps the block's spill slots live and branches to one shared
    epilogue. A successful call advances only the input cursor, its
    log and its own table range. -/
namespace RegScript.RV64.SailProof.ZstdOp

open Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

namespace Block

def TableFailed (domain : Nat → Prop) (u : Registers) (m : RAM) (work : Nat) (s : Cpu)
    (setup : TableSetup u m := .plain u m) :=
  ∃ fuel v z, Fixed u v ∧ Stable u m work z setup ∧ Link.AtPC text domain s fuel (ZstdPC.block+502) v z

def AfterTable (domain : Nat → Prop) (u : Registers) (m : RAM) (work : Nat)
    (setup : TableSetup u m) (r : Registers) (a : RAM) (index pc : Nat)
    (decoded : Option (Zstd.Table × ByteArray))
    (s : Cpu) :=
  match decoded with
  | none => TableFailed domain u m work s setup
  | some (table,rest) => ∃ fuel v z, Preserved r v ∧
      Link.AtPC text domain s fuel (pc+1) v z ∧ Table.Kept r a z ∧
      Stable u m work z setup ∧ Cursor u z rest ∧ Installed u work z index table

variable {domain : Nat → Prop} {s : Cpu} {u r v : Registers} {m a z : RAM}
  {setup : TableSetup u m} {input : ByteArray} {work index pc fuel : Nat} {parse : Table.Parser}

private theorem checkStatus (link : pc = ZstdPC.block+165 ∨ pc = ZstdPC.block+177 ∨ pc = ZstdPC.block+188)
    (hit : Link.AtPC text domain s fuel pc v z) :
    if v 10 = 0 then Link.AtPC text domain s (fuel+1) (ZstdPC.block+502) v z
    else Link.AtPC text domain s (fuel+1) (pc+1) v z := by
  rcases link with rfl | rfl | rfl
  · have test := zstd_block_count.failed rv v
    split
    · rw [if_pos (by assumption)] at test
      exact hit.then_tail verifier_image (by decide) test
    rw [if_neg (by assumption)] at test
    exact hit.then_tail verifier_image (by decide) test
  · exact zstdAfterOffset hit
  exact zstdAfterMatch hit

theorem Destination.step (dst : Destination u r work index) (h : Region domain u m work)
    (run : Table.Executes parse) {previous : Nat → Option Zstd.Table}
    (saved : Available u work a index (previous index)) (idx : index < 3) (mode : r 14 < 4)
    (link : r 1 = address pc) (ret : pc = ZstdPC.block+165 ∨ pc = ZstdPC.block+177 ∨ pc = ZstdPC.block+188)
    (stable : Stable u m work a setup) (cur : Cursor u a input)
    (hit : Link.AtPC text domain s fuel ZstdPC.table r a) :
    Link.ThroughFills text domain
      (AfterTable domain u m work setup r a index pc
        (Table.withPrior parse previous index (r 14) input)) s := by
  have call := dst.execute h run previous saved idx stable cur link mode hit
  apply call.map
  rintro back ⟨n,v,z,same,returned,keep,result⟩
  have after := stable.next dst idx keep
  have checked := checkStatus ret returned
  cases decoded : Table.withPrior parse previous index (r 14) input with
  | none =>
    rw [decoded] at result
    rw [if_pos result] at checked
    exact ⟨_,v,z,dst.toFixed.keep same,after,checked⟩
  | some pair =>
    obtain ⟨table,rest⟩ := pair
    rw [decoded] at result
    obtain ⟨ok,rows,depth,limit,bound,tail,next,len⟩ := result
    rw [if_neg (by omega)] at checked
    exact ⟨_,v,z,same,checked,keep,after,cur.next h stable after dst bound tail next len,
      dst.installed rows depth limit⟩

end Block

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp

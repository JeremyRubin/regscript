import WalkDescriptorPlan

/-! The end of bank decoding selects the main span immediately when
  the count is zero. Otherwise it starts the peeled descriptor path. -/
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

def fieldsPC (site n : Nat) := if n = 0 then site-40 else site-140

structure AtFields (text : List Nat) (domain : Nat → Prop) (s : Cpu) (v w : Registers) (m : RAM)
    (site origin len n : Nat) (xs : ReleaseDirectory.Wire) : Prop where
  args : TableArgs domain v w
  bounds : FieldBounds domain v origin len
  hit : ∃ fuel, Link.AtPC text domain s fuel (fieldsPC site n) w m
  count : n ≠ 0 → w 18 = n ∧ w 21 = n
  small : n ≤ 255
  length : w 9 = len
  input : FieldReader v m origin len xs

theorem AtFields.nonempty (entry : AtFields text domain s v w m site origin len n xs)
    (loop : DescriptorLoop (loadLinked text 0) site) (code : DescriptorCode text site)
    (positive : n ≠ 0) :
    RowsDecoded text domain s v w m site 0 n origin len (checkedFields n xs) := by
  obtain ⟨_, hit⟩ := entry.hit
  rw [fieldsPC, if_neg positive] at hit
  obtain ⟨count, test⟩ := entry.count positive
  have args := entry.args
  have p : Position v w true 0 :=
    ⟨args.sp, args.base.trans args.state, by decide, fun _ => rfl, by simp⟩
  cases n with
  | zero => contradiction
  | succ n => exact loop.leading code entry.bounds entry.input p count test entry.small hit

theorem AtFields.success (entry : AtFields text domain s v w m site origin program.length hdr.routines xs)
    (loop : DescriptorLoop (loadLinked text 0) site) (code : DescriptorCode text site)
    (before : BankPrefix program hdr banks used xs) (parsed : ReleaseLocations.parse program = some (plan,cost)) :
    ∃ steps t a, Link.AtPC text domain s steps (bodyPC site plan) t a ∧
      FieldSaved w t ∧ FieldsWritten v 0 a m ∧
      ((widthsOf plan).length ≠ 0 → t 19 = (widthsOf plan).length) ∧
      FieldRows v a 0 plan.descriptors ∧
      ProgramReader v a origin (bodyStart plan) program.length := by
  obtain ⟨_, _, _, rest, read, start, count⟩ := before.success parsed
  have length : (widthsOf plan).length = hdr.routines := (List.length_map _).trans count
  rw [bodyPC, length, ← start]
  by_cases zero : hdr.routines = 0
  · obtain ⟨_, hit⟩ := entry.hit
    rw [fieldsPC, if_pos zero] at hit
    rw [if_pos zero]
    rw [zero] at read
    have pair := (Option.filter_eq_some_iff.mp read).1
    change some ([],xs) = some (plan.descriptors,rest) at pair
    obtain ⟨empty, eq⟩ := Prod.mk.inj (Option.some.inj pair)
    rw [← empty, ← eq]
    exact ⟨_, _, _, hit, FieldSaved.refl w, fun _ _ _ => rfl,
      fun nz => (nz zero).elim, by intro j item h; simp at h, FieldReader.cursor entry.input⟩
  have run := entry.nonempty loop code zero
  rw [read] at run
  obtain ⟨_, _, _, hit, same, change, success⟩ := run
  obtain ⟨totalReg, rows, input⟩ := success plan.descriptors rest rfl
  rw [if_neg zero]
  exact ⟨_, _, _, hit, same, change, fun _ => totalReg, rows, FieldReader.cursor input⟩

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch

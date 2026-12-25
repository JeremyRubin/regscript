import WalkHeaderDeclared

/-! The tag's low seven bits select the count form. Both produce the
  same pair of stack words and live arguments for the budget check. -/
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
variable {workspace : Nat}
variable {action : Bool ⊕ ReleaseControl.Directory}
variable {piece : LayoutRead} {amount : Option Nat} {h : Nat}
variable {portion : Option (Option Nat × ReleaseDirectory.Wire)}
variable {parsedHeader : Option (Compute.Header × ReleaseDirectory.Wire)}

def countRAM (v : Registers) (m : RAM) (regions routines : Nat) :=
  storeLE (storeLE m 4 (v 2+24) regions) 4 (v 2+28) routines

theorem countRAM.keep {regions routines : Nat} : HeaderStore v (countRAM v m regions routines) m :=
  fun k h => (store_outside _ _ _ _ k (by omega)).trans (store_outside _ _ _ _ k (by omega))

structure CountCells (v : Registers) (m : RAM) (hdr : Compute.Header) : Prop where
  regions : readLE m 4 (v 2+24) = hdr.banks
  routines : readLE m 4 (v 2+28) = hdr.routines
  declaredAmount : readLE m 4 (v 2+32) = hdr.declared.getD (2^32-1)

theorem countRAM.cells (regions routines : Nat) (small : regions ≤ 64) (short : routines ≤ 255)
    (stored : readLE m 4 (v 2+32) = amount.getD (2^32-1)) :
    CountCells v (countRAM v m regions routines) ⟨regions,routines,amount⟩ := by
  refine ⟨?_, read_store _ _ _ _ (by change routines < 2^32; omega), ?_⟩
  · rw [countRAM, read_disjoint _ _ _ _ _ _ (by omega)]
    exact read_store _ _ _ _ (by change regions < 2^32; omega)
  unfold countRAM
  iterate 2 rw [read_disjoint _ _ _ _ _ _ (by omega)]
  exact stored

def HeaderRead (text : List Nat) (domain : Nat → Prop) (s : Cpu) (v w : Registers)
    (m : RAM) (site origin len : Nat) (parsedHeader : Option (Compute.Header × ReleaseDirectory.Wire)) :=
  ∃ steps t a, Link.AtPC text domain s steps
      (if parsedHeader.isSome then site-296 else site+135) t a ∧
    FieldSaved w t ∧ HeaderWrites v a m ∧
    ∀ hdr xs, parsedHeader = some (hdr,xs) →
      t 10 = hdr.banks ∧ t 18 = hdr.routines ∧ hdr.banks ≤ 64 ∧ hdr.routines ≤ 255 ∧
      CountCells v a hdr ∧ FieldReader v a origin len xs

theorem HeaderRead.prior (done : HeaderRead text domain s v t a site origin len parsedHeader)
    (saved : FieldSaved w t) (change : HeaderWrites v a m) :
    HeaderRead text domain s v w m site origin len parsedHeader := by
  obtain ⟨_, _, _, hit, keep, writes, result⟩ := done
  exact ⟨_, _, _, hit, saved.trans keep, change.trans writes, result⟩

theorem HeaderRead.reject (hit : Link.AtPC text domain s fuel (site+135) t a)
    (saved : FieldSaved w t) (change : HeaderWrites v a m) :
    HeaderRead text domain s v w m site origin len none :=
  ⟨_, _, _, hit, saved, change, by intro _ _ bad; cases bad⟩

theorem HeaderRead.done {regions routines : Nat}
    (hit : Link.AtPC text domain s fuel (site-296) t (countRAM v m regions routines))
    (saved : FieldSaved w t) (bankReg : t 10 = regions) (routineReg : t 18 = routines)
    (small : regions ≤ 64) (short : routines ≤ 255)
    (stored : readLE m 4 (v 2+32) = amount.getD (2^32-1))
    (bounds : FieldBounds domain v origin len) (input : FieldReader v m origin len xs) :
    HeaderRead text domain s v w m site origin len (some (⟨regions,routines,amount⟩,xs)) := by
  refine ⟨_, _, _, hit, saved, countRAM.keep.writes, ?_⟩
  intro hdr ys eq
  cases eq
  exact ⟨bankReg, routineReg, small, short, countRAM.cells _ _ small short stored,
    countRAM.keep.keepReader bounds input⟩

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch

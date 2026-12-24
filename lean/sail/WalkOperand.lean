import WalkScanExit

/-! A non-control scan that returns WALK_MORE leaves exactly the
  unread physical range and the same continuation stack for the next step. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Native.Scan

def OperandReply (text : List Nat) (domain : Nat → Prop) (s : Cpu) (v : Registers)
    (pc p : Nat) (m : RAM) (wire : List UInt8) (result : Wire.PreflightResult ⊕ State) :=
  ∃ a, Outside v a m ∧
    match result with
    | .inl .malformed => Invalid text domain s v pc a
    | .inl .marker => Status text domain s v pc a 2
    | .inr next => More text domain s v pc a ∧ Valid wire.length next ∧ ScanState v a next ∧
        OperandReader (v 12) p next.limit a (Native.rangeBytes wire next.pc next.limit)
    | _ => False

variable {domain : Nat → Prop} {v : Registers} {pc p len pos : Nat}
  {m a : RAM} {s : Cpu} {image : List Nat} {bs wire args rest : List UInt8} {b : UInt8}
  {fs : List Saved}

theorem Outside.scan (same : Outside v a m)
    (apart : v 12+472 ≤ v 2-256 ∨ v 2 ≤ v 12)
    (fields : ScanState v m ⟨pos, len, fs⟩) (small : fs.length ≤ 36)
    (reader : OperandReader (v 12) p len a rest) :
    ScanState v a ⟨len-rest.length, len, fs⟩ := by
  have before : ScanStack v m fs := ⟨fields.depth, fields.loops, fields.frames⟩
  have after := before.keep (a := a) small (fun i lo hi => same i (by omega) (by omega))
  exact ⟨reader.pos, reader.size, after.depth, after.loops, after.frames⟩

private theorem OperandStep.next
    (state : ScanState v m ⟨pos, len, fs⟩) (ok : Valid wire.length ⟨pos, len, fs⟩)
    (wireAt : Native.rangeBytes wire pos len = b::bs)
    (input : OperandReader (v 12) p len m (b::bs))
    (apart : v 12+472 ≤ v 2-256 ∨ v 2 ≤ v 12)
    (same : Outside v a m) (more : More image domain s v pc a)
    (out : OperandReader (v 12) p len a rest) (parts : bs = args ++ rest) :
    OperandReply image domain s v pc p m wire (.inr ⟨pos+1+args.length, len, fs⟩) := by
  have split := Native.rangeBytes_split wire pos len (b::args) rest ok.window.1 ok.window.2
    (by rw [wireAt, parts]; rfl)
  have width : pos + (b::args).length = pos+1+args.length := by simp; omega
  rw [width] at split
  have cursor : len-(b::bs).length = pos := input.pos.symm.trans state.cursor
  have remaining := input.remaining
  rw [parts, List.length_cons, List.length_append] at cursor remaining
  have eq : pos+1+args.length = len-rest.length := by omega
  have small : fs.length ≤ 36 := by
    rw [← count_depth]
    exact Nat.add_le_add ok.2.2.1 ok.2.2.2
  have live := same.scan apart state small out
  rw [← eq] at live
  refine ⟨a, same, more, ⟨split.2.2, ok.2⟩, live, ?_⟩
  change OperandReader (v 12) p len a (Native.rangeBytes wire (pos+1+args.length) len)
  rw [split.2.1]
  exact out

theorem OperandStep.preflight (g : Grammar)
    (done : OperandStep image domain s v pc p len m (g.read (loops fs) b bs))
    (state : ScanState v m ⟨pos, len, fs⟩) (ok : Valid wire.length ⟨pos, len, fs⟩)
    (wireAt : Native.rangeBytes wire pos len = b::bs)
    (input : OperandReader (v 12) p len m (b::bs))
    (apart : v 12+472 ≤ v 2-256 ∨ v 2 ≤ v 12) :
    OperandReply image domain s v pc p m wire (g.step wire ⟨pos, len, fs⟩) := by
  have cursor : len-(b::bs).length = pos := input.pos.symm.trans state.cursor
  have remaining := input.remaining
  have active : pos ≠ len := by simp only [List.length_cons] at cursor remaining; omega
  simp only [Grammar.step, active, ↓reduceIte, wireAt]
  obtain ⟨a, same, result⟩ := done
  cases eq : g.read (loops fs) b bs with
  | none => rw [eq] at result; exact ⟨a, same, result⟩
  | some f =>
    rw [eq] at result
    have split := g.parts _ _ _ _ eq
    cases f with
    | success => exact ⟨a, same, result⟩
    | op args rest =>
      exact OperandStep.next state ok wireAt input apart same result.1 result.2 split
    | _ => exact False.elim result

theorem OperandStep.flat (done : OperandStep image domain s v pc p len m (Wire.frame b bs))
    (state : ScanState v m ⟨pos, len, fs⟩) (ok : Valid wire.length ⟨pos, len, fs⟩)
    (wireAt : Native.rangeBytes wire pos len = b::bs)
    (input : OperandReader (v 12) p len m (b::bs))
    (apart : v 12+472 ≤ v 2-256 ∨ v 2 ≤ v 12) :
    OperandReply image domain s v pc p m wire (Native.Scan.step wire ⟨pos, len, fs⟩) := by
  let g : Grammar :=
    ⟨fun _ => Wire.frame, Wire.scanPart, Wire.scanPart_nil, fun _ => Wire.frame_partitions,
      Wire.scanPart_cons⟩
  have eq : Native.Scan.step wire ⟨pos, len, fs⟩ = g.step wire ⟨pos, len, fs⟩ := by
    simp only [Native.Scan.step, Grammar.step, g, Wire.CHeader.fromAction_eq]
    split <;> rfl
  rw [eq]
  exact OperandStep.preflight g done state ok wireAt input apart

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch

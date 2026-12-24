import WalkIfCall

/-! Each length read can fail independently. Preserve the first length
  across the second CompactSize call in its disjoint scratch slot. -/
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
  {slot offset : Nat}

theorem Reader.length (r : Reader text start byte compact)
    (h : Caller domain v pc p len) (hit : Link.AtPC text domain s fuel offset w a)
    (live : Frame domain v pc w a) (apart : v 12+472 ≤ v 2-256 ∨ v 2 ≤ v 12)
    (small : fs.length < 36) (fields : ScanStack v a fs)
    (input : OperandReader (v 12) p len a bs) (rd : w 8 = v 12) (mode : w 9 = v 11)
    (low : slot+8 ≤ 40) (site : Length (loadLinked text 0) offset compact slot (start+545)) :
    let z := Verifier.Compact.after (v 12) (base v+slot) p len bs a
    match (generalizing := false) VM.readCompact bs with
    | none => ScanReply text domain s v pc a (.inl .malformed)
    | some (size, rest) =>
      ∃ fuel t, Frame domain v pc t z ∧ ScanStack v z fs ∧ Outside v z a ∧ t 8 = v 12 ∧ t 9 = v 11 ∧
        Link.AtPC text domain s fuel (offset+5) t z ∧ OperandReader (v 12) p len z rest ∧
        readLE z 8 (base v+slot) = size := by
  have call := site.args rv w
  rw [Replay.direct_call site.call] at call
  have next := hit.then_tail r.exit_.image (by decide) call
  let j := put (sizeArgs rv w slot) 1 (address (offset+4))
  have ready : Frame domain v pc j a := by
    unfold j sizeArgs
    iterate 3 refine Frame.write ?_ _ _ (by decide)
    exact live
  have reader : j 10 = v 12 := by
    change rv.plus (w 8) 0 = _
    rw [rd]; exact Nat.mod_eq_of_lt (h.fits 12)
  have dst : j 11 = base v+slot := by
    change rv.plus (w 2) slot = _
    rw [live.sp]; exact Nat.mod_eq_of_lt (by have := h.top; have := h.fits 2; omega)
  obtain ⟨t, abi, frame, same, status, back, vals⟩ :=
    ready.compact r.compact next (next := offset+4) rfl reader dst low h input
      (m := a) (fun _ _ _ => rfl)
  have test := site.test t
  cases read : VM.readCompact bs with
  | none =>
    rw [read] at status
    change t 10 = 0 at status
    rw [if_pos status] at test
    apply ScanReply.before same.scanChanges
    exact r.reject (back.then_tail r.exit_.image (by decide) test) frame status
  | some x =>
    obtain ⟨size, rest⟩ := x
    rw [read] at status
    change t 10 = 1 at status
    rw [if_neg (by omega)] at test
    exact ⟨_, t, frame, scanStack fields (by omega) apart same,
      same, (abi 8 rfl).trans rd, (abi 9 rfl).trans mode,
      back.then_tail r.exit_.image (by decide) test, vals size rest read⟩

theorem Reader.secondSize (r : Reader text start byte compact)
    (h : Caller domain v pc p len) (hit : Link.AtPC text domain s fuel (start+245) w a)
    (live : Frame domain v pc w a) (stack : Stack domain v) (apart : v 12+472 ≤ v 2-256 ∨ v 2 ≤ v 12)
    (small : fs.length < 36) (fits : len < 2^32) (fields : ScanStack v a fs)
    (input : OperandReader (v 12) p len a bs) (rd : w 8 = v 12)
    (mode : w 9 = v 11) (scanning : v 11 ≠ 0)
    (firstSize : readLE a 8 (base v+24) = yes) :
    ScanReply text domain s v pc a (second len fs yes bs) := by
  have read := r.length h hit live apart small fields input rd mode (by decide) r.prefix_.no
  unfold second
  cases eq : VM.readCompact bs with
  | none =>
    rw [eq] at read
    exact read
  | some x =>
    obtain ⟨no, rest⟩ := x
    rw [eq] at read
    obtain ⟨_, _, frame, state, same, reader, flag, next, data, val⟩ := read
    have := h.top
    have := h.room
    have := h.reader
    have still : readLE (Verifier.Compact.after (v 12) (base v+8) p len bs a) 8 (base v+24) =
        yes := (read_same _ _ fun i lo hi =>
      Verifier.Compact.outside i (by omega) (by omega)).trans firstSize
    apply ScanReply.before same.scanChanges
    exact r.call h next frame stack apart small fits state data reader flag scanning still val

theorem Reader.firstSize (r : Reader text start byte compact)
    (h : Caller domain v pc p len) (hit : Link.AtPC text domain s fuel (start+240) w a)
    (live : Frame domain v pc w a) (stack : Stack domain v) (apart : v 12+472 ≤ v 2-256 ∨ v 2 ≤ v 12)
    (small : fs.length < 36) (fits : len < 2^32) (fields : ScanStack v a fs)
    (input : OperandReader (v 12) p len a bs) (rd : w 8 = v 12)
    (mode : w 9 = v 11) (scanning : v 11 ≠ 0) :
    ScanReply text domain s v pc a (first len fs bs) := by
  have read := r.length h hit live apart small fields input rd mode (by decide) r.prefix_.yes
  unfold first
  cases eq : VM.readCompact bs with
  | none =>
    rw [eq] at read
    exact read
  | some x =>
    obtain ⟨yes, rest⟩ := x
    rw [eq] at read
    obtain ⟨_, _, frame, state, same, reader, flag, next, data, val⟩ := read
    apply ScanReply.before same.scanChanges
    exact r.secondSize h next frame stack apart small fits state data reader flag scanning val

end Conditional

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch

import Zstd.Paged.WireCursor

/-! The same sequence, permission and copy checks are performed by
    the interleaved decoder and the separate wire accounting pass.
    The copy guard rejects a distance beyond the P2 window even for a
    long prefix with enough logical history. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged

open Zstd (Bytes Tables States Recent SeqState seqLoop seqStep seqOps bitRead wireCopy)

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

variable {o : Output} {input tail data : ByteArray} {p : Pending} {out lit : Bytes}
  {tables : Tables} {states : States} {recent : Recent} {prior : SeqState}
  {count left room used : Nat}

private def checkSteps (o : Output) (lit : Bytes) (used : Nat) (out : Bytes) (room : Nat)
    (steps : List ZstdBounds.Sequence) : Option Bytes := do
  guard (ZstdBounds.sequences 16384 out.size (lit.size-used) room steps steps.length).complete
  Zstd.render wireCopy (some o.slot) lit out used steps

private theorem checkSteps_cons (o : Output) (out : Bytes) {cmd : Zstd.Command}
    (it : Zstd.Sequence.Iteration tables left (lit.size-used) room recent cmd)
    (fits : used ≤ lit.size) (rest : List ZstdBounds.Sequence) :
    checkSteps o lit used out room (cmd.step::rest) = (do
      let next := used + cmd.step.literals
      let made ← wireCopy (some o.slot) (out ++ lit.extract used next)
        cmd.step.distance cmd.step.length
      checkSteps o lit next made (room-cmd.step.length) rest) := by
  have := it.literals
  have := it.length
  have := it.minimum
  let buf := out ++ lit.extract used (used + cmd.step.literals)
  have len : buf.size = out.size + cmd.step.literals := by
    simp only [buf,Array.size_append,Array.size_extract]
    omega
  have valid : ¬(cmd.step.literals > lit.size-used ∨ cmd.step.length < 3 ∨
      cmd.step.length > room) := by omega
  simp only [checkSteps,List.length_cons,ZstdBounds.sequences,if_neg valid,
    show out ++ lit.extract used (used + cmd.step.literals) = buf from rfl]
  split
  · rename_i reject
    have bad : ¬Zstd.guarded (some o.slot) buf cmd.step.distance cmd.step.length := by
      intro good
      have := good.1
      have := good.2.1
      have := (good.2.2 rfl).1
      omega
    have fail : wireCopy (some o.slot) buf cmd.step.distance cmd.step.length = none := by
      simp [wireCopy,guard,bad]
    rw [fail]
    rfl
  simp only [Zstd.render,show out ++ lit.extract used (used + cmd.step.literals) = buf from rfl,
    bind]
  rw [Option.bind_comm]
  apply Option.bind_congr
  intro made copied
  have width := Zstd.arrayCopy_size (Zstd.arrayCopy_eq.symm ▸ copied)
  rw [len,Nat.add_assoc] at width
  rw [width,Nat.sub_sub]

private theorem cursorLoop_full (valid : tables.Valid) (indices : states.InRange tables)
    (plan : p.Valid) (full : p.drain = some data) (before : Bytes) :
    cursorLoop o input tables states left p out room recent count = (do
      let (steps,state) ← seqLoop seqOps bitRead input tables states left p.count
        room recent [] count
      let result ← checkSteps o (before ++ data.data) before.size out room steps
      return (result,state,steps)) := by
  induction count generalizing states left p data before out room recent with
  | zero =>
    have whole : data.data.extract 0 data.size = data.data := by
      rw [← ByteArray.size_data (a := data)]
      simp
    by_cases empty : left = 0 <;>
      simp [cursorLoop,seqLoop,full,checkSteps,ZstdBounds.sequences,Zstd.render,guard,empty,whole] <;> rfl
  | succ k ih =>
    simp only [cursorLoop,seqLoop,bind,Option.bind_assoc]
    apply Option.bind_congr
    intro cmd read
    have it := Zstd.Sequence.iteration valid indices read
    obtain ⟨bytes,rest,copied,tail,done,appended⟩ :
        ∃ bytes rest, p.take cmd.step.literals = some (bytes,rest) ∧
          ∃ tail, rest.drain = some tail ∧ bytes ++ tail = data := by
      have split := (Pending.split it.literals).symm.trans full
      simp only [Option.bind_eq_some_iff,Option.map_eq_some_iff] at split
      obtain ⟨⟨bytes,rest⟩,ok,suffix⟩ := split
      exact ⟨_,_,ok,suffix⟩
    obtain ⟨width,backing⟩ := plan.step it.literals full copied
    have exactSize : bytes.data.size = cmd.step.literals := width
    have slice : (before ++ data.data).extract before.size (before.size+cmd.step.literals) =
        bytes.data := by
      rw [Array.extract_append_right,← appended,ByteArray.data_append,← exactSize,
        Array.extract_append_left]
      simp
    have len : (before ++ data.data).size-before.size = p.count := by
      rw [Array.size_append,ByteArray.size_data (a := data),Nat.add_sub_cancel_left,plan.size full]
    have head : Zstd.Sequence.Iteration tables left
        ((before ++ data.data).size-before.size) room recent cmd := len.symm ▸ it
    have fits : before.size ≤ (before ++ data.data).size := by simp
    rw [Zstd.Sequence.loopAcc [cmd.step],Option.bind_map]
    simp only [Function.comp_def,List.reverse_cons,List.reverse_nil,List.nil_append,
      List.cons_append,checkSteps_cons o out head fits,bind,copied,Option.bind_some,
      Option.bind_assoc,slice]
    conv => rhs; rw [Option.bind_comm]
    apply Option.bind_congr
    intro made _
    have remain := Pending.residual it.literals copied
    rw [ih it.states backing done (before ++ bytes.data),
      show p.count-cmd.step.literals = rest.count by omega,
      ← appended,ByteArray.data_append,Array.append_assoc,Array.size_append,exactSize]
    simp only [bind,Option.bind_assoc,pure,Option.bind_some]

theorem cursorLoop_eq {s : Zstd.SeqStream} {bound : Nat}
    (valid : s.tables.Valid) (indices : s.states.InRange s.tables) (plan : p.Valid)
    (live : 0 < s.count) (few : s.count ≤ (bound-p.count)/3) (fits : p.count ≤ bound) :
    cursorLoop o s.input s.tables s.states s.left p out (bound-p.count) recent s.count = (do
      let lit ← p.drain
      let (steps,state) ← seqLoop seqOps bitRead s.input s.tables s.states s.left p.count
        (bound-p.count) recent [] s.count
      guard (ZstdBounds.block 16384 out.size bound ⟨lit.size,steps.length,steps⟩).complete
      let made ← Zstd.render wireCopy (some o.slot) lit.data out 0 steps
      return (made,state,steps)) := by
  cases full : p.drain with
  | none => exact cursorLoop_reject valid indices full
  | some lit =>
    rw [cursorLoop_full valid indices plan full #[]]
    simp only [bind,Option.bind_some,Array.empty_append,Array.size_empty]
    apply Option.bind_congr
    rintro ⟨steps,state⟩ ok
    have length := Zstd.Sequence.loopLength ok
    simp only [List.length_nil,Nat.zero_add] at length
    simp only [checkSteps,ZstdBounds.block,ByteArray.size_data (a := lit),plan.size full,
      Nat.sub_zero]
    rw [if_neg (by omega)]
    simp only [bind,Option.bind_assoc]

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged

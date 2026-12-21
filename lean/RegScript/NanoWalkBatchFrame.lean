import RegScript.Nano.Walk.Batch
import RegScript.Nano.Control.TapeField
import RegScript.Nano.Control.TapeInvocation

namespace RegScript.NanoBase.WalkBatch
open ControlBranch CandidateProbe ReleaseBatch

/-- A planned field recovers the canonical integer, its consumed width
and the actual unread suffix. -/
private theorem field {bs : Bytes} {cap v width : Nat} (h : UlebSelect.bounded bs cap=some (v,width)) :
    ∃ rest,u32 bs=some (v,rest) ∧ width=bs.length-rest.length ∧ v≤cap := by
  simp [UlebSelect.bounded,guard,Option.bind_eq_some_iff] at h
  obtain ⟨_,rest,raw,bound,rfl,rfl⟩ := h
  exact ⟨rest,raw,rfl,bound⟩

/-- Use the live byte window at an arbitrary field offset. The
instruction stops at the scanner's suffix even if more opcodes follow. -/
private theorem select (p : Ports n m bs cs) (first off : Nat) (wire rest : Bytes) (value cap avail : Nat)
    (f : Frame m) (next : Nat → Nat → Plan m) (raw : ReleaseBatch.u32 (wire.drop off)=some (value,rest))
    (fits : value≤cap) (width : (wire.drop off).length-rest.length≤avail) (room : avail≤(wire.drop off).length)
    (pins : ∀ i (hi : i<wire.length),octet f (getByte p (first+i))=wire[i]) :
    eval (.uleb (fun j => getByte p (first+off+j)) avail cap next) f =
      eval (next value ((wire.drop off).length-rest.length)) f := by
  apply TapeField.select _ _ _ _ _ _ _ _ raw fits width room
  intro j hj
  simp only [List.getElem_drop,Nat.add_assoc]
  apply pins

/-- Frame the actual raw BATCH exactly as the release reader. The
decoded spans and schedule supplied to replay come from the same wire
pins on which the gate program selected its continuation. -/
theorem framed (p : Ports n m bs cs) (fee : Nat → Nat → Body m) (call : Nat → Layout 8 m → Plan m)
    (pc width routines banks free : Nat) (wire rest : Bytes) (b : Batch) (f : Frame m)
    (decoded : ReleaseBatch.read routines banks free wire=some (b,rest))
    (extent : width=2+wire.length-rest.length) (small : routines≤255)
    (count : TapeInvocation.readWord f p.routines=routines)
    (pins : ∀ j (ok : j<wire.length),octet f (getByte p (pc+2+j))=wire[j]) :
    ∃ v,BatchFrame.plan routines wire=some v ∧
      (BatchFrame.unpack routines wire v).1.decode banks free=some b ∧
      eval (plan p fee pc width call) f=eval (replay p fee call (pc+2) routines v) f := by
  unfold ReleaseBatch.read at decoded
  rw [←BatchFrame.source] at decoded
  cases chosen : BatchFrame.plan routines wire with
  | none => simp [chosen] at decoded
  | some v =>
    obtain ⟨rawSize,rawSW,rawCount,rawCW⟩ := v
    simp only [chosen,Option.map_some,bind,Option.bind_some,pure,Option.bind_eq_some_iff,Option.some.injEq,Prod.mk.injEq] at decoded
    obtain ⟨out,read,rfl,tail⟩ := decoded
    refine ⟨⟨rawSize,rawSW,rawCount,rawCW⟩,rfl,read,?_⟩
    simp [BatchFrame.plan,guard,Option.bind_eq_some_iff] at chosen
    obtain ⟨_,sz,sw,size,positive,enough,c,cw,cursors,room,rfl,rfl,rfl,rfl⟩ := chosen
    let atByte := 1+sw+routines
    let consumed := atByte+cw+c+sz
    have inside : consumed≤wire.length := room
    have right : rest.length=wire.length-consumed := by
      rw [←tail]
      simp only [BatchFrame.unpack,List.length_drop]
      dsimp only [consumed,atByte];omega
    have full : width=2+consumed := by omega
    have arRoom : routines≤min consumed 255 := by dsimp [consumed,atByte];omega
    have firstField : UlebSelect.bounded (wire.drop 1) wire.length=some (sz,sw) := by simpa using size
    obtain ⟨suffix,sread,used,_⟩ := field firstField
    obtain ⟨end_,cread,used',cap⟩ := field cursors
    have cRoom : c≤min consumed 255 := by dsimp [consumed,atByte];omega
    have pos : 0<sz := by omega
    have sizeFits : sz≤consumed := by dsimp [consumed];omega
    rw [plan,full,show 2+consumed-2=consumed by omega,if_neg (by dsimp [consumed,atByte];omega)]
    change eval (.uleb (fun j => getByte p (pc+2+1+j)) (consumed-1) consumed _) f=_
    rw [select p (pc+2) 1 wire suffix sz consumed (consumed-1) f _ sread sizeFits (by rw [←used];dsimp [consumed,atByte];omega)
      (by simp;omega) pins,←used,if_neg (by omega),TapeInvocation.selectWord _ _ _ _ _ count arRoom]
    have atFits : atByte≤consumed := by dsimp [consumed];omega
    rw [if_neg (Nat.not_lt_of_ge atFits)]
    change eval (.uleb (fun j => getByte p (pc+2+atByte+j)) (consumed-atByte) (min consumed 255) _) f=_
    rw [select p (pc+2) atByte wire end_ c (min consumed 255) (consumed-atByte) f _ cread cRoom
      (by rw [←used'];dsimp [consumed];omega) (by simp;omega) pins,←used',if_pos rfl]

end RegScript.NanoBase.WalkBatch

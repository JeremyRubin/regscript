import RegScript.Nano.Walk.Batch
import RegScript.Nano.Control.TapeCall

namespace RegScript.NanoBase.WalkBatch
open ReleaseBatch ControlBranch

def Section (code : Bytes) (off : Nat) (wire : Bytes) := ∃ before after : Bytes,before.length=off ∧ code=before++wire++after

theorem Section.extent (mem : Section code off wire) : off+wire.length≤code.length := by
  obtain ⟨x,y,rfl,rfl⟩ := mem;simp

theorem Section.suffix (mem : Section code off wire) (slice : rest <:+ wire) :
    Section code (off+(wire.length-rest.length)) rest := by
  obtain ⟨x,y,rfl,rfl⟩ := mem
  obtain ⟨head,rfl⟩ := slice
  exact ⟨x++head,y,by simp,by simp [List.append_assoc]⟩

theorem Section.take (mem : Section code off wire) (n : Nat) (fit : n≤wire.length) :
    (code.drop off).take n=wire.take n := by
  obtain ⟨x,y,rfl,rfl⟩ := mem
  simp [List.append_assoc,List.take_append_of_le_length fit]

theorem Section.byte (mem : Section code off wire) (j : Nat) (fit : j<wire.length) :
    code[off+j]?=wire[j]? := by
  obtain ⟨x,y,rfl,rfl⟩ := mem
  rw [List.append_assoc,List.getElem?_append_right (by omega : x.length≤x.length+j)]
  simp [List.getElem?_append_left fit]

open CandidateProbe in
theorem Section.pins (p : Ports n m bs cs) (f : Frame m) (code wire : Bytes) (off : Nat)
    (segment : Section code off wire) (src : UlebSelect.Encoded p.bytes (p.source.get f) code)
    (j : Nat) (fit : j<wire.length) : octet f (getByte p (off+j))=wire[j] := by
  have loc := (segment.byte j fit).trans (List.getElem?_eq_getElem fit)
  obtain ⟨inCode,eq⟩ := List.getElem?_eq_some_iff.mp loc
  apply UInt8.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  rw [octet_at _ _ ⟨b,hb⟩,←eq]
  exact src _ inCode _

theorem Section.tail {id : UInt8} (mem : Section code off (id::wire)) : Section code (off+1) wire := by
  obtain ⟨x,y,rfl,rfl⟩ := mem
  exact ⟨x++[id],y,by simp,by simp⟩

theorem Section.field {wire rest : Bytes} {v : Nat} (p : Ports n m bs cs) (f : Frame m)
    (segment : Section code off wire) (src : UlebSelect.Encoded p.bytes (p.source.get f) code)
    (ok : u32 wire=some (v,rest)) (cap endPos : Nat) (fits : v≤cap)
    (room : off+(wire.length-rest.length)≤endPos) (limit : endPos≤off+wire.length) (k : Nat → Nat → Plan m) :
    eval (.uleb (fun j => getByte p (off+j)) (endPos-off) cap k) f =
      eval (k v (wire.length-rest.length)) f := by
  apply TapeField.select _ wire rest _ _ _ _ _ ok fits (by omega) (by omega)
  exact fun i h => Section.pins p f code wire off segment src i (by omega)

end RegScript.NanoBase.WalkBatch

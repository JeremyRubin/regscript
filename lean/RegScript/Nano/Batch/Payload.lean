import RegScript.Nano.Batch.Load

namespace RegScript.NanoBase.WalkBatch
open ReleaseBatch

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

inductive Argument (banks : Nat) : Bytes → Arg → Bytes → Prop where
  | literal {field rest v} : u32 field=some (v,rest) → v≤520 → v≤rest.length →
    Argument banks (0::field) (.literal (rest.take v)) (rest.drop v)
  | bank {b : UInt8} {field rest v} : 0<b.toNat → b.toNat≤banks → u32 field=some (v,rest) → v<2^32 →
    Argument banks (b::field) (.fromBank (b.toNat-1) v) rest

theorem Argument.ofRead (banks : Nat) (wire rest : Bytes) (a : Arg) (ok : readArg banks wire=some (a,rest)) :
    Argument banks wire a rest := by
  cases wire with
  | nil => contradiction
  | cons b field =>
    unfold readArg at ok
    by_cases valid : b.toNat≤banks
    · simp only [valid,guard,if_true,pure,bind,Option.bind_some] at ok
      cases val : u32 field with
      | none => rw [val] at ok;contradiction
      | some pair =>
        obtain ⟨v,tail⟩ := pair
        rw [val,Option.bind_some] at ok
        by_cases zero : b=0
        · subst b
          rw [if_pos rfl] at ok
          by_cases short : v≤520
          · simp only [short,if_true,Option.bind_some] at ok
            change (if v≤tail.length then some (tail.take v,tail.drop v) else none).bind _=some (a,rest) at ok
            split at ok
            · rename_i fit
              cases ok;exact .literal val short fit
            · contradiction
          · simp [short,failure] at ok
        · rw [if_neg zero] at ok
          cases ok
          have fits : v<2^32 := by
            unfold u32 at val
            cases fieldRead : readDigits 5 field with
            | none => rw [fieldRead] at val;contradiction
            | some raw =>
              obtain ⟨x,more⟩ := raw
              simp [fieldRead,Option.filter_some] at val
              obtain ⟨bound,rfl,_⟩ := val;exact bound
          exact .bank (by have pos : b.toNat≠0 := fun eq => zero (UInt8.toNat_inj.mp eq);omega) valid val fits
    · simp [valid,guard,failure] at ok

end RegScript.NanoBase.WalkBatch

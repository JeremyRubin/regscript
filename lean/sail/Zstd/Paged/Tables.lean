import Zstd.Paged.TablesWire

/-! The linked compressed-block header from the end of literal
    parsing to rejection, a literal-only emission, or the first
    sequence. Successful table parsing installs all three tables
    for reuse by the next compressed block. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged.Tables

noncomputable section

set_option maxRecDepth 16384
set_option maxHeartbeats 700000


open Verifier Block

def Result (domain : Nat → Prop) (u : Registers) (work : Nat) (m : RAM) (n : Nat)
    (decoded : Option (Option Zstd.SeqStream)) (s : Cpu) :=
  match decoded with
  | none => ∃ k r z, Fixed u r ∧ Sequences.Retained u work m z ∧
      (Link.AtPC text domain s k (ZstdPC.block+502) r z ∨
        r 11 = 0 ∧ Link.AtPC text domain s k (ZstdPC.block+503) r z)
  | some none => ∃ k r, Sequences.Emit u r n ZstdPC.block ∧ Link.AtPC text domain s k ZstdPC.emit r m
  | some (some stream) =>
    let q := project stream
    0 < stream.count ∧ stream.count ≤ (u 14-n)/3 ∧ q.Bounds ∧ stream.input.size ≤ 131072 ∧
    ∃ k r z, LoopRegs u r work (u 14-n) q ∧
      StateSlots u work z q.input q.tables q.ll q.off q.ml ∧
      readLE z 1 (u 10+36) = 1 ∧ Sequences.Retained u work m z ∧
      Link.AtPC text domain s k (ZstdPC.block+958) r z

variable {domain : Nat → Prop} {u v : Registers} {work fuel n base : Nat} {m z : RAM}
  {s : Cpu} {input : ByteArray} {prior : Zstd.SeqState}

theorem Prior.next {stream : Zstd.SeqStream} (recent : Zstd.Recent)
    (slots : StateSlots u work z (project stream).input (project stream).tables
      (project stream).ll (project stream).off (project stream).ml)
    (flag : readLE z 1 (u 10+36) = 1) : Prior u work z ⟨some stream.tables,recent⟩ :=
  ⟨flag,slots.ll,slots.off,slots.ml⟩

theorem header (hit : Link.AtPC text domain s fuel (ZstdPC.block+130) v m)
    (h : Compressed domain u m work) (rom : Link.Rodata domain dataAddress rodata m)
    (below : dataAddress+rodata.length ≤ sp u-320)
    (entry : Sequences.Entry domain u v m input base n)
    (lo : u 11 ≤ base) (endPtr : base + input.size = u 11+u 12)
    (old : Prior u work m prior) (exec : Table.Executes parse) :
    Link.ThroughFills text domain (Result domain u work m n
      (Zstd.seqHeader Zstd.seqOps Zstd.bitRead input n (u 14) prior)) s := by
  have path := Sequences.zstdSequence hit entry
  have wire := projectHeader input n (u 14) prior entry.within
  cases intro : Sequences.header input n (u 14) with
  | none =>
    rw [intro] at path wire
    rw [Option.bind_none] at wire
    rw [Option.map_eq_none_iff.mp wire]
    obtain ⟨k,r,a,fixed,keep,exit⟩ := path
    refine .done ⟨k,r,a,fixed,?_,exit⟩
    intro i _ _ _ cursor _ _ _
    rcases keep with rfl | rfl
    · rfl
    exact Sequences.advanced.outside _ _ _ _ i cursor
  | some introValue =>
    rw [intro] at path wire
    rw [Option.bind_some] at wire
    cases introValue with
    | none =>
      obtain ⟨_,decoded,empty⟩ := Option.map_eq_some_iff.mp wire
      rw [decoded,Option.map_eq_none_iff.mp empty]
      exact .done path
    | some triple =>
      obtain ⟨count,modes,bytes⟩ := triple
      obtain ⟨present,rfl,rfl,rfl,positive,limit,_,_,_,call,go⟩ := path
      have tables := call.resume entry (region h rom below) lo endPtr present h.size
        old.available exec go
      cases decoded : Zstd.seqHeader Zstd.seqOps Zstd.bitRead input n (u 14) prior with
      | none =>
        rw [decoded,Option.map_none] at wire
        rw [Option.map_eq_none_iff.mp wire.symm] at tables
        apply tables.map
        rintro back ⟨_,_,_,fixed,keep,failed⟩
        exact ⟨_,_,_,fixed,keep,.inl failed⟩
      | some stream =>
        cases stream with
        | none =>
          rw [decoded,Option.map_some,Option.map_none] at wire
          obtain ⟨_,_,bad⟩ := Option.map_eq_some_iff.mp wire.symm
          contradiction
        | some stream =>
          rw [decoded,Option.map_some,Option.map_some] at wire
          obtain ⟨_,found,eq⟩ := Option.map_eq_some_iff.mp wire.symm
          cases Option.some.inj eq
          rw [found] at tables
          apply tables.map
          rintro back ⟨bounds,num,small,k,b,a,regs,states,flag,keep,next⟩
          change stream.count = _ at num
          exact ⟨num.symm ▸ positive,num.symm ▸ limit,bounds,small,k,b,a,regs,states,flag,keep,next⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged.Tables

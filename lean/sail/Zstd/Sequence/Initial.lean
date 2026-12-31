import Zstd.Sequence.States
import Zstd.Sequence.Look
import Zstd.Sequence.StartTables

/-! From a validated marker to the first offset-symbol lookup in
    compressed_block. At that point the three initial indices are
    saved and the remaining bit count is in t6. -/
namespace RegScript.RV64.SailProof.ZstdOp

open Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 600000

structure SequenceStart where
  input : ByteArray
  tables : Block.ThreeTables
  ll : Nat
  off : Nat
  ml : Nat
  left : Nat
  count : Nat

structure SequenceStart.Bounds (q : SequenceStart) : Prop where
  lengths : q.ll < 2^q.tables.ll.log
  offsets : q.off < 2^q.tables.off.log
  matchLengths : q.ml < 2^q.tables.ml.log
  remaining : q.left ≤ 8*q.input.size

namespace Block

def firstStates (count : Nat) (decoded : ThreeTables × ByteArray × Nat) : SequenceStart :=
  let (tables,input,left) := decoded
  let a := tables.ll.log
  let b := tables.off.log
  let c := tables.ml.log
  ⟨input,tables,Zstd.bitRead input (left-a) a,Zstd.bitRead input (left-(a+b)) b,
    Zstd.bitRead input (left-(a+b+c)) c,left-(a+b+c),count⟩

theorem firstStates.bounds (count : Nat) (tables : ThreeTables) (tail : ByteArray)
    {u : Registers} {z : RAM} (len : startSize u z = tail.size) (ok : startExit u z = 825) :
    (firstStates count (tables,tail,startLeft u z)).Bounds := by
  have nz : startByte u z ≠ 0 := by
    intro zero
    rw [startExit,if_pos (.inr (.inl zero))] at ok
    contradiction
  have live : startSize u z ≠ 0 := by
    intro empty
    rw [startExit,if_pos (.inl empty)] at ok
    contradiction
  have small : (startByte u z).log2 < 8 := (Nat.log2_lt nz).mpr (startByte.bound u z)
  refine ⟨Zstd.bitRead_bound ..,Zstd.bitRead_bound ..,Zstd.bitRead_bound ..,?_⟩
  dsimp only [firstStates,startLeft]
  omega

def loopRAM (u t : Registers) (z : RAM) (q : SequenceStart) :=
  statesRAM (startRAM u t z) (sp u) (u 10+24) q.ll q.off q.ml

structure LoopRegs (u v : Registers) (work room : Nat) (q : SequenceStart) : Prop
    extends Fixed u v where
  frame : v 18 = u 10
  out : v 8 = u 13
  base : v 9 = work
  count : v 26 = q.count
  space : v 27 = room
  bits : v 31 = q.left
  maxShift : v 15 = 63
  page : v 20 = 4096
  width : v 25 = 64

variable {domain : Nat → Prop} {s : Cpu} {u t v r : Registers} {m z : RAM}
  {tables : ThreeTables} {tail : ByteArray} {work count fuel : Nat}

private theorem TablesReady.prepare {setup : TableSetup u m}
    (ready : TablesReady u m work t z tables tail setup)
    (h : StartInput domain u t z) (ok : startExit u z = 825)
    (load : StartReady u t z v)
    (keep : LookKept v r)
    (value : let n := (startLeft u z+7)/8
      r 16 = readLE z (min n 8) (startBase u z+(n-8)) * 256^(8-n)) :
    InitialInput r tail (startLeft u z) tables.ll.log tables.off.log tables.ml.log := by
  have nz : startByte u z ≠ 0 := by
    intro zero
    rw [startExit,if_pos (.inr (.inl zero))] at ok
    contradiction
  have small : (startByte u z).log2 < 8 := (Nat.log2_lt nz).mpr (startByte.bound u z)
  have live : startSize u z ≠ 0 := by
    intro empty
    rw [startExit,if_pos (.inl empty)] at ok
    contradiction
  have := h.size
  have := h.top
  have := h.fits 2
  have := h.data
  have := h.range
  have len : startSize u z = tail.size := ready.cursor.len
  have a : tables.ll.log ≤ 9 := ready.ll.limit
  have b : tables.off.log ≤ 8 := ready.off.limit
  have c : tables.ml.log ≤ 9 := ready.ml.limit
  have stack := ((keep 2 (by decide)).trans (load.same 2 (by decide))).trans h.stack
  have frame := ((keep 18 (by decide)).trans (load.same 18 (by decide))).trans h.frame
  refine ⟨by omega,by omega,((keep 13 (by decide)).trans load.width).trans ready.startWidth_eq,
    (keep 15 (by decide)).trans load.left,by unfold startLeft; omega,
    (ready.startWire.mp ok).2,by omega,
    ((keep 12 (by decide)).trans load.ll).trans ready.ll.log,
    ((keep 11 (by decide)).trans load.off).trans ready.off.log,
    ((keep 10 (by decide)).trans load.ml).trans ready.ml.log,?_⟩
  dsimp only at value
  rw [stateWord,value,keep 14 (by decide)]
  refine window.loaded ?_ rfl (by unfold startLeft; omega) (by rw [load.marker]; omega) load.align
  intro i hi
  rw [startBase,ready.cursor.ptr,ready.cursor.bytes i hi]

theorem TablesReady.initial {setup : TableSetup u m}
    (ready : TablesReady u m work t z tables tail setup)
    (h : StartInput domain u t z) (ok : startExit u z = 825)
    (load : StartReady u t z v) (num : setup.count = count)
    (hit : Link.AtPC text domain s fuel (ZstdPC.block+825) v (startRAM u t z)) :
    let q := firstStates count (tables,tail,startLeft u z)
    ∃ k b, LoopRegs u b work (u 14-setup.literals) q ∧
      Link.AtPC text domain s (fuel+k) (ZstdPC.block+958) b (loopRAM u t z q) := by
  intro q
  obtain ⟨k,r,value,keep,path⟩ := load.look h ok hit
  have init := ready.prepare h ok load keep value
  obtain ⟨bits,run⟩ := init.run path
  have same (i : Nat) (free : i ∈ [2,8,9,18,26,27]) : r i = t i := by
    simp at free
    exact (keep i (by simp; omega)).trans (load.same i (by omega))
  rw [same 2 (by decide),ready.stack,same 18 (by decide),ready.frame,Nat.add_assoc] at run
  obtain ⟨_,shift,page,width,kept⟩ := initialRegs.values rv r
  have fixed : Fixed u (initialRegs rv r) := by
    refine ⟨(kept 2 (by decide)).trans ((same 2 (by decide)).trans ready.stack),?_⟩
    intro i quiet other free
    have prev := ready.kept i quiet other free
    simp [volatile] at quiet
    simp [slots] at free
    rw [kept i (by simp; omega),keep i (by simp; omega),load.same i (by omega),prev]
  refine ⟨k+24,_,⟨fixed,?_,?_,?_,?_,?_,bits,shift,page,width⟩,run⟩
  · rw [kept 18 (by decide),same 18 (by decide),ready.frame]
  · rw [kept 8 (by decide),same 8 (by decide),ready.out]
  · rw [kept 9 (by decide),same 9 (by decide),ready.base]
  · rw [kept 26 (by decide),same 26 (by decide),ready.count,num]; rfl
  rw [kept 27 (by decide),same 27 (by decide),ready.room]

end Block

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp

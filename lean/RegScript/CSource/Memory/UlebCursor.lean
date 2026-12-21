import RegScript.CSourceReaderCore
import RegScript.CSource.Memory.UlebProof
import RegScript.CSource.Memory.UlebWidth

namespace RegScript.CSource.UlebCursor
open RestrictedC
open Compute (Byte)

/-- The outer option distinguishes an invalid load from a clean rejection.
Only the accept continuation writes a value. A bad digit has already
advanced the cursor, while a failed byte read leaves it in place. -/
private def loop (memory : Bytes) (p : ReaderProgram) :
    Nat → Nat → Nat → Reader → Option (Reader × Option Nat)
  | 0, _, _, r => some (r, none)
  | fuel + 1, shift, acc, r => do
    let (ok,next,b) ← Reader.load memory r 0
    if !ok then return (next,none)
    p.body.eval shift b.toNat (some (next,none)) (fun n => some (next,some n))
      (fun n => loop memory p fuel (shift+p.step) n next) acc

/-- Observe stores independently of the return bit. A rejected read
which changed the caller's word could not satisfy this equality. -/
def effect (x : UlebIR.Reply) := (x.reader,x.ok,x.stored.map UInt32.toNat)

private def expected (x : Reader × Option Nat) := (x.1,x.2.isSome,x.2)

attribute [local irreducible] UlebIR.plan UlebIR.code

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open UlebIR (plan) in
private theorem loop_effect (memory : Bytes) (fuel : Nat) (shift acc : UInt32) (r : Reader)
    (schedule : shift.toNat + 7 * fuel = 35) :
    (plan.run memory fuel shift ⟨acc,none,none⟩ r).map effect =
      (loop memory uleb32 fuel shift.toNat acc.toNat r).map expected := by
  obtain ⟨_,_,limit,stride,eof,done⟩ := UlebIR.bounds
  induction fuel generalizing shift acc r with
  | zero =>
    have past : shift > plan.last := by
      simp only [limit,gt_iff_lt,UInt32.lt_iff_toNat_lt,UInt32.reduceToNat]
      omega
    rw [UlebIR.Loop.run,if_pos past,loop,done]
    · rfl
    · simp
  | succ fuel ih =>
    have pos : shift.toNat + 7 * fuel = 28 := by omega
    have active : ¬shift > plan.last := by
      simp only [limit,gt_iff_lt,UInt32.lt_iff_toNat_lt,UInt32.reduceToNat]
      omega
    rw [UlebIR.Loop.run,if_neg active,loop]
    cases Reader.load memory r 0 with
    | none => rfl
    | some reply =>
      obtain ⟨ok,next,b⟩ := reply
      cases ok with
      | false => rw [eof]; rfl
      | true =>
        simp only [bind,Option.bind_some,Bool.not_true,Bool.false_eq_true,if_false]
        rw [UlebIR.digit shift b acc (by omega)]
        simp only [uleb32,Body.eval,Test.eval,Scalar.eval]
        simp only [Comparison.test,Bool.and_eq_true,decide_eq_true_eq]
        split
        · rfl
        · rename_i passed
          have update := UlebIR.insert_eq shift b acc pos (by omega)
          split
          · split <;> simp [effect, expected, update]
          · have tail := ih (shift + 7) (UlebIR.insert shift b acc) next (by
              rw [UlebIR.advance_eq pos]; omega)
            rw [UlebIR.advance_eq pos,update] at tail
            rw [stride]
            exact tail

/-- Execute the actual declaration from memory.c. The five iterations
are a simulation bound. Exhaustion requires a failed C loop test. -/
def execute (memory : Bytes) (r : Reader) : Option UlebIR.Reply :=
  (Clang.read Header.importedUleb).bind (UlebIR.run memory r 5)

private theorem execute_eq (memory : Bytes) (r : Reader) :
    (execute memory r).map effect = (loop memory uleb32 5 0 0 r).map expected := by
  obtain ⟨init,start,_⟩ := UlebIR.bounds
  rw [execute,UlebIR.imported,Option.bind_some,UlebIR.run,UlebIR.decoded]
  simp only [bind,Option.bind_some,init,start]
  exact loop_effect memory 5 0 0 r (by decide)

def run (memory : Bytes) (r : Reader) : Option (Reader × Option Nat) :=
  ((execute memory r).map effect).map fun (next,ok,out) => (next,if ok then out else none)

private theorem loaded {r : Reader} {memory : Bytes} {sizeMax : Nat} (h : r.Live memory sizeMax)
    {b : UInt8} {bs : Bytes} (xs : r.unread memory = b :: bs) :
    Reader.load memory r 0 = some (true,r.skip 1,b) ∧ (r.skip 1).Live memory sizeMax := by
  have spec := Reader.byte_spec h
  rw [xs] at spec
  cases eq : Reader.byte? memory r with
  | none => rw [eq] at spec; cases spec
  | some pair =>
    have next := Reader.byte_next eq
    rw [eq] at spec
    cases spec with
    | some matched =>
      obtain ⟨v,s⟩ := pair
      change s = _ at next
      have value : v = b := matched.1
      subst v s
      refine ⟨?_,matched.2.1⟩
      simp [Reader.byte?, Option.bind_eq_some_iff] at eq
      grind

/-- Count through the first terminating byte, stopping earlier at EOF or the loop bound. -/
def count (fuel : Nat) (wire : List Byte) :=
  min fuel (min wire.length ((wire.takeWhile (fun b => !(b.val < 128))).length + 1))

private theorem loop_eq {memory : Bytes} {sizeMax : Nat} {r : Reader}
    (h : r.Live memory sizeMax) (fuel shift acc : Nat) (position : shift + 7*fuel = 35) :
    let wire := (r.unread memory).map UInt8.toFin
    ∃ out, loop memory uleb32 fuel shift acc r = some (r.skip (count fuel wire),out) ∧
      out.map (fun n => (n,wire.drop (count fuel wire))) = uleb32.loop fuel shift acc wire := by
  induction fuel generalizing r shift acc with
  | zero => exact ⟨none,by simp [count,loop,Reader.skip],rfl⟩
  | succ fuel ih =>
    dsimp only
    cases xs : r.unread memory with
    | nil =>
      have eof : r.pos = r.len := by
        have len := Reader.unread_length h
        rw [xs] at len
        have := h.cursor
        simp at len
        omega
      exact ⟨none,by simp [loop,Reader.byte_eof _ _ _ eof,count,Reader.skip],rfl⟩
    | cons b bs =>
      obtain ⟨load,live⟩ := loaded h xs
      rw [loop,load,List.map_cons,ReaderProgram.loop]
      simp only [bind,Option.bind_some]
      by_cases last : b.toNat < 128
      · have used : count (fuel+1) (b.toFin :: bs.map UInt8.toFin) = 1 := by
          simp [count,List.takeWhile,last]
        rw [used]
        simp [uleb32,Body.eval,Test.eval,Scalar.eval,Comparison.test,last]
        split
        · exact ⟨none,rfl,rfl⟩
        · split
          · exact ⟨none,rfl,rfl⟩
          · exact ⟨_,rfl,rfl⟩
      · have used : count (fuel+1) (b.toFin :: bs.map UInt8.toFin) =
            count fuel (bs.map UInt8.toFin) + 1 := by
          simp [count,List.takeWhile,last]
        rw [used,List.drop_succ_cons]
        have rest := Reader.unread_skip r 1 memory
        rw [xs,List.drop_succ_cons,List.drop_zero] at rest
        by_cases fifth : shift = 28
        · have noMore : fuel = 0 := by omega
          have big : b.toNat > 15 := by omega
          subst fuel
          exact ⟨none,by simp [uleb32,Body.eval,Test.eval,Scalar.eval,Comparison.test,
            fifth,big,count], by
            simp [uleb32,Body.eval,Test.eval,Scalar.eval,Comparison.test,fifth,big]⟩
        · have skip (n : Nat) : (r.skip 1).skip n = r.skip (n+1) := by
            simp [Reader.skip,Nat.add_comm,Nat.add_left_comm]
          have recursion := ih live (shift+7) (acc ||| ((b.toNat &&& 127) <<< shift)) (by omega)
          simp only [rest,skip] at recursion
          simpa [uleb32,Body.eval,Test.eval,Scalar.eval,Comparison.test,
            fifth,last] using recursion

/-- At any live offset the physical read has a defined result, including on
malformed encodings. Rejection preserves the output, but can consume bytes.
The exact same prefix determines the suffix on success. -/
theorem execute_live {memory : Bytes} {sizeMax : Nat} {r : Reader} (h : r.Live memory sizeMax) :
    let wire := (r.unread memory).map UInt8.toFin
    ∃ out : Option Nat, (execute memory r).map effect = some (r.skip (count 5 wire),out.isSome,out) ∧
      (r.skip (count 5 wire)).Live memory sizeMax ∧
      out.map (fun n => (n,((r.skip (count 5 wire)).unread memory).map UInt8.toFin)) =
        Header.readU32 wire := by
  dsimp only
  obtain ⟨out,exec,parsed⟩ := loop_eq h 5 0 0 (by decide)
  refine ⟨out,?_,Reader.skip_live h ?_,?_⟩
  · rw [execute_eq,exec]
    rfl
  · unfold count
    rw [List.length_map, Reader.unread_length h]
    omega
  · rw [Reader.unread_skip,List.map_drop,← Header.read_u32_eq,Header.nativeU32,Header.uleb_code]
    exact parsed

theorem run_eq {memory : Bytes} {sizeMax : Nat} {r : Reader} (h : r.Live memory sizeMax) :
    let wire := (r.unread memory).map UInt8.toFin
    ∃ out, run memory r = some (r.skip (count 5 wire),out) ∧
      (r.skip (count 5 wire)).Live memory sizeMax ∧
      out.map (fun n => (n,((r.skip (count 5 wire)).unread memory).map UInt8.toFin)) =
        Header.readU32 wire := by
  obtain ⟨out,result,live,parsed⟩ := execute_live h
  refine ⟨out,?_,live,parsed⟩
  rw [run,result]
  cases out <;> rfl

end RegScript.CSource.UlebCursor

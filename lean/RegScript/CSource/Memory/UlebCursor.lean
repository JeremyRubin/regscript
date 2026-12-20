import RegScript.CSourceReaderCore
import RegScript.Header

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

def run (memory : Bytes) (r : Reader) :=
  let p := Header.ulebCode
  loop memory p ((p.last - p.first) / p.step + 1) p.first p.initial r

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
theorem run_eq {memory : Bytes} {sizeMax : Nat} {r : Reader} (h : r.Live memory sizeMax) :
    let wire := (r.unread memory).map UInt8.toFin
    ∃ out, run memory r = some (r.skip (count 5 wire),out) ∧
      (r.skip (count 5 wire)).Live memory sizeMax ∧
      out.map (fun n => (n,((r.skip (count 5 wire)).unread memory).map UInt8.toFin)) =
        Header.readU32 wire := by
  dsimp only
  obtain ⟨out,exec,parsed⟩ := loop_eq h 5 0 0 (by decide)
  refine ⟨out,?_,Reader.skip_live h ?_,?_⟩
  · rw [run,Header.uleb_code]
    exact exec
  · unfold count
    rw [List.length_map, Reader.unread_length h]
    omega
  · rw [Reader.unread_skip,List.map_drop,← Header.read_u32_eq,Header.nativeU32,Header.uleb_code]
    exact parsed

end RegScript.CSource.UlebCursor

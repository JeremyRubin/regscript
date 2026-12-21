import RegScript.RV.Copy.Return

namespace RegScript.RVCopyLiterals
open RV64 Zstd Zstd.LiteralSource

set_option maxRecDepth 8192

def invoke (r : Registers) (f lit dst n : Nat) : Registers :=
  put (put (put (put r 10 f) 11 lit) 12 dst) 13 n

theorem Stack.invoke {r : Registers} {sp f lit dst n : Nat} (stack : Stack r sp)
    (frame : f < 2^64) (ptr : lit < 2^64) (out : dst < 2^64) (len : n < 2^64) :
    Stack (RVCopyLiterals.invoke r f lit dst n) sp := by
  refine ⟨stack.addr, stack.room, stack.sp, ?_⟩
  intro i
  simp only [RVCopyLiterals.invoke, put]
  have := stack.fits i
  repeat first | assumption | split

/-- Only a normal return with a Boolean result can advance the caller. -/
def answer (r : Registers) : Trace → Option Bool
  | .tail target t =>
    if target ≠ r 1 then none
    else if t 10 = 0 then some false else if t 10 = 1 then some true else none
  | _ => none

theorem answer_of_returned {r : Registers} {tr : Trace} {flag : Bool}
    (done : Returned r flag.toNat tr) : answer r tr = some flag := by
  cases tr <;> try contradiction
  obtain ⟨target, result, _⟩ := done
  rw [answer, target, if_neg (by simp), result]
  cases flag <;> rfl

/-- A caller supplies arguments afresh for each split, reuses all
RAM, and stops immediately on the first rejected request. -/
def calls (r : Registers) (f lit : Nat) : Nat → RAM → List Nat → Option (Bool × RAM)
  | _, m, [] => some (true, m)
  | dst, m, n :: ns => do
    let args := invoke r f lit dst n
    let run := (linked copyLiteralsBytes (codedFuel n) args).drive m
    let ok ← answer args run.1
    if ok then calls r f lit (dst+n) run.2 ns else some (false, run.2)

theorem Cursors.remaining {tree : Huffman} {m : RAM} {sp lit dst capacity segment i left a : Nat}
    {ls : List Lane} (c : Cursors m sp lit dst capacity segment i left a ls) :
    LiteralSource.remaining (ls.map (Lane.literal tree)) = left := by
  induction c with
  | nil => rfl
  | cons lane bound tail ih =>
    simp only [LiteralSource.remaining, List.map_cons, List.sum_cons, Lane.literal] at *
    omega

theorem Cursors.exhausted {m : RAM} {sp lit dst capacity segment i a : Nat}
    {ls : List Lane} (c : Cursors m sp lit dst capacity segment i 0 a ls) :
    ls = [] := by
  cases c with
  | nil => rfl
  | cons lane bound _ => have := lane.live; omega

end RegScript.RVCopyLiterals

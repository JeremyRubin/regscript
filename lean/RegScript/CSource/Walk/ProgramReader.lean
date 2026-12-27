import RegScript.CSourceReaderCore
import RegScript.Verifier.Imports

/-! The walk checks the active range before calling these resident byte
helpers. Interpret their imported return expressions, then compare both
effects with the checked `rs_byte` load from the same reader. -/
namespace RegScript.CSource.Walk.ProgramReader

open RestrictedC.Verifier (Expr Program)
open Clang.Release (programReader)

/-- Postincrement indexes with the old position and advances only the reader. -/
private def index (r : Reader) : Expr → Option (Nat × Reader)
  | .load (.arrow "pos" "size_t" (.load (.param "r" "Reader *"))) => some (r.pos, r)
  | .post "++" "size_t" (.arrow "pos" "size_t" (.load (.param "r" "Reader *"))) =>
    some (r.pos, r.skip 1)
  | _ => none

def eval (name : String) (memory : Bytes) (r : Reader) : Program → Option (Reader × UInt8)
  | ⟨fn, "uint8_t", "static inline ", [⟨"r", "Reader *", none, none, false⟩],
      .block [.ret (.convert .unqual "uint8_t" (.index "const uint8_t"
        (.load (.dot "data" "const uint8_t *"
          (.arrow "bytes" "RsSpan" (.load (.param "r" "Reader *"))))) subscript))]⟩ => do
    guard (fn == name)
    let (pos, after) ← index r subscript
    let base ← r.data
    let b ← memory[base + pos]?
    return (after, b)
  | _ => none

def peek (memory : Bytes) (r : Reader) := eval "rs_peek" memory r programReader[0].program
def next (memory : Bytes) (r : Reader) := eval "rs_next" memory r programReader[1].program

/-- Both helpers return the first unread byte. Only `rs_next` consumes it,
leaving the same live reader and suffix as the checked byte load. -/
theorem resident {r : Reader} {memory : Bytes} {sizeMax : Nat}
    (live : r.Live memory sizeMax) (inside : r.pos < r.len) :
    ∃ b, Reader.load memory r 0 = some (true, r.skip 1, b) ∧
      peek memory r = some (r, b) ∧ next memory r = some (r.skip 1, b) ∧
      (r.skip 1).Live memory sizeMax ∧ r.unread memory = b :: (r.skip 1).unread memory := by
  cases ptr : r.data with
  | none => have := live.nullEmpty ptr; omega
  | some base =>
    have available : base + r.pos < memory.length := by
      have bound := live.backing
      simp only [ptr, Option.getD_some] at bound
      omega
    let b := memory[base + r.pos]
    have found : memory[base + r.pos]? = some b := List.getElem?_eq_getElem available
    have loaded : Reader.load memory r 0 = some (true, r.skip 1, b) := by
      simp [Reader.load_eq, RestrictedC.runByte, RestrictedC.rsByte, Nat.ne_of_lt inside, ptr, found]
    refine ⟨b, loaded, ?_, ?_, Reader.skip_live live (by omega), ?_⟩
    · change (do let p ← r.data; let v ← memory[p + r.pos]?; return (r, v)) = _
      simp [ptr, found]
    · change (do let p ← r.data; let v ← memory[p + r.pos]?; return (r.skip 1, v)) = _
      simp [ptr, found]
    have spec := Reader.byte_spec live
    have checked : Reader.byte? memory r = some (b, r.skip 1) := by simp [Reader.byte?, loaded]
    rw [checked] at spec
    cases xs : r.unread memory <;> rw [xs] at spec
    · cases spec
    cases spec with
    | some h =>
      dsimp only at h
      rw [h.1, h.2.2]

end RegScript.CSource.Walk.ProgramReader

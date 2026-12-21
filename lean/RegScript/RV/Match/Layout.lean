import RegScript.RV.Match.Replay
import RegScript.RV.Match.Frame

namespace RegScript.RVPagedMatch
open RV64 RV64.FullFrame RVSlot Zstd

set_option maxRecDepth 8192

/-- Regions shared by all iterations. The optional table has one
halfword for each possible source page in this output. -/
structure Layout (r : Registers) (h : Prefix) (f out base start last : Nat) : Prop where
  addr : ReturnAddress code.length (r 1)
  space : f+112 < 2^64
  stack : f+112 = r 2
  fits : ∀ i, r i < 2^64
  record : out+184 ≤ 2^64
  room : base+min h.size 131072 ≤ 2^64
  backing : start+h.tape.length ≤ 2^64
  output : f+112 ≤ out ∨ out+184 ≤ f
  data : f+112 ≤ start ∨ start+h.tape.length ≤ f
  separate : out+184 ≤ start ∨ start+h.tape.length ≤ out
  frameAway : f+112 ≤ base ∨ base+min h.size 131072 ≤ f
  outAway : out+184 ≤ base ∨ base+min h.size 131072 ≤ out
  tapeAway : start+h.tape.length ≤ base ∨ base+min h.size 131072 ≤ start
  table : ∀ i, i*2048 < h.size →
    last+2*i+2 ≤ 2^64 ∧
    (last ≠ 0 → last+2*i+2 ≤ out ∨ out+184 ≤ last+2*i) ∧
    (last ≠ 0 → last+2*i+2 ≤ f ∨ f+112 ≤ last+2*i) ∧
    (last ≠ 0 → last+2*i+2 ≤ start ∨ start+h.tape.length ≤ last+2*i) ∧
    (last ≠ 0 → last+2*i+2 ≤ base ∨ base+min h.size 131072 ≤ last+2*i)

/-- At the start of an iteration the original frame remains readable.
The cursor, table and physical history describe the same prefix. -/
structure LoopState (r : Registers) (h : Prefix) (f out base start last pos : Nat)
    (original initial bytes mem : RAM) : Prop where
  init : RVDestination.Initial mem (schedule h) out base start pos
  pointer : readLE mem 8 (out+176) = last
  saved : ∀ p, f ≤ p → p < f+112 → mem p = applyStores (saves r f) original p
  history : ∀ i < min h.size 131072, mem (base+i) =
    Physical.replay (pageSlot wordRead (schedule h)) initial bytes pos i

end RegScript.RVPagedMatch

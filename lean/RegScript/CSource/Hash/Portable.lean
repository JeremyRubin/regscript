import RegScript.CSource.Hash.Digest
import RegScript.CSource.Hash.Rounds
import RegScript.CSource.Hash.Parser
import RegScript.CSource.Dispatch.Switch

namespace RegScript.CSource.PortableChain
open RestrictedC.Verifier Clang

/-- The two array elements after the borrowed prefix hold spans,
so updating the counter changes the bytes seen through its slot. -/
inductive Source where
  | counter | original | output

structure Scratch where
  counter : Bytes
  out : Bytes
  slots : List (Option Source)

def install (s : Scratch) (count offset : Nat) (source : Source) : Option Scratch := do
  guard (offset < s.slots.length ∧ count + offset < 64)
  return {s with slots := s.slots.set offset (some source)}

def setup (p : ChainRound.Rules) (count : Nat) (out : Bytes) : Option Scratch := do
  let s : Scratch := ⟨p.initial :: List.replicate 7 0,out,[none,none]⟩
  let s ← install s count 0 .counter
  install s count p.firstState .original

private def bytes (s : Scratch) (width : Nat) (state : Bytes) :
    Option Source → Option Bytes
  | some .counter => do
    guard (width ≤ s.counter.length)
    return s.counter.take width
  | some .original => some state
  | some .output => do
    guard (state.length ≤ s.out.length)
    return s.out.take state.length
  | none => none

/-- Pass the current spans to the host before replacing any output
bytes. The temporary digest and output are distinct objects. A false
callback and a stuck load or store have different results. -/
def round (p : ChainRound.Rules) (ctx : VM.Context) (parts : List Bytes)
    (width : Nat) (state : Bytes) (j : Nat) (s : Scratch) : Option (Option Scratch) := do
  guard (p.fromEnd ≤ width ∧ width - p.fromEnd < s.counter.length)
  let s := {s with counter := s.counter.set (width - p.fromEnd) j.toUInt8}
  guard (p.appended ≤ s.slots.length ∧ parts.length + p.appended ≤ 64)
  let extra ← (s.slots.take p.appended).mapM (bytes s width state)
  let some next := Digest.call ctx .sha256 (parts ++ extra) | return none
  guard (state.length ≤ next.length ∧ state.length ≤ s.out.length)
  let written := next.take state.length ++ s.out.drop state.length
  return some (← install {s with out := written} parts.length p.nextState .output)

/-- The caller supplies the code for digest_chain, including the
counted loop bounds, the copy length and the final return. -/
def loop (p : ChainRound.Rules) (ctx : VM.Context) (parts : List Bytes)
    (width : Nat) (state : Bytes) (first : Nat) : Nat → Scratch → Option (Option Bytes)
  | 0, s => some (some s.out)
  | n+1, s => do
    let some updated ← round p ctx parts width state first s | return none
    loop p ctx parts width state (first+1) n updated

def run (ctx : VM.Context) (parts : List Bytes) (width first stop : Nat)
    (state out : Bytes) (body : Program) : Option (Option Bytes) := do
  let p ← ChainRound.decode (body.tree false)
  guard (first < 2^32 ∧ stop < 2^32)
  let s ← setup p parts.length out
  loop p ctx parts width state first (stop-first) s

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

theorem program : Clang.read Hash.importedDigestChain = Dispatch.lookup "digest_chain" :=
  Release.hash_read _ (List.getElem_mem (l := Release.hash) (n := 5) (by decide))

theorem decoded :
    ((Dispatch.lookup "digest_chain").bind fun p => ChainRound.decode (p.tree false)) =
      some ChainRound.rules := by
  rw [← program]
  cases ok : Clang.read Hash.importedDigestChain with
  | none => rw [program] at ok; contradiction
  | some p =>
    rw [Option.bind_some,← Clang.sound ok]
    exact (Option.some_get ChainRound.decoded).symm

theorem loaded (ctx : VM.Context) (parts : List Bytes) (width first stop : Nat)
    (state out : Bytes) (start : first < 2^32) (limit : stop < 2^32) :
    (Clang.read Hash.importedDigestChain).bind (run ctx parts width first stop state out) =
      (setup ChainRound.rules parts.length out).bind
        (loop ChainRound.rules ctx parts width state first (stop-first)) := by
  obtain ⟨p,found,read⟩ := Option.bind_eq_some_iff.mp decoded
  rw [program,found,Option.bind_some,run,read]
  simp only [guard,start,limit,and_self,↓reduceIte]
  rfl

def ready (counter out : Bytes) (used : Bool) : Scratch :=
  ⟨counter,out,[some .counter,some (if used then .output else .original)]⟩

theorem setup_eq (count : Nat) (out : Bytes) (room : count ≤ 62) :
    setup ChainRound.rules count out = some (ready (List.replicate 8 0) out false) := by
  have a : count < 64 := by omega
  have b : count + 1 < 64 := by omega
  rw [ChainRound.layout]
  simp [setup,install,guard,a,b,ready]

def current (state out : Bytes) (used : Bool) :=
  if used then out.take state.length else state

theorem spans (counter state out : Bytes) (used : Bool) (width : Nat)
    (fits : width ≤ counter.length) (size : state.length ≤ out.length) :
    let s := ready counter out used
    (s.slots.take 2).mapM (bytes s width state) =
      some [counter.take width,current state out used] := by
  cases used <;> simp [ready,List.mapM_cons,bytes,guard,fits,size,current]

end RegScript.CSource.PortableChain

import RegScript.Nano.Site.Record
import RegScript.Nano.Site.Tally

namespace RegScript.NanoBase.WalkSite
open ControlBranch CandidateProbe TapeWalk ProgramTokens OperandFrame

abbrev Prefix := Nat → Nat → Nat → Nat → Option Nat → Option Nat

/-- Expanded lexical width when the target is absent, or the prefix to
a selected physical atom. Only enclosing loops consult the live ordinal. -/
def measureStep (byte ord : Nat → Nat) (next : Prefix) (pc len depth factor : Nat)
    (target : Option Nat) : Token → Option Nat
  | .invalid | .marker => none
  | .atom w _ => if w=0 then none else if target==some pc then some 0 else
      join (some factor) (next (pc+w) (len-w) depth factor target)
  | .loop _ size =>
    if depth<RoutineDepth.repeatLimit then
      let begin_ := pc+3
      let end_ := begin_+size
      let rest := len-3-size
      let complete := fun t => join (next begin_ size (depth+1) (factor*(byte (pc+1)+1)) none)
        (next end_ rest depth factor t)
      match target with
      | none => complete none
      | some k => if k<end_ then if k<begin_ then none else
          join (next begin_ size (depth+1) (factor*ord depth) none)
            (next begin_ size (depth+1) factor target)
        else complete target
    else none
  | .branch _ h yes no =>
    let begin_ := pc+h
    let split := begin_+yes
    let end_ := split+no
    let each := fun t => join (next begin_ yes depth factor none)
      (join (next split no depth factor none) (next end_ (len-h-yes-no) depth factor t))
    if h=0 then none else join (some factor) (match target with
      | none => each none
      | some j => if j<begin_ then none else if j<split then next begin_ yes depth factor target
        else if j<end_ then join (next begin_ yes depth factor none) (next split no depth factor target)
        else each target)

def measure (n : Nat) (rd : Reader) (byte ord : Nat → Nat) : Nat → Prefix
  | 0 => fun _ len _ factor target => if (len=0 ∨ factor=0) ∧ target.isNone then some 0 else none
  | fuel+1 => fun pc len depth factor target =>
    if factor=0 ∧ target.isNone then some 0 else if len=0 then if target.isNone then some 0 else none
    else if pc+len>n then none else measureStep byte ord (measure n rd byte ord fuel) pc len depth factor target
      (rd pc len depth)

structure Readable (p : Pins n m) (out : Layout 32 m) (f : Frame m) (rd : Reader) (byte ord : Nat → Nat) : Prop where
  safe : ∀ a b c,(rd a b c).fits b
  table : p.main.get f=ProgramFrame.inputFrame n rd false
  tableApart : ∀ i,out.localPin (p.main.pin i)=none
  byteApart : ∀ a i,out.localPin (p.bytes a i)=none
  ordApart : ∀ a i,out.localPin ((p.loopIndex a).pin i)=none
  bytes : ∀ a, a<n → number f (p.bytes a)=byte a
  ords : ∀ a, number f (p.loopIndex a).pin=ord a.val

private theorem step_tally {p : Pins n m} {out : Layout 32 m} {f : Frame m} {rd : Reader}
    {byte ord : Nat → Nat} (r : Readable p out f rd byte ord) (next : Range m) (pure_ : Prefix)
    (ih : ∀ a b d k t,d≤RoutineDepth.repeatLimit → Tally out f (next a b d k t) (pure_ a b d k t))
    (pc len depth k : Nat) (t : Option Nat) (tok : Token) (deep : depth≤RoutineDepth.repeatLimit) (inBounds : pc+len≤n) (shape : tok.fits len) :
    Tally out f (record p out next pc len depth k t tok) (measureStep byte ord pure_ pc len depth k t tok) := by
  have byteJump (a : Nat) (within : a<n) (action : Nat → Plan m) (delta : Option Nat) (hit : Tally out f (action (byte a)) delta) :
      Tally out f (.word (p.bytes a) 255 action) delta :=
    Tally.jump _ _ _ _ _ _ _ (r.byteApart a) (r.bytes a within) (by
      rw [←r.bytes a within]; exact Nat.le_of_lt_succ ((bits (fun i => f (p.bytes a i))).isLt)) hit
  have ordJump (a : Fin RoutineDepth.repeatLimit) (action : Nat → Plan m) (delta : Option Nat)
      (hit : Tally out f (action (ord a.val)) delta) : Tally out f (.word (p.loopIndex a).pin 255 action) delta :=
    Tally.jump _ _ _ _ _ _ _ (r.ordApart a) (r.ords a) (by
      rw [←r.ords a];exact Nat.le_of_lt_succ ((bits (fun i => f ((p.loopIndex a).pin i))).isLt)) hit
  cases tok with
  | invalid | marker => exact Tally.invalid out f
  | atom w _ =>
    simp only [record,atom,measureStep]
    split
    · exact Tally.invalid out f
    split
    · exact Tally.zero out f
    exact (Tally.plus out f k).seq (ih _ _ _ _ _ deep)
  | loop _ size =>
    have index : pc+1<n := by change 3+size≤len at shape;omega
    simp only [record,loop,measureStep]
    split
    · rename_i nested
      have down : depth+1≤RoutineDepth.repeatLimit := by omega
      cases t with
      | none => apply byteJump _ index; exact (ih _ _ _ _ _ down).seq (ih _ _ _ _ _ deep)
      | some t =>
        dsimp only
        split
        · split
          · exact Tally.invalid out f
          apply ordJump; exact (ih _ _ _ _ _ down).seq (ih _ _ _ _ _ down)
        apply byteJump _ index; exact (ih _ _ _ _ _ down).seq (ih _ _ _ _ _ deep)
    · exact Tally.invalid out f
  | branch _ h yes no =>
    simp only [record,arms,measureStep]
    split
    · exact Tally.invalid out f
    apply (Tally.plus out f k).seq
    cases t with
    | none => exact (ih _ _ _ _ _ deep).seq ((ih _ _ _ _ _ deep).seq (ih _ _ _ _ _ deep))
    | some t =>
      dsimp only
      split
      · exact Tally.invalid out f
      split
      · exact ih _ _ _ _ _ deep
      split
      · exact (ih _ _ _ _ _ deep).seq (ih _ _ _ _ _ deep)
      exact (ih _ _ _ _ _ deep).seq ((ih _ _ _ _ _ deep).seq (ih _ _ _ _ _ deep))

/-- On any scanner-certified table and disjoint physical inputs, the
full range program updates precisely the expanded prefix or rejects. -/
theorem measure_eq (p : Pins n m) (out : Layout 32 m) (f : Frame m) (rd : Reader)
    (byte ord : Nat → Nat) (r : Readable p out f rd byte ord) (fuel pc len depth factor : Nat)
    (t : Option Nat) (deep : depth≤RoutineDepth.repeatLimit) :
    Tally out f (range p out fuel pc len depth factor t) (measure n rd byte ord fuel pc len depth factor t) := by
  induction fuel generalizing pc len depth factor t with
  | zero =>
    simp only [range,measure];split
    · exact Tally.zero out f
    · exact Tally.invalid out f
  | succ fuel ih =>
    by_cases free : factor=0 ∧ t.isNone
    · simpa only [range,measure,if_pos free] using Tally.zero out f
    by_cases empty : len=0
    · simp only [range,measure,if_neg free,if_pos empty]
      split
      · exact Tally.zero out f
      · exact Tally.invalid out f
    by_cases large : pc+len>n
    · simpa only [range,measure,if_neg free,if_neg empty,if_pos large] using Tally.invalid out f
    simp only [measure,if_neg free,if_neg empty,if_neg large]
    intro x small
    have table : p.main.get (out.put f (siteBits x))=ProgramFrame.inputFrame n rd false := by
      rw [←r.table];funext i;simp [Layout.get,Layout.put,r.tableApart]
    rw [record_eq _ _ _ _ _ _ _ _ _ _ false r.safe table deep (by omega) free empty]
    exact step_tally r _ _ ih pc len depth factor t (rd pc len depth) deep (by omega) (r.safe pc len depth) x small

end RegScript.NanoBase.WalkSite

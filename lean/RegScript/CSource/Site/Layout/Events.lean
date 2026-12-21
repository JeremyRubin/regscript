import RegScript.CSource.Site.Layout.Trace

namespace RegScript.CSource.ReleaseLayout
open Native ReleaseSite
local instance : NatCast UInt64 := ⟨UInt64.ofNat⟩

variable {d : Directory} {wire : Bytes} {target : UInt32} {ord : Fin 4 → Option UInt8} {value : Nat → UInt8}
local notation "T" => Trace d wire target ord value
local notation "mark" => Layout.header target.toNat
local notation "wc" => Layout.wordCounts

private theorem atBranch (pc limit resume parent : Nat) (fs : List Scan.Saved) (l : Layout.Log UInt64) :
    Readable target ord value ⟨pc,limit,⟨false,resume,parent⟩::fs⟩ l := by
  intro f fs' r rs j atEnd frames; cases frames; simp

theorem opTrace {pc hi h tail a args rest} (fs : List Scan.Saved) (c : Layout.Counters)
    (rs : List (Layout.Repeat UInt64)) (live : pc ≠ hi) (view : rangeBytes wire pc hi = h::tail)
    (read : readItem d (Scan.loops fs) h tail = some (.op a args rest)) :
    T ⟨pc,hi,fs⟩ ⟨wc c,rs⟩ ⟨pc+1+args.length,hi,fs⟩ ⟨wc (mark pc false c),rs⟩ := by
  have head := read_physical read
  refine .more (mid := ⟨pc+1+args.length,hi,fs⟩) ?_ (Readable.at_header ⟨pc,hi,fs⟩ live target ord value _) ?_
  · simp [Scan.Grammar.step,live,view,ReleaseScan.grammar,head,Item.physical]
  · simp [observe,live,view,ReleaseScan.grammar,head,Item.physical,Layout.wordHeader,Trace.done]

theorem branchEnter {pc hi h tail cond w yes no rest} (fs : List Scan.Saved) (c : Layout.Counters)
    (rs : List (Layout.Repeat UInt64)) (live : pc ≠ hi) (view : rangeBytes wire pc hi = h::tail)
    (room : Scan.ifs fs < 32) (read : readItem d (Scan.loops fs) h tail = some (.branch cond w yes no rest)) :
    let start := pc+w
    let split := start+yes.length
    let stop := split+no.length
    T ⟨pc,hi,fs⟩ ⟨wc c,rs⟩ ⟨start,split,⟨false,stop,hi⟩::fs⟩ ⟨wc (mark pc false c),rs⟩ := by
  have head := read_physical read
  dsimp only
  refine .more (mid := ⟨pc+w,pc+w+yes.length,⟨false,pc+w+yes.length+no.length,hi⟩::fs⟩) ?_
    (Readable.at_header ⟨pc,hi,fs⟩ live target ord value _) ?_
  · simp [Scan.Grammar.step,live,view,ReleaseScan.grammar,head,Item.physical,Nat.not_le.mpr room]
  · simp [observe,live,view,ReleaseScan.grammar,head,Item.physical,Layout.wordHeader,Trace.done]

theorem branchSwitch (split stop hi : Nat) (fs : List Scan.Saved) (counts : Layout.Counters UInt64)
    (rs : List (Layout.Repeat UInt64)) (le : split ≤ stop) :
    let pushed := ⟨false,stop,hi⟩ :: fs
    T ⟨split,split,pushed⟩ ⟨counts,rs⟩ ⟨split,stop,pushed⟩ ⟨counts,rs⟩ := by
  dsimp only
  by_cases lt : split < stop
  · refine .more (mid := ⟨split,stop,⟨false,stop,hi⟩::fs⟩) ?_ (atBranch split split stop hi fs _) ?_
    · simp [Scan.Grammar.step,lt]
    · cases rs <;> simp [observe,Trace.done]
  · have eq : split = stop := by omega
    subst stop; exact .done ..

theorem branchPop (stop hi : Nat) (fs : List Scan.Saved) (counts : Layout.Counters UInt64)
    (rs : List (Layout.Repeat UInt64)) :
    T ⟨stop,stop,⟨false,stop,hi⟩::fs⟩ ⟨counts,rs⟩ ⟨stop,hi,fs⟩ ⟨counts,rs⟩ := by
  refine .more (mid := ⟨stop,hi,fs⟩) ?_ (atBranch stop stop stop hi fs _) ?_
  · simp [Scan.Grammar.step]
  · cases rs <;> simp [observe,Trace.done]

theorem loopEnter {pc hi h tail count body rest} (fs : List Scan.Saved) (c : Layout.Counters)
    (rs : List (Layout.Repeat UInt64)) (live : pc ≠ hi) (view : rangeBytes wire pc hi = h::tail)
    (room : Scan.loops fs < 4) (read : readItem d (Scan.loops fs) h tail = some (.loop count body rest)) :
    let start := pc+3
    let stop := start+body.length
    let saved := ⟨body.length,c.next.toUInt64,count.toNat+1⟩ :: rs
    T ⟨pc,hi,fs⟩ ⟨wc c,rs⟩ ⟨start,stop,⟨true,stop,hi⟩::fs⟩ ⟨wc (mark pc true c),saved⟩ := by
  have head := read_physical read
  dsimp only
  refine .more (mid := ⟨pc+3,pc+3+body.length,⟨true,pc+3+body.length,hi⟩::fs⟩) ?_
    (Readable.at_header ⟨pc,hi,fs⟩ live target ord value _) ?_
  · simp [Scan.Grammar.step,live,view,ReleaseScan.grammar,head,Item.physical,Nat.not_le.mpr room]
  · simp only [observe,live,if_false,view,ReleaseScan.grammar,head,Item.physical]
    rw [Layout.wordHeader]; exact .done ..

theorem loopPop (start size hi base copies : Nat) (fs : List Scan.Saved) (c : Layout.Counters)
    (rs : List (Layout.Repeat UInt64)) (wide : base ≤ c.next)
    (slot : ∀ j : Fin 4, j.val = Scan.loops fs → start ≤ target.toNat ∧ target.toNat < start+size →
      ord j = some (value j.val)) :
    let stop := start+size
    let pushed := ⟨true,stop,hi⟩ :: fs
    let saved := ⟨size,base.toUInt64,copies⟩ :: rs
    let closed := Layout.closeRepeat target.toNat start stop base copies (value (Scan.loops fs)).toNat c
    T ⟨stop,stop,pushed⟩ ⟨wc c,saved⟩ ⟨stop,hi,fs⟩ ⟨wc closed,rs⟩ := by
  dsimp only
  refine .more (mid := ⟨start+size,hi,fs⟩) ?_ ?_ ?_
  · simp [Scan.Grammar.step]
  · intro f fs' r rest j _ frames reps tag depth hit
    cases frames; cases reps
    exact slot j depth (by simpa only [Nat.add_sub_cancel] using hit)
  · simp [observe,Layout.wordClose _ _ _ _ _ _ _ wide,Trace.done]

end RegScript.CSource.ReleaseLayout

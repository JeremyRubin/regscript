import RegScript.Nano.Site.Window

namespace RegScript.NanoBase.WalkSite
open ReleaseControl ReleaseSite ProgramTokens

def byteValue (wire : Bytes) (at_ : Nat) := (wire[at_]?.getD 0).toNat

abbrev walk (d : Directory) (wire : Bytes) (ord : Nat → Nat) :=
  measure wire.length (ProgramTokens.source d false wire) (byteValue wire) ord

private theorem empty (n : Nat) (rd : Reader) (byte ord : Nat → Nat) (fuel pc depth k : Nat) :
    measure n rd byte ord fuel pc 0 depth k none=some 0 := by
  cases fuel <;> simp [measure]

private theorem zero (n : Nat) (rd : Reader) (byte ord : Nat → Nat) (fuel pc len depth : Nat) :
    measure n rd byte ord fuel pc len depth 0 none=some 0 := by
  cases fuel <;> simp [measure]

theorem whole_step {d : Directory} {wire : Bytes} {ord : Nat → Nat} {pc depth h tail node}
    (anchor : ProgramTokens.At wire pc (h::tail)) (read : readItem d depth h tail=some node)
    (fuel factor : Nat) (k : factor≠0) :
    walk d wire ord (fuel+1) pc (h::tail).length depth factor none=
      measureStep (byteValue wire) ord (walk d wire ord fuel) pc (h::tail).length depth factor none (geometry node) := by
  have bound := window_bound anchor
  simp only [walk,measure,k,false_and,if_false,List.length_cons,Nat.succ_ne_zero,if_neg (show ¬pc+(tail.length+1)>wire.length from Nat.not_lt.mpr bound)]
  rw [show tail.length+1=(h::tail).length from rfl,window_record anchor read]

private theorem atom_width (t pc : Nat) (ords : List Nat) (a : Atom) :
    (VM.instrLayout t ords (layoutInstr (.atom pc a))).width=1 := by cases a <;> rfl

/-- A fully skipped lexical interval contributes its unbounded release
width times the number of visits, even when it holds empty loop bodies. -/
theorem whole_width {d : Directory} {depth pc bs code} (shape : Shape d depth pc bs code)
    (wire : Bytes) (base : Nat) (ord : Nat → Nat) (fuel k t : Nat) (ords : List Nat)
    (anchor : ProgramTokens.At wire (base+pc) bs) (size : bs.length≤fuel) :
    walk d wire ord fuel (base+pc) bs.length depth.loops k none=
      some (k*(VM.codeLayout t ords (layoutCode code)).width) := by
  induction shape generalizing fuel k ords with
  | nil depth pc => simpa only [List.length_nil,layoutCode,VM.codeLayout,Nat.mul_zero] using empty _ _ _ _ fuel (base+pc) depth.loops k
  | @op dep pc h tail a args rest code read suffix ih =>
    by_cases no : k=0
    · subst k;simpa only [Nat.zero_mul] using zero _ _ _ _ fuel (base+pc) (h::tail).length dep.loops
    cases fuel with
    | zero => simp at size
    | succ fuel =>
      have tailLen := congrArg List.length (op_span read)
      simp only [List.length_append] at tailLen
      have sub := op_window anchor read
      rw [show base+pc+1+args.length=base+(pc+1+args.length) by omega] at sub
      have tailSize : rest.length≤fuel := by simp only [List.length_cons] at size;omega
      have value := ih fuel k ords sub tailSize
      rw [whole_step anchor read fuel k no]
      simp only [geometry,measureStep,show 1+args.length≠0 by omega,if_false,List.length_cons]
      change join (some k) (walk d wire ord fuel (base+pc+(1+args.length)) (tail.length+1-(1+args.length)) dep.loops k none)=_
      rw [show base+pc+(1+args.length)=base+(pc+1+args.length) by omega,
        show tail.length+1-(1+args.length)=rest.length by omega,value]
      simp [join,layoutCode,VM.codeLayout,VM.SiteLayout.append,atom_width,Nat.mul_add]
  | @branch dep pc h tail c w ys ns rest left right code read room y n s iy inn ir =>
    by_cases no : k=0
    · subst k;simpa only [Nat.zero_mul] using zero _ _ _ _ fuel (base+pc) (h::tail).length dep.loops
    cases fuel with
    | zero => simp at size
    | succ fuel =>
      have len := branch_span read
      obtain ⟨ywin,nwin,rwin⟩ := branch_windows anchor read
      have restFit : rest.length≤fuel := by simp only [List.length_cons] at size;omega
      have yFit : ys.length≤fuel := by simp only [List.length_cons] at size;omega
      have nFit : ns.length≤fuel := by simp only [List.length_cons] at size;omega
      have yval := iy fuel k ords (by simpa only [Nat.add_assoc] using ywin) yFit
      have nval := inn fuel k ords (by simpa only [Nat.add_assoc] using nwin) nFit
      have rval := ir fuel k ords (by simpa only [Nat.add_assoc] using rwin) restFit
      rw [whole_step anchor read fuel k no]
      simp only [geometry,measureStep,if_neg (show w≠0 by omega),List.length_cons]
      rw [show tail.length+1-w-ys.length-ns.length=rest.length by omega]
      simp only [Nat.add_assoc] at yval nval rval ⊢
      rw [yval,nval,rval]
      simp [join,layoutCode,layoutInstr,VM.codeLayout,VM.instrLayout,VM.SiteLayout.append,Nat.mul_add,Nat.add_assoc]
  | @loop dep pc h tail count body rest inner code read depthRoom child suffix ic ir =>
    by_cases no : k=0
    · subst k;simpa only [Nat.zero_mul] using zero _ _ _ _ fuel (base+pc) (h::tail).length dep.loops
    cases fuel with
    | zero => simp at size
    | succ fuel =>
      have last : byteValue wire (base+pc+1)=count.toNat := congrArg UInt8.toNat (window_last anchor read)
      obtain ⟨bodyWin,rwin⟩ := loop_windows anchor read
      have len := loop_span read
      have bodyFit : body.length≤fuel := by simp only [List.length_cons] at size;omega
      have restFit : rest.length≤fuel := by simp only [List.length_cons] at size;omega
      have bval := ic fuel (k*(count.toNat+1)) ords.tail (by simpa only [Nat.add_assoc] using bodyWin) bodyFit
      have rval := ir fuel k ords (by simpa only [Nat.add_assoc] using rwin) restFit
      rw [whole_step anchor read fuel k no]
      simp only [geometry,measureStep,if_pos depthRoom,last,List.length_cons]
      rw [show tail.length+1-3-body.length=rest.length by omega]
      simp only [Nat.add_assoc] at bval rval ⊢
      rw [bval,rval]
      simp only [join,bind,Option.bind_some,pure,layoutCode,layoutInstr,VM.codeLayout,VM.instrLayout,VM.SiteLayout.append,Nat.mul_add k (_*_)]
      rw [Nat.mul_assoc]

end RegScript.NanoBase.WalkSite

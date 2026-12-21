import RegScript.Nano.Site.Width
import RegScript.NativeLayout

namespace RegScript.NanoBase.WalkSite
open ReleaseControl ReleaseSite ProgramTokens VM

private theorem atom_layout (t pc : Nat) (ords : List Nat) (a : Atom) :
    instrLayout t ords (layoutInstr (.atom pc a))=⟨1,if pc=t then some 0 else none⟩ := by cases a <;> rfl

/-- A sibling outside the target's physical byte range can contribute
width but cannot supply an earlier competing index. -/
theorem outside_index {d : Directory} {depth pc bs code} (s : Shape d depth pc bs code) (t : Nat) (ords : List Nat)
    (apart : t<pc ∨ pc+bs.length≤t) : (codeLayout t ords (layoutCode code)).index=none := by
  induction s generalizing ords with
  | nil => rfl
  | @op dep pc h tail a args rest code read suffix ih =>
    have geo := congrArg List.length (op_span read)
    simp only [List.length_append] at geo
    simp only [List.length_cons] at apart
    simp [layoutCode,codeLayout,atom_layout,SiteLayout.append,if_neg (show pc≠t by omega),ih ords (by omega)]
  | @branch dep pc h tail c n yes no rest ys ns xs read room left right suffix iy inn ir =>
    have geo := branch_span read
    simp only [List.length_cons] at apart
    simp [layoutCode,layoutInstr,codeLayout,instrLayout,SiteLayout.append,iy ords (by omega),
      inn ords (by omega),ir ords (by omega)]
  | @loop dep pc h tail count body rest inner xs read room child suffix ib ir =>
    have geo := loop_span read
    simp only [List.length_cons] at apart
    simp [layoutCode,layoutInstr,codeLayout,instrLayout,SiteLayout.append,ib ords.tail (by omega),ir ords (by omega)]

private theorem single_step {d : Directory} {wire : Bytes} {ord : Nat → Nat} {pc depth h tail node}
    (anchor : ProgramTokens.At wire pc (h::tail)) (read : readItem d depth h tail=some node) (fuel t : Nat) :
    walk d wire ord (fuel+1) pc (h::tail).length depth 1 (some t)=
      measureStep (byteValue wire) ord (walk d wire ord fuel) pc (h::tail).length depth 1 (some t) (geometry node) := by
  have bound := window_bound anchor
  simp only [walk,measure,false_and,if_false,List.length_cons,Nat.succ_ne_zero,
    if_neg (show ¬pc+(tail.length+1)>wire.length from Nat.not_lt.mpr bound)]
  rw [show tail.length+1=(h::tail).length from rfl,window_record anchor read]

theorem focus_eq {d : Directory} {depth pc bs code} (shape : Shape d depth pc bs code)
    (wire : Bytes) (base : Nat) (ord : Nat → Nat) (fuel t : Nat) (ords : List Nat)
    (anchor : ProgramTokens.At wire (base+pc) bs) (size : bs.length≤fuel)
    (live : Native.Layout.Slots ord depth.loops ords) (focus : Focus t ords code) :
    ∃ i,walk d wire ord fuel (base+pc) bs.length depth.loops 1 (some (base+t))=some i ∧
      (codeLayout t ords (layoutCode code)).index=some i := by
  induction shape generalizing fuel ords with
  | nil => cases focus
  | @op dep pc h tail a args rest code read suffix ih =>
    cases fuel with
    | zero => simp at size
    | succ fuel =>
      have len := congrArg List.length (op_span read)
      simp only [List.length_append] at len
      have next := op_window anchor read
      have sub : ProgramTokens.At wire (base+(pc+1+args.length)) rest := by simpa only [Nat.add_assoc] using next
      rw [single_step anchor read fuel (base+t)]
      cases focus with
      | here => exact ⟨0,by simp [geometry,measureStep],by simp [layoutCode,codeLayout,atom_layout,SiteLayout.append]⟩
      | tail hdr found =>
        have inner := suffix.focus_inside found
        have size' : rest.length≤fuel := by simp only [List.length_cons] at size;omega
        obtain ⟨i,hv,idx⟩ := ih fuel _ sub size' live found
        refine ⟨1+i,?_,?_⟩
        · simp only [geometry,measureStep,if_neg (show 1+args.length≠0 by omega),Option.some_beq_some,
            beq_eq_false_iff_ne.mpr (show base+t≠base+pc by omega),Bool.false_eq_true,if_false,List.length_cons]
          rw [show base+pc+(1+args.length)=base+(pc+1+args.length) by omega,
            show tail.length+1-(1+args.length)=rest.length by omega,hv];rfl
        · simp [layoutCode,codeLayout,atom_layout,SiteLayout.append,show pc≠t by omega,idx]
  | @branch dep pc h tail c w yes no rest ys ns xs read limit left right suffix iy inn ir =>
    cases fuel with
    | zero => simp at size
    | succ fuel =>
      have geo := branch_span read
      obtain ⟨ywin,nwin,rwin⟩ := branch_windows anchor read
      simp only [Nat.add_assoc] at ywin nwin rwin
      have yFit : yes.length≤fuel := by simp only [List.length_cons] at size;omega
      have nFit : no.length≤fuel := by simp only [List.length_cons] at size;omega
      have rFit : rest.length≤fuel := by simp only [List.length_cons] at size;omega
      rw [single_step anchor read fuel (base+t)]
      simp only [geometry,measureStep,if_neg (show w≠0 by omega),List.length_cons,
        show tail.length+1-w-yes.length-no.length=rest.length by omega]
      cases focus with
      | left _ _ _ found =>
        have inside := left.focus_inside found
        obtain ⟨i,hv,idx⟩ := iy fuel _ (by simpa only [Nat.add_assoc] using ywin) yFit live found
        refine ⟨1+i,?_,?_⟩
        · simp only [if_neg (show ¬base+t<base+pc+w by omega),if_pos (show base+t<base+pc+w+yes.length by omega)]
          simpa only [Nat.add_assoc,join,bind,pure,Option.bind_some] using congrArg (join (some 1)) hv
        · simp [layoutCode,layoutInstr,codeLayout,instrLayout,SiteLayout.append,idx]
      | right _ _ _ found =>
        have inside := right.focus_inside found
        obtain ⟨i,hv,idx⟩ := inn fuel _ (by simpa only [Nat.add_assoc] using nwin) nFit live found
        have width := whole_width left wire base ord fuel 1 t ords (by simpa only [Nat.add_assoc] using ywin) yFit
        have prior := outside_index left t ords (by omega)
        refine ⟨1+((codeLayout t ords (layoutCode ys)).width+i),?_,?_⟩
        · simp only [if_neg (show ¬base+t<base+pc+w by omega),if_neg (show ¬base+t<base+pc+w+yes.length by omega),
            if_pos (show base+t<base+pc+w+yes.length+no.length by omega)]
          simp only [Nat.add_assoc] at width hv ⊢;rw [width,hv];simp [join]
        · simp [layoutCode,layoutInstr,codeLayout,instrLayout,SiteLayout.append,prior,idx]
      | tail _ found =>
        have inside := suffix.focus_inside found
        obtain ⟨i,hv,idx⟩ := ir fuel _ (by simpa only [Nat.add_assoc] using rwin) rFit live found
        have yv := whole_width left wire base ord fuel 1 t ords (by simpa only [Nat.add_assoc] using ywin) yFit
        have nv := whole_width right wire base ord fuel 1 t ords (by simpa only [Nat.add_assoc] using nwin) nFit
        have yn := outside_index left t ords (by omega)
        have nn := outside_index right t ords (by omega)
        refine ⟨1+((codeLayout t ords (layoutCode ys)).width+((codeLayout t ords (layoutCode ns)).width+i)),?_,?_⟩
        · simp only [if_neg (show ¬base+t<base+pc+w by omega),if_neg (show ¬base+t<base+pc+w+yes.length by omega),
            if_neg (show ¬base+t<base+pc+w+yes.length+no.length by omega)]
          simp only [Nat.add_assoc] at yv nv hv ⊢;rw [yv,nv,hv];simp [join]
        · simp [layoutCode,layoutInstr,codeLayout,instrLayout,SiteLayout.append,yn,nn,idx,Nat.add_assoc]
  | @loop dep pc h tail count body rest inner xs read room child suffix ib ir =>
    cases fuel with
    | zero => simp at size
    | succ fuel =>
      have geo := loop_span read
      obtain ⟨bw,rw_⟩ := loop_windows anchor read
      simp only [Nat.add_assoc] at bw rw_
      have bFit : body.length≤fuel := by simp only [List.length_cons] at size;omega
      have rFit : rest.length≤fuel := by simp only [List.length_cons] at size;omega
      have last : byteValue wire (base+pc+1)=count.toNat := congrArg UInt8.toNat (window_last anchor read)
      rw [single_step anchor read fuel (base+t)]
      simp only [geometry,measureStep,if_pos room,List.length_cons,show tail.length+1-3-body.length=rest.length by omega]
      cases focus with
      | @loop innerOrds _ _ _ _ o found =>
        have inside := child.focus_inside found
        have seen := live.head o rfl
        obtain ⟨i,hv,idx⟩ := ib fuel _ (by simpa only [Nat.add_assoc] using bw) bFit live.tail found
        change (codeLayout t innerOrds (layoutCode inner)).index=some i at idx
        have width := whole_width child wire base ord fuel o t innerOrds (by simpa only [Nat.add_assoc] using bw) bFit
        refine ⟨o*(codeLayout t innerOrds (layoutCode inner)).width+i,?_,?_⟩
        · simp only [if_pos (show base+t<base+pc+3+body.length by omega),if_neg (show ¬base+t<base+pc+3 by omega),
            seen,Nat.one_mul]
          simp only [Nat.add_assoc] at width hv ⊢;rw [width,hv];rfl
        · simp [layoutCode,layoutInstr,codeLayout,instrLayout,SiteLayout.append,idx]
      | tail _ found =>
        have inside := suffix.focus_inside found
        obtain ⟨i,hv,idx⟩ := ir fuel _ (by simpa only [Nat.add_assoc] using rw_) rFit live found
        have width := whole_width child wire base ord fuel (count.toNat+1) t ords.tail (by simpa only [Nat.add_assoc] using bw) bFit
        have sn := outside_index child t ords.tail (by omega)
        refine ⟨(count.toNat+1)*(codeLayout t ords.tail (layoutCode inner)).width+i,?_,?_⟩
        · simp only [if_neg (show ¬base+t<base+pc+3+body.length by omega),last,Nat.one_mul]
          simp only [Nat.add_assoc] at width hv ⊢;rw [width,hv];rfl
        · simp [layoutCode,layoutInstr,codeLayout,instrLayout,SiteLayout.append,sn,idx]

end RegScript.NanoBase.WalkSite

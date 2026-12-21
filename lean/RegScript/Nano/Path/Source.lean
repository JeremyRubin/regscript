import RegScript.Nano.Hashing.HashSources

namespace RegScript.NanoBase.WalkHashOps
open VM ReleaseMachine OperandFrame

def pathResult (host : Host) (dst : Nat) (pre : Bytes) (width size index depth leaf : Nat) (node siblings : Bytes) (st : State) :=
  let parent := pre.length+2*width+2*size
  (if leaf=0 then some node else hashN host.context size (pre++bigEndian 0 width++bigEndian index width++node)).bind fun first =>
    ((BaseMode.path host.context pre width size 0 index depth first {stream:=siblings}).map Prod.fst).bind fun root =>
      finishHash dst root (Compute.path parent depth leaf) (depth+leaf)
        (depth*Compute.blocks parent+leaf*Compute.blocks (parent-size)) st

def pathInput (host : Host) (os : List Nat) (dst : Nat) (mode packed sel : UInt8) (pre indexBytes : Bytes) (st : State) :=
  let width := 1+packed.toNat/32
  let size := 1+packed.toNat%32
  let depth := mode.toNat%128
  let idx := unsigned indexBytes
  let parent := pre.length+2*width+2*size
  if indexBytes.length≤8 ∧ idx<256^width ∧ parent≤1024 then
    ((if sel=255 then takeStream size else ReleaseMachine.source os.head? sel) st).bind fun q =>
      if q.1.length=size then (takeStream (depth*size) q.2).bind fun sib =>
        pathResult host dst pre width size idx depth (mode.toNat/128) q.1 sib.1 sib.2
      else none
  else none

private theorem takenSize (n : Nat) (st t : State) (v : Bytes) (taken : takeStream n st=some (v,t)) : v.length=n := by
  simp only [takeStream,Wire.span,bind,pure] at taken
  split at taken
  · rename_i ok;cases taken;exact ok
  · contradiction

private def pathLast (host : Host) (dst : Nat) (pre : Bytes) (width size index depth leaf : Nat)
    (node siblings : Bytes) : Op Unit := do
  let parent := pre.length+2*width+2*size
  debit (Compute.path parent depth leaf)
  let first ← if leaf=0 then pure node else liftM (hashN host.context size [pre,bigEndian 0 width,bigEndian index width,node].flatten)
  let root ← liftM (CSource.ReleaseHashRounds.path false host.context pre width size index depth first siblings)
  hashCount (depth+leaf) (depth*blocks parent+leaf*blocks (parent-size))
  ReleaseMachine.write dst root


private def pathTail (host : Host) (os : List Nat) (dst : Nat) (pre indexBytes : Bytes) : Op Unit := do
  guard (indexBytes.length≤8)
  let mode := (← codeByte).toNat
  let packed := (← codeByte).toNat
  let sel ← codeByte
  let width := 1+packed/32
  let size := 1+packed%32
  let index := unsigned indexBytes
  let depth := mode%128
  let leaf := mode/128
  guard (index<256^width)
  let node ← if sel=255 then takeStream size else ReleaseMachine.source os.head? sel
  guard (node.length=size)
  let siblings ← takeStream (depth*size)
  let parent := pre.length+2*width+2*size
  guard (parent≤1024)
  pathLast host dst pre width size index depth leaf node siblings

private theorem factor (c : Prop) [Decidable c] (p q : Op α) (k : α → Op β) (s : State) :
    (if c then StateT.bind p k else StateT.bind q k) s=((if c then p else q) s).bind (fun a => k a.1 a.2) := by split <;>rfl

private theorem pathLast_eq (host : Host) (dst : Nat) (pre : Bytes) (width size index depth leaf : Nat)
    (node siblings : Bytes) (st : State) (w1 : 1≤width) (w8 : width≤8) (s520 : size≤520)
    (range : index<256^width) (h127 : depth≤127) (sibSize : siblings.length=depth*size) :
    FramedPolicy.finish (pathLast host dst pre width size index depth leaf node siblings st)=
      pathResult host dst pre width size index depth leaf node siblings st := by
  let parent := pre.length+2*width+2*size
  let fuel := Compute.path parent depth leaf
  let calls := depth+leaf
  let count := depth*Compute.blocks parent+leaf*Compute.blocks (parent-size)
  let root := fun v => (BaseMode.path host.context pre width size 0 index depth v {stream:=siblings}).map Prod.fst
  let input := pre++bigEndian 0 width++bigEndian index width++node
  let first := if leaf=0 then some node else hashN host.context size input
  have good : 1≤width ∧ width≤8 ∧ size≤520 ∧ index<256^width ∧ depth≤127 ∧ siblings.length=depth*size :=
    ⟨w1,w8,s520,range,h127,sibSize⟩
  have compute (v) : CSource.ReleaseHashRounds.path false host.context pre width size index depth v siblings=root v := by
    simp only [CSource.ReleaseHashRounds.path,guard,if_pos good,Bool.false_eq_true,if_false,pure_bind];rfl
  have flattened : [pre,bigEndian 0 width,bigEndian index width,node].flatten=input := by simp [input]
  by_cases pay : fuel≤st.remaining
  · let t := {st with remaining:=st.remaining-fuel}
    have fee : debit fuel st=some ((),t) := if_pos pay
    simp only [pathLast,bind,StateT.bind,flattened]
    change FramedPolicy.finish ((debit fuel st).bind _)=_
    rw [fee,Option.bind_some]
    have lifted {α} (q : Option α) (s : State) : (liftM q : Op α) s=q.map (fun a => (a,s)) := by cases q <;>rfl
    rw [factor]
    have runFirst : ((if leaf=0 then pure node else liftM (hashN host.context size input) : Op Bytes) t)=first.map (fun n => (n,t)) := by
      by_cases l : leaf=0 <;>simp only [l,if_true,if_false,first,pure,StateT.pure,lifted,Option.map_some] <;>rfl
    rw [runFirst]
    change FramedPolicy.finish ((first.map _).bind _)=first.bind (fun n => (root n).bind (fun v => finishHash dst v fuel calls count st))
    cases hFirst : first with
    | none => rfl
    | some n =>
      simp only [Option.map_some,Option.bind_some,compute,lifted,StateT.bind,bind]
      cases r : root n with
      | none => rfl
      | some v =>
        change FramedPolicy.finish (ReleaseMachine.write dst v (MountedTrace.hashPaid st fuel calls count))=finishHash dst v fuel calls count st
        rw [finishHash,if_pos pay]
  · have fee : debit fuel st=none := if_neg pay
    change FramedPolicy.finish ((debit fuel st).bind _)=first.bind (fun n => (root n).bind (fun v => finishHash dst v fuel calls count st))
    rw [fee]
    cases first with
    | none => rfl
    | some n =>
      change FramedPolicy.finish none=(root n).bind _
      cases root n <;>simp only [Option.bind_some,Option.bind_none,finishHash,if_neg pay] <;>rfl

set_option linter.unusedSimpArgs false in
private theorem pathTail_eq (host : Host) (os : List Nat) (dst : Nat) (pre idx : Bytes) (mode packed sel : UInt8)
    (st : State) (code : st.code=[mode,packed,sel]) :
    FramedPolicy.finish (pathTail host os dst pre idx st)=pathInput host os dst mode packed sel pre idx {st with code:=[]} := by
  let aw := 1+packed.toNat/32
  let n := 1+packed.toNat%32
  let depth := mode.toNat%128
  let leaf := mode.toNat/128
  let parent := pre.length+2*aw+2*n
  let t := {st with code:=[]}
  let node := (if sel=255 then takeStream n else ReleaseMachine.source os.head? sel) t
  simp only [pathTail,guard,StateT.bind,pure,bind,pathInput]
  by_cases indexSize : idx.length≤8
  · simp only [indexSize,if_true,true_and,StateT.pure,pure,bind,StateT.bind,Option.bind_some,codeByte,code]
    by_cases index : unsigned idx<256^aw
    · simp only [show unsigned idx<256^(1+packed.toNat/32) from index,if_true,true_and,StateT.pure,pure,bind,Option.bind_some]
      rw [factor]
      change FramedPolicy.finish (node.bind _)=if parent≤1024 then node.bind _ else none
      cases read : node with
      | none => split <;>rfl
      | some q =>
        obtain ⟨v,u⟩ := q
        by_cases sized : v.length=n
        · dsimp only [n] at sized
          simp only [Option.bind_some,guard,StateT.bind,bind,if_pos sized,pure,StateT.pure]
          change FramedPolicy.finish ((takeStream (depth*n) u).bind _)=_
          cases taken : takeStream (depth*n) u with
          | none => split <;>rfl
          | some sib =>
            obtain ⟨bytes,r⟩ := sib
            by_cases cap : parent≤1024
            · have limit := cap
              dsimp only [parent,aw,n] at limit
              simp only [Option.bind_some,guard,bind,StateT.bind,pure,StateT.pure,if_pos limit,if_pos cap,if_pos sized,taken]
              exact pathLast_eq host dst pre aw n (unsigned idx) depth leaf v bytes r (by dsimp [aw];omega)
                (by have := packed.toNat_lt;dsimp [aw];omega) (by dsimp [n];omega) index (by dsimp [depth];omega)
                (takenSize _ _ _ _ taken)
            · have limit := cap
              dsimp only [parent,aw,n] at limit
              simp only [Option.bind_some,guard,bind,StateT.bind,pure,if_neg cap,if_neg limit];rfl
        · dsimp only [n] at sized
          simp only [Option.bind_some,guard,bind,StateT.bind,pure,if_neg sized]
          split <;>rfl
    · simp only [show ¬unsigned idx<256^(1+packed.toNat/32) from index,if_false,false_and,and_false];rfl
  · simp only [indexSize,if_false,false_and];rfl

theorem pathSource (host : Host) (os : List Nat) (off : Nat) (h a b mode packed sel : UInt8) (st : State)
    (family : h.toNat/16=7) (fit : StoreFrame.fits bs cs st) :
    ordinary host os off h [a,b,mode,packed,sel] st=
      (ReleaseMachine.source os.head? a {st with code:=[b,mode,packed,sel]}).bind fun x =>
        (ReleaseMachine.source os.head? b {x.2 with code:=[mode,packed,sel]}).bind fun y =>
          pathInput host os (h.toNat%16) mode packed sel x.1 y.1 {y.2 with code:=[]} := by
  have kind : (ReleaseMachine.family h).val=7 := family
  have op : execute host os off h=ReleaseMachine.path false Compute.path host os.head? (h.toNat%16) := by
    simp [execute,kind,CSource.BaseExec.wire,baseTarget,CSource.HashExec.wire]
  rw [ReleaseMachine.ordinary,op]
  exact readPair os a b [mode,packed,sel] st fit (pathTail host os (h.toNat%16)) _ (fun x y u => pathTail_eq host os _ x y mode packed sel u)

end RegScript.NanoBase.WalkHashOps

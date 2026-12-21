import RegScript.Nano.Path.Steps
import RegScript.ReleaseHashRounds

set_option maxRecDepth 8192
namespace RegScript.NanoBase.WalkHashOps
open OperandFrame VM CandidateProbe ControlBranch

/-- Optional leaf hashing uses height zero and the full unsigned index.
The same node row then holds the first child of the parent fold. -/
theorem leafHash (w : Layout width m) (f : Frame m) (pre idx xs : Bytes) (aw size : Nat)
    (pref : Prefix w f pre) (index : valueOf ((data w).inside indexRow) f=idx) (small : idx.length≤520)
    (value : valueOf ((data w).inside node) f=xs) (length : xs.length=size) (fit : size≤32) :
    let msg := pre++bigEndian 0 aw++bigEndian (unsigned idx) aw++xs
    ∃ g,eval (hash w size (pre.length+2*aw+2*size-size)
          (address pre.length idx.length aw 0 0 (rowByte node))) f=some g ∧
      valueOf ((data w).inside node) g=(Hash.sha256 msg).take size ∧
      ∀ j,(sha w).localPin j=none → ((data w).inside node).localPin j=none → g j=f j := by
  intro msg
  have wire := address_eq w f pre idx xs aw 0 0 pref index small (rowByte node) (rowInput w node f xs value (by omega))
  have count : msg.length=pre.length+2*aw+2*size-size := by simp [msg,bigEndian,length];omega
  have input : ∀ pos (ok : pos<msg.length) (j : Fin 8),
      (address pre.length idx.length aw 0 0 (rowByte node) pos j).read ((data w).get f)=msg[pos].toBitVec.getLsbD j.val :=
    by simpa only [Nat.shiftRight_zero,msg] using wire
  obtain ⟨g,ran,output,keep⟩ := hash_eq w size _ msg f fit input
  rw [count] at ran
  refine ⟨g,ran,?_,keep⟩
  have bound : ((Hash.sha256 msg).take size).length≤520 := by simp;omega
  rw [valueOf,output,BankProgram.decode_encode _ _ bound bound]

private theorem rootLength (ctx : Context) (auth : ctx.sha256=Hash.sha256) (pre : Bytes) (aw size : Nat)
    (fit : size≤32) (depth level index : Nat) (node root : Bytes) (st last : Machine)
    (length : node.length=size) (ran : pathLevels ctx pre aw size level index depth node st=some (root,last)) :
    root.length=size := by
  induction depth generalizing level index node st with
  | zero => cases ran;exact length
  | succ d ih =>
    simp only [pathLevels,bind,Option.bind_eq_some_iff] at ran
    obtain ⟨⟨sib,t⟩,_,value,made,rest⟩ := ran
    have eq : value.length=size := by
      simp only [hashN,auth,Hash.sha256_length,beq_self_eq_true,guard,if_true,bind,pure,Option.bind_some,Option.some.injEq] at made
      cases made
      simp [Nat.min_eq_left fit]
    exact ih _ _ _ t eq rest

/-- Match the mounted sibling walk to the complete release PATH call,
including the public root length and every pin outside hash scratch. -/
theorem foldRoot (p : WalkPayload.Ports n m bs cells) (w : Layout width m) (apart : before p.source w)
    (ctx : Context) (auth : ctx.sha256=Hash.sha256) (pre idx stream : Bytes) (aw size pos depth : Nat) (next : Plan m)
    (fit : size≤32) (small : idx.length≤520) (room : pre.length≤1024)
    (f : Frame m) (xs : Bytes) (bytes : UlebSelect.Encoded p.stream (p.source.get f) stream)
    (pref : Prefix w f pre) (index : valueOf ((data w).inside indexRow) f=idx)
    (value : valueOf ((data w).inside node) f=xs) (length : xs.length=size)
    (available : pos+depth*size≤stream.length) :
    let siblings := (stream.drop pos).take (depth*size)
    ∃ g root,(BaseMode.path ctx pre aw size 0 (unsigned idx) depth xs {stream:=siblings}).map Prod.fst=some root ∧
      eval (pathSteps p w pos pre.length idx.length aw size next depth 0) f=eval next g ∧
      valueOf ((data w).inside node) g=root ∧ root.length=size ∧ ∀ j,w.localPin j=none → g j=f j := by
  intro siblings
  have count : siblings.length=depth*size := by simp [siblings,Nat.min_eq_left (show depth*size≤stream.length-pos by omega)]
  let state : Machine := {stream:=siblings}
  obtain ⟨g,v,t,ran,walk,output,keep⟩ := pathSteps_eq p w apart ctx auth pre idx stream aw size pos next fit small room
    depth 0 f xs state bytes pref index value length (by simpa using available) (Nat.le_of_eq count.symm)
    (by simp [state,siblings,List.take_take])
  rw [Nat.shiftRight_zero] at ran
  refine ⟨g,v,?_,walk,output,rootLength ctx auth pre aw size fit depth 0 _ xs v state t length ran,keep⟩
  rw [BaseMode.path_eq]
  change (pathLevels ctx pre aw size 0 (unsigned idx) depth xs state).map Prod.fst=some v
  rw [ran];rfl

/-- The optional leaf digest and every sibling are taken from the live
frame. Only the hash workspace changes before the destination write. -/
theorem fullFold (p : WalkPayload.Ports n m bs cells) (w : Layout width m) (apart : before p.source w)
    (ctx : Context) (auth : ctx.sha256=Hash.sha256) (pre idx stream : Bytes) (aw size pos depth leaf : Nat) (next : Plan m)
    (fit : size≤32) (small : idx.length≤520) (room : pre.length≤1024)
    (f : Frame m) (xs : Bytes) (bytes : UlebSelect.Encoded p.stream (p.source.get f) stream)
    (pref : Prefix w f pre) (index : valueOf ((data w).inside indexRow) f=idx)
    (value : valueOf ((data w).inside node) f=xs) (length : xs.length=size)
    (available : pos+depth*size≤stream.length) :
    let msg := pre++bigEndian 0 aw++bigEndian (unsigned idx) aw++xs
    let siblings := (stream.drop pos).take (depth*size)
    let seed := if leaf=0 then some xs else hashN ctx size msg
    let begin_ := if leaf=0 then (Plan.action .skip) else
      hash w size (pre.length+2*aw+2*size-size) (address pre.length idx.length aw 0 0 (rowByte node))
    ∃ g root,(seed.bind (fun start =>
        (BaseMode.path ctx pre aw size 0 (unsigned idx) depth start {stream:=siblings}).map Prod.fst))=some root ∧
      eval (begin_.seq (pathSteps p w pos pre.length idx.length aw size next depth 0)) f=eval next g ∧
      valueOf ((data w).inside node) g=root ∧ root.length=size ∧ ∀ j,w.localPin j=none → g j=f j := by
  intro msg siblings seed begin_
  have fold := foldRoot p w apart ctx auth pre idx stream aw size pos depth next fit small room
  by_cases direct : leaf=0
  · obtain ⟨g,v,raw,ran,got,count,keep⟩ := fold f xs bytes pref index value length available
    refine ⟨g,v,?_,?_,got,count,keep⟩
    · simpa only [seed,if_pos direct,Option.bind_some] using raw
    · simpa only [begin_,if_pos direct,eval,run,Option.bind_some] using ran
  · obtain ⟨mid,ran,val,keep⟩ := leafHash w f pre idx xs aw size pref index small value length fit
    let hashed := (Hash.sha256 msg).take size
    have hashVal : hashN ctx size msg=some hashed := by simp [hashN,auth,guard,hashed]
    have length' : hashed.length=size := by simp [hashed,Nat.min_eq_left fit]
    have external (j) (outside : w.localPin j=none) : mid j=f j := by
      apply keep j
      · change (w.localPin j).bind _=none;rw [outside];rfl
      · change ((w.localPin j).bind _).bind _=none;rw [outside];rfl
    have tape : p.source.get mid=p.source.get f := funext fun j => external _ (apart j)
    have indexRow_ : ((data w).inside indexRow).get mid=((data w).inside indexRow).get f :=
      funext fun j => keep _ (dataBeforeSha w (indexRow.pin j)) (embedding_before (data w) indexRow node (before_symm _ _ nodeIndex) j)
    obtain ⟨g,v,model,steps,got,count,saved⟩ := fold mid hashed (tape ▸ bytes)
      (prefixKept w f mid pre pref room keep) ((congrArg (BankProgram.decodeRow 520) indexRow_).trans index)
      val length' available
    refine ⟨g,v,?_,?_,got,count,fun j outside => (saved j outside).trans (external j outside)⟩
    · simpa only [seed,if_neg direct,hashVal,Option.bind_some] using model
    · simp only [begin_,if_neg direct,eval,ran,Option.bind_some];exact steps

end RegScript.NanoBase.WalkHashOps

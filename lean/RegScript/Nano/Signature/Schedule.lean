import RegScript.Nano.Signature.StreamProof
import RegScript.Nano.Signature.Budget

namespace RegScript.NanoBase.SignatureStream
open ControlBranch CandidateProbe OperandFrame

private theorem stable (xs : Lanes n) (f g : Frame n)
    (same : ∀ b∈xs,∀ i j,b i=.pin j → g j=f j) : value g xs=value f xs := by
  apply List.map_congr_left
  intro b hb
  apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro j hj
  change (bits _).getLsbD j=(bits _).getLsbD j
  rw [bits_at _ ⟨j,hj⟩,bits_at _ ⟨j,hj⟩]
  cases h : b ⟨j,hj⟩ with
  | literal _ => rfl
  | pin p => exact same b hb ⟨j,hj⟩ p h

private def outside (w : Layout WalkSha.width n) (tmp : Fin 7 → Layout 256 n) (a b : Nat) (j : Fin n) :=
  w.localPin j=none ∧ ∀ i : Fin 7,a≤i.val → i.val<b → (tmp i).localPin j=none

private theorem freeBytes (a : Layout k n) (dst : Layout 256 n) (away : before dst a) : Free a (bytes dst) := by
  intro b mem i j eq
  obtain ⟨ix,rfl⟩ := List.mem_ofFn.mp mem
  cases eq
  exact away _

private theorem freePair (l : Layout k n) (xs ys : Lanes n) (left : Free l xs) (right : Free l ys) : Free l (xs++ys) := by
  intro b mem
  rcases List.mem_append.mp mem with a | a
  · exact left b a
  · exact right b a

private structure Summary (w : Layout WalkSha.width n) (tmp : Fin 7 → Layout 256 n) (input : α → Lanes n)
    (start : Nat) (v : Preimage.Plan α) (f : Frame n) (b : Built n) (g : Frame n) : Prop where
  made : prepare w tmp input start v=some b
  cursor : b.used=start+hashes v
  ran : eval b.steps f=some g
  content : value g b.message=SignatureTemplate.eval (fun k => value f (input k)) v
  workspace : Free w b.message
  slots : ∀ i : Fin 7,i.val<start ∨ b.used≤i.val → Free (tmp i) b.message
  keep : ∀ j,outside w tmp start b.used j → g j=f j

private theorem schedule (w : Layout WalkSha.width n) (tmp : Fin 7 → Layout 256 n) (input : α → Lanes n)
    (free : ∀ k,Free w (input k)) (saved : ∀ i k,Free (tmp i) (input k))
    (work : ∀ i,before w (tmp i)) (pair : ∀ i j,i≠j → before (tmp i) (tmp j))
    (start : Nat) (v : Preimage.Plan α) (f : Frame n) (limit : start+hashes v≤7) :
    ∃ b g,Summary w tmp input start v f b g := by
  induction v generalizing f start with
  | field k => exact ⟨_,f,rfl,rfl,rfl,rfl,free k,fun i _ => saved i k,fun _ _ => rfl⟩
  | literal xs =>
    let lanes : Lanes n := xs.map fun b i => .literal (b.toBitVec.getLsbD i.val)
    have constants {h : Nat} (l : Layout h n) : Free l lanes := by
      intro b mem i j eq
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp mem
      cases eq
    refine ⟨_,f,rfl,rfl,rfl,?_,constants _,fun i _ => constants _,fun _ _ => rfl⟩
    change value f lanes=xs
    unfold value lanes; rw [List.map_map]
    suffices h : ∀ b : UInt8,oct f (fun i => .literal (b.toBitVec.getLsbD i.val))=b by
      change xs.map (fun b => oct f (fun i => .literal (b.toBitVec.getLsbD i.val)))=xs
      rw [show (fun b : UInt8 => oct f (fun i => .literal (b.toBitVec.getLsbD i.val)))=id from funext h,List.map_id]
    intro b; apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro j hj
    exact bits_at _ ⟨j,hj⟩
  | append x y hx hy =>
    change start+(hashes x+hashes y)≤7 at limit
    obtain ⟨l,mid,L⟩ := hx start f (by omega)
    have next := L.cursor
    obtain ⟨r,g,R⟩ := hy l.used mid (by omega)
    have end_ := R.cursor
    have preserve (k : α) : value mid (input k)=value f (input k) := stable _ _ _ fun b mem i j eq =>
      L.keep j ⟨free k b mem i j eq,fun t _ _ => saved t k b mem i j eq⟩
    have left := stable l.message mid g fun b mem i j eq =>
      R.keep j ⟨L.workspace b mem i j eq,fun t low _ => L.slots t (Or.inr low) b mem i j eq⟩
    let b : Built n := ⟨l.steps.seq r.steps,l.message++r.message,r.used⟩
    refine ⟨b,g,?_,?_,?_,?_,freePair _ _ _ L.workspace R.workspace,?_,?_⟩
    · simp only [prepare,L.made,bind,Option.bind_some,R.made]; rfl
    · change r.used=start+(hashes x+hashes y); omega
    · change (eval l.steps f).bind (eval r.steps)=_; rw [L.ran,Option.bind_some,R.ran]
    · change (l.message++r.message).map (oct g)=_++_
      rw [List.map_append]
      change value g l.message++value g r.message=_
      rw [left,L.content,R.content,funext preserve]; rfl
    · intro i off
      change i.val<start ∨ r.used≤i.val at off
      exact freePair _ _ _ (L.slots i (by omega)) (R.slots i (by omega))
    · intro j ok
      change outside w tmp start r.used j at ok
      exact (R.keep j ⟨ok.1,fun i a b => ok.2 i (by omega) b⟩).trans (L.keep j ⟨ok.1,fun i a b => ok.2 i a (by omega)⟩)
  | hash x ih =>
    change start+(hashes x+1)≤7 at limit
    obtain ⟨inner,mid,L⟩ := ih start f (by omega)
    have end_ := L.cursor
    let idx : Fin 7 := ⟨inner.used,by omega⟩
    obtain ⟨g,H,V,K⟩ := digest_eq w inner.message (tmp idx) mid L.workspace (work idx)
    let b : Built n := ⟨inner.steps.seq (digest w inner.message (tmp idx)),bytes (tmp idx),inner.used+1⟩
    refine ⟨b,g,?_,?_,?_,?_,freeBytes _ _ (before_symm _ _ (work idx)),?_,?_⟩
    · have inside : inner.used<7 := idx.isLt
      simp only [prepare,L.made,bind,Option.bind_some,dif_pos inside]; rfl
    · change inner.used+1=start+(hashes x+1); omega
    · change (eval inner.steps f).bind (eval (digest w inner.message (tmp idx)))=_; rw [L.ran,Option.bind_some,H]
    · exact V.trans (congrArg Hash.sha256 L.content)
    · intro i away
      change i.val<start ∨ inner.used+1≤i.val at away
      exact freeBytes _ _ (pair idx i (by intro same; have eq := congrArg Fin.val same; change inner.used=i.val at eq; omega))
    · intro j ok
      change outside w tmp start (inner.used+1) j at ok
      exact (K j (ok.2 idx (by dsimp [idx]; omega) (by dsimp [idx]; omega)) ok.1).trans
        (L.keep j ⟨ok.1,fun i a b => ok.2 i a (by omega)⟩)

/-- The actual bounded-memory schedule, including each inner SHA, yields
precisely the template digest. No transaction-specific callback enters. -/
theorem plan_eq (w : Layout WalkSha.width n) (tmp : Fin 7 → Layout 256 n) (input : α → Lanes n)
    (free : ∀ k,Free w (input k)) (saved : ∀ i k,Free (tmp i) (input k))
    (work : ∀ i,before w (tmp i)) (pair : ∀ i j,i≠j → before (tmp i) (tmp j))
    (v : Preimage.Plan α) (bound : hashes v≤7) (out : Layout 256 n) (apart : before w out) (f : Frame n) :
    ∃ g,eval (plan w tmp input v out) f=some g ∧ value g (bytes out)=Hash.sha256 (SignatureTemplate.eval (fun k => value f (input k)) v) ∧
    ∀ j,out.localPin j=none → w.localPin j=none → (∀ i,(tmp i).localPin j=none) → g j=f j := by
  obtain ⟨b,mid,B⟩ := schedule w tmp input free saved work pair 0 v f (by omega)
  obtain ⟨g,H,V,K⟩ := digest_eq w b.message out mid B.workspace apart
  refine ⟨g,?_,V.trans (congrArg Hash.sha256 B.content),?_⟩
  · rw [plan,B.made]; change (eval b.steps f).bind _=_; rw [B.ran,Option.bind_some,H]
  · intro j ho hw ht; exact (K j ho hw).trans (B.keep j ⟨hw,fun i _ _ => ht i⟩)

end RegScript.NanoBase.SignatureStream

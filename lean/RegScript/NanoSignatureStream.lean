import RegScript.NanoWalkSha
import RegScript.NanoSignatureTemplate

namespace RegScript.NanoBase.SignatureStream
open ControlBranch SignatureTemplate

abbrev Lanes (n : Nat) := List (Fin 8 → Source n)

def all (n : Nat) : Layout n n where
  pin := id
  localPin := some
  read_pin _ := rfl
  pin_read _ _ h := (Option.some.inj h).symm

def bytes (p : Layout 256 n) : Lanes n := List.ofFn fun (i : Fin 32) (j : Fin 8) =>
  .pin (p.pin ⟨8*i.val+j.val,by have := i.isLt; have := j.isLt; omega⟩)

private def digest (w : Layout WalkSha.width n) (xs : Lanes n) (to : Layout 256 n) :=
  let wire := fun i j => (xs[i]?.map (fun p => p j)).getD (.literal false)
  (WalkSha.digest (all n) wire xs.length w).seq (.action (w.load to
    (fun i => WalkSha.digestPin (i.val/8) ⟨i.val%8,by omega⟩) (List.finRange 256)))

structure Built (n : Nat) where
  steps : Plan n
  message : Lanes n
  used : Nat

def prepare (w : Layout WalkSha.width n) (tmp : Fin 7 → Layout 256 n) (input : α → Lanes n)
    (start : Nat) : Preimage.Plan α → Option (Built n)
  | .field k => some ⟨.action .skip,input k,start⟩
  | .literal xs => some ⟨.action .skip,xs.map (fun b j => .literal (b.toBitVec.getLsbD j.val)),start⟩
  | .append x y => do
    let l ← prepare w tmp input start x
    let r ← prepare w tmp input l.used y
    return ⟨l.steps.seq r.steps,l.message++r.message,r.used⟩
  | .hash x => do
    let l ← prepare w tmp input start x
    if room : l.used<7 then
      let slot := tmp ⟨l.used,room⟩
      return ⟨l.steps.seq (digest w l.message slot),bytes slot,l.used+1⟩
    else none

/-- The seven intermediate digests live beside one reusable compression
circuit. Neither transaction length nor input count enlarges the heap. -/
def plan (w : Layout WalkSha.width n) (tmp : Fin 7 → Layout 256 n) (field : α → Lanes n)
    (v : Preimage.Plan α) (out : Layout 256 n) : Plan n :=
  match prepare w tmp field 0 v with
  | none => .action .reject
  | some p => p.steps.seq (digest w p.message out)

def hashes : Preimage.Plan α → Nat
  | .literal _ | .field _ => 0
  | .append p q => hashes p+hashes q
  | .hash p => hashes p+1

theorem prepare_fits (w : Layout WalkSha.width n) (tmp : Fin 7 → Layout 256 n) (input : α → Lanes n)
    (start : Nat) (v : Preimage.Plan α) (bound : start+hashes v≤7) :
    ∃ b,prepare w tmp input start v=some b ∧ b.used=start+hashes v := by
  induction v generalizing start with
  | literal _ | field _ => exact ⟨_,rfl,rfl⟩
  | append x y hx hy =>
    change start+(hashes x+hashes y)≤7 at bound
    obtain ⟨l,L,lv⟩ := hx start (by omega)
    obtain ⟨r,R,rv⟩ := hy l.used (by omega)
    simp only [prepare,L,bind,Option.bind_some,R,pure,Option.some.injEq]
    refine ⟨_,rfl,?_⟩; change r.used=start+(hashes x+hashes y); omega
  | hash x hx =>
    change start+(hashes x+1)≤7 at bound
    obtain ⟨l,L,lv⟩ := hx start (by omega)
    simp only [prepare,L,bind,Option.bind_some,dif_pos (show l.used<7 by omega),pure,Option.some.injEq]
    refine ⟨_,rfl,?_⟩; change l.used+1=start+(hashes x+1); omega

end RegScript.NanoBase.SignatureStream

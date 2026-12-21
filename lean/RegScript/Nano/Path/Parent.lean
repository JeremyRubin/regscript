import RegScript.Nano.Path.Message

namespace RegScript.NanoBase.WalkHashOps
open OperandFrame VM CandidateProbe ControlBranch

theorem parentHash_eq (w : Layout width m) (f : Frame m) (pre idx left right : Bytes) (n size level : Nat)
    (pref : Prefix w f pre) (index : valueOf ((data w).inside indexRow) f=idx) (indexBound : idx.length≤520)
    (lhs : valueOf ((data w).inside node) f=left) (rhs : valueOf ((data w).inside temp) f=right)
    (l : left.length=size) (r : right.length=size) (fit : size≤32) :
    let parent := unsigned idx >>> (level+1)
    let ordered := if (unsigned idx).testBit level then right++left else left++right
    let msg := pre++bigEndian (level+1) n++bigEndian parent n++ordered
    ∃ g,eval (parentHash w pre.length idx.length n size level) f=some g ∧
      ((data w).inside node).get g=BankProgram.encodeValue 520 ((Hash.sha256 msg).take size) ∧
      ∀ j,(sha w).localPin j=none → ((data w).inside node).localPin j=none → g j=f j := by
  intro parent ordered msg
  let side := (unsigned idx).testBit level
  let input := address pre.length idx.length n (level+1) (level+1) (children size side)
  have wire := address_eq w f pre idx ordered n (level+1) (level+1) pref index indexBound (children size side)
    (children_eq w f left right size side lhs rhs l r (by omega))
  have length : msg.length=pre.length+2*n+2*size := by cases b : (unsigned idx).testBit level <;> simp [msg,ordered,b,bigEndian,l,r] <;> omega
  have selected : eval (parentHash w pre.length idx.length n size level) f=eval (hash w size msg.length input) f := by
    rw [length,parentHash]
    have bit := indexBit_eq w f idx index indexBound level
    cases tag : indexBit idx.length level with
    | literal b => rw [tag] at bit;simp only [Source.read] at bit;rw [bit]
    | pin pin =>
      rw [tag] at bit
      change f ((data w).pin pin)=side at bit
      change (if f ((data w).pin pin) then eval _ f else eval _ f)=_
      rw [bit]
      cases eq : side <;> simp [input,eq]
  rw [selected]
  exact hash_eq w size input msg f fit wire

end RegScript.NanoBase.WalkHashOps

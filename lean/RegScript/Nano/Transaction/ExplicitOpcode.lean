import RegScript.Nano.Transaction.ExplicitValue

namespace RegScript.NanoBase.WalkTransaction
open ControlBranch CandidateProbe OperandFrame TransactionFields ReleaseMachine VM

private theorem readByte (p : BytePins m) (next : Nat → Plan m) (f : Frame m) :
    eval (.word p 255 next) f=eval (next (octet f p).toNat) f := by
  have b := (octet f p).toNat_lt
  change (if (octet f p).toNat≤255 then _ else none)=_
  rw [if_pos (by omega)];rfl

theorem explicit_gate {s : Shape} {ann : Option Nat} (p : WalkPayload.Ports n m bs cs) (w : Layout width m)
    (raw : Layout (total s*8) m) (leaf : Fin 32 → BytePins m) (annex : Fin (ann.getD 0) → BytePins m)
    (short : 8≤bs) (mainSize : Fin 32 → Fin m) (here : Nat → Layout 32 m → Plan m)
    (fallback : UInt8 → Nat → Nat → Plan m) (h : UInt8) (pc : Nat) (f : Frame m) (family : h.toNat/16=11)
    (tag : UInt8) (explicit_ : tag.toNat<254) (cmd : octet f (code p (pc+1))=0x1b) (sel : octet f (code p (pc+2))=tag) :
    eval (plan p w raw leaf annex short mainSize here fallback h pc 3) f =
      eval (WalkValue.source p.store (valueRow w) short p.fee tag.toNat (explicitValue w)) f := by
  rw [plan,if_neg (by omega),if_pos family,readByte,cmd]
  change eval (.word (code p (pc+2)) 255 _) f=_
  rw [readByte,sel,if_pos explicit_]
  rfl

theorem source_explicit (host : ReleaseMachine.Host) (ords : List Nat) (pc dst : Nat) (st : State)
    (tag : UInt8) (small : tag.toNat<254) (rest : Bytes) (head_ : st.code=0x1b::tag::rest) :
    sourcePolicy host ords pc dst st =
      (ReleaseMachine.source ords.head? tag {st with code:=rest}).bind (fun v =>
        if v.1.length≤4 then some ((),{v.2 with cache:=CSource.Sighash.select v.2.cache (unsigned v.1).toUInt32}) else none) := by
  have ordinary : ¬(tag=0xfe ∨ tag=0xff) := by rintro (rfl|rfl) <;> contradiction
  rw [sourcePolicy_eq]
  simp only [ReleaseMachine.policy,codeByte,head_,bind,StateT.bind,pure,Option.bind_some,if_true]
  simp only [selectSite,← CSource.Sighash.select_eq,effects,codeByte,bind,StateT.bind,pure,Option.bind_some,if_neg ordinary]
  apply congrArg _;funext v
  cases v with
  | mk xs t =>
    by_cases short : xs.length≤4
    · rw [if_pos short]
      simp only [guard,short,if_true]
      rfl
    · rw [if_neg short]
      simp only [guard,short,if_false];rfl

end RegScript.NanoBase.WalkTransaction

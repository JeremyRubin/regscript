import RegScript.Nano.Arithmetic.Sources
import RegScript.Nano.Program.FramedPolicy
import RegScript.Nano.Operand.Product

namespace RegScript.NanoBase.OperandFrame.ProductALU
open ReleaseMachine

/-- An inline selector borrows its value. The product charge covers
every read, including ordinal reads from a bank. -/
theorem free (p : Inputs n cells) (i : Nat) (f : Frame n) (q : Transfer n)
    (hit : (selector p i).eval f = some q) : q.2 = 0 := by
  simp only [selector,bankSource,bankSlot] at hit
  repeat' first | contradiction | (cases hit; rfl) | simp only [Route.eval] at hit | split at hit

def readAt (p : Inputs n cells) (f : Frame n) (sel : UInt8) : Option UInt64 := do
  let q ← (selector p sel.toNat).eval f
  ReleaseWords.numeric sel (rowValue f q.1)

theorem readAt_eq (p : Inputs n cells) (f : Frame n) (st : State) (ord : Option Nat)
    (ok : Holds p f st ord) (sel : UInt8) (rest : Bytes) :
    ReleaseWords.readNumber (effects ord) {st with code:=sel::rest} =
      (readAt p f sel).map fun x => (x,{st with code:=rest}) := by
  have still : Holds p f {st with code:=rest} ord := ok.sameStore rfl rfl
  simp only [ReleaseWords.readNumber,effects,codeByte,pure,bind,StateT.bind,Option.bind_some,
    ← selector_eq _ _ _ _ still,readAt]
  cases selected : (selector p sel.toNat).eval f with
  | none => rfl
  | some q =>
    have paid : charged f {st with code:=rest} q =
        some (rowValue f q.1,{st with code:=rest}) := by simp [charged,free p _ f q selected,debit]
    simp only [Option.bind_some,paid]
    cases ReleaseWords.numeric sel (rowValue f q.1) <;> rfl

def publish (lo hi : Nat) (st : State) (packet : Bytes × Option Bytes) : Option State := do
  let some upper := packet.2 | none
  FramedPolicy.finish ((do
    ReleaseMachine.write hi upper
    ReleaseMachine.write lo packet.1 : Op Unit) st)

def execute (accumulate : Bool) (lo hi : Nat) (st : State)
    (read : Fin 4 → Option UInt64) : Option State := do
  guard (hi < 16)
  let (_,paid) ← debit (if accumulate then 2 else 1) {st with code:=[]}
  let packet ← result accumulate read
  publish lo hi paid packet

def selectors (a b c d : UInt8) (i : Fin 4) : UInt8 :=
  match i.val with
  | 0 => a | 1 => b | 2 => c | _ => d

theorem mulSource (p : Inputs n cells) (f : Frame n) (st : State) (host : Host)
    (os : List Nat) (pc : Nat) (h k a b : UInt8) (ok : Holds p f st os.head?)
    (header : h.toNat/16=11) (op : 176 ≤ k.toNat ∧ k.toNat ≤ 191) :
    ordinary host os pc h [k,a,b] st =
      execute false (h.toNat%16) (k.toNat%16) st (readAt p f ∘ selectors a b 0 0) := by
  have other : ReleaseSliceFields.policyForm k = none := by
    unfold ReleaseSliceFields.policyForm
    split <;> first | rfl | contradiction
  have selected : ReleaseProduct.handles k = true := by simp [ReleaseProduct.handles,op]
  have ne : k ≠ 12 := by intro eq; subst k; contradiction
  rw [FramedPolicy.product _ _ _ _ _ _ _ header other selected]
  have room : k.toNat%16 < 16 := Nat.mod_lt _ (by decide)
  simp only [ReleaseProduct.execute,ne,if_false,bind,StateT.bind,pure,StateT.pure,Option.bind_some,
    execute,guard,room,if_true,Bool.false_eq_true]
  by_cases enough : 1 ≤ st.remaining
  · have kept : Holds p f {st with remaining:=st.remaining-1} os.head? := ok.sameStore rfl rfl
    simp only [effects,debit,enough,if_true,Option.bind_some]
    simp only [result,Function.comp_apply,show selectors a b 0 0 0=a from rfl,show selectors a b 0 0 1=b from rfl]
    erw [readAt_eq p f _ _ kept a [b]]
    cases readAt p f a with
    | none => rfl
    | some x =>
      simp only [Option.map_some,Option.bind_some]
      erw [readAt_eq p f _ _ kept b []]
      cases readAt p f b <;> rfl
  · simp [effects,debit,enough,FramedPolicy.finish]

theorem mulAddSource (p : Inputs n cells) (f : Frame n) (st : State) (host : Host)
    (os : List Nat) (pc : Nat) (h hi a b c d : UInt8) (ok : Holds p f st os.head?)
    (header : h.toNat/16=11) :
    ordinary host os pc h [12,hi,a,b,c,d] st =
      execute true (h.toNat%16) hi.toNat st (readAt p f ∘ selectors a b c d) := by
  rw [FramedPolicy.product _ _ _ _ _ _ _ header rfl rfl]
  simp only [ReleaseProduct.execute,if_true,bind,StateT.bind,pure,StateT.pure,
    effects,codeByte,Option.bind_some,execute,guard,UInt8.lt_iff_toNat_lt,UInt8.reduceToNat]
  by_cases room : hi.toNat < 16
  · simp only [room,if_true,pure,StateT.pure,Option.bind_some]
    by_cases enough : 2 ≤ st.remaining
    · have kept : Holds p f {st with remaining:=st.remaining-2} os.head? := ok.sameStore rfl rfl
      simp only [debit,enough,if_true,Option.bind_some,result,Function.comp_apply,
        show selectors a b c d 0=a from rfl,show selectors a b c d 1=b from rfl,
        show selectors a b c d 2=c from rfl,show selectors a b c d 3=d from rfl]
      erw [readAt_eq p f _ _ kept a [b,c,d]]
      cases readAt p f a with
      | none => rfl
      | some x =>
        simp only [Option.map_some,Option.bind_some]
        erw [readAt_eq p f _ _ kept b [c,d]]
        cases readAt p f b with
        | none => rfl
        | some y =>
          simp only [Option.map_some,Option.bind_some]
          erw [readAt_eq p f _ _ kept c [d]]
          cases readAt p f c with
          | none => rfl
          | some z =>
            simp only [Option.map_some,Option.bind_some]
            erw [readAt_eq p f _ _ kept d []]
            cases readAt p f d <;> rfl
    · simp [debit,enough,FramedPolicy.finish]
  · simp only [room,if_false]; rfl

end RegScript.NanoBase.OperandFrame.ProductALU

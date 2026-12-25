import ExecProductRead

/-! The four reads share a descriptor and selector. Only the
  cursor and these slots change, leaving the high destination at
  frame offset 15 intact through all the reads. -/
namespace RegScript.RV64.SailProof.ProductOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier CSource.Charge

variable {domain : Nat → Prop} {s : Cpu} {v w t : Registers} {m a : RAM}
  {text : List Nat} {pc product fuel site byte source p len : Nat}
  {sel kind : UInt8} {bs : Bytes} {arg : Operand} {x : Option Bytes}

def Updates (v : Registers) (a m : RAM) :=
  ∀ k, (k < base v+16 ∨ base v+40 ≤ k) → (k < v 11+16 ∨ v 11+24 ≤ k) → a k = m k

theorem Updates.trans {z : RAM} (h : Updates v z a) (old : Updates v a m) : Updates v z m :=
  fun k away cursor => (h k away cursor).trans (old k away cursor)

theorem Updates.scratch (h : Updates v a m) (top : base v+96 = v 2) : Scratch v a m :=
  fun k area cursor => h k (by omega) cursor

theorem Updates.high {d : Nat} (h : Updates v a m) (top : base v+96 = v 2)
    (above : v 2 ≤ v 11) (old : readLE m 1 (base v+15) = d) :
    readLE a 1 (base v+15) = d :=
  (read_same _ _ (fun k lo hi => h k (by omega) (by omega))).trans old

def Resolve (text : List Nat) (domain : Nat → Prop) (s : Cpu) (v : Registers)
    (pc site source : Nat) (m : RAM) (sel : UInt8) (x : Option Bytes) :=
  ∀ {a t n}, Updates v a m → Call domain v t pc site sel a →
    Link.AtPC text domain s n source t a → SourceOp.Reads text domain s t (site+10) a x

def Loaded (text : List Nat) (domain : Nat → Prop) (s : Cpu) (v w : Registers)
    (pc site p len : Nat) (m : RAM) (bs : Bytes) (sel : UInt8) (x : Option Bytes) :=
  ∃ a, Updates v a m ∧
    match x with
    | none => PolicyOp.Answer text domain s v pc a false
    | some xs => ∃ n u i,
      Context domain v u pc a ∧ u 19 = w 19 ∧ u 20 = w 20 ∧ u 21 = w 21 ∧
      OperandReader (v 11) p len a bs ∧ readLE a 1 (base v+39) = sel.toNat ∧
      Span domain v a i xs ∧ Link.AtPC text domain s n (site+11) u a

theorem ReadCode.fetch (code : ReadCode (loadLinked text 0) product site byte source)
    (layout : Layout (loadLinked text 0) product) (leaf : Link.Leaf text byte rsByteBytes)
    (hit : Link.AtPC text domain s fuel site w a) (active : Context domain v w pc a)
    (room : v 10+360 ≤ 2^64) (above : v 2 ≤ v 11)
    (header : Mapped domain 24 (v 11)) (wire : Mapped domain len p)
    (apart : p+len ≤ base v ∨ v 2 ≤ p) (input : OperandReader (v 11) p len a (sel::bs))
    (writes : Updates v a m) (resolve : Resolve text domain s v pc site source m sel x) :
    Loaded text domain s v w pc site p len m bs sel x := by
  let z := taggedRAM v len sel bs a
  have top := active.stack.top
  have read : Updates v z m := by
    intro k area cursor
    unfold z taggedRAM OperandReader.advance
    rw [store_outside _ _ _ _ _ (by omega), store_outside _ _ _ _ _ cursor]
    exact writes k area cursor
  obtain ⟨u, held, k₁, l₁, h₁, tail, tag, next⟩ :=
    code.tag leaf hit active above header wire apart input
  obtain ⟨t, call, k₂, l₂, h₂, start⟩ := code.invoke leaf.toImage next held room tag
  have value := resolve read call start
  cases x with
  | none =>
    obtain ⟨_, r, keep, zero, back⟩ := value
    have test := code.status r
    rw [if_pos zero] at test
    exact ⟨z, read, (call.active.toFrame.keep keep (fun _ _ _ => rfl)).abort layout leaf.toImage
      (back.then_tail leaf.toImage (by decide) test)⟩
  | some xs =>
    obtain ⟨i, ⟨n, r, keep, one, back⟩, bytes, _⟩ := value
    have test := code.status r
    rw [one, if_neg (by decide)] at test
    have same (k : Nat) (away : k < base v+16 ∨ base v+32 ≤ k) :
        SourceOp.output t i xs.length z k = z k :=
      SourceOp.output.keep (by rw [call.out]; exact away)
    have := bytes.room
    have fields := SourceOp.output.fields (v := t) (m := z)
      (show i < 2^64 by omega) (show xs.length < 2^64 by omega)
    rw [call.out] at fields
    exact ⟨_, fun k area pos => (same k (by omega)).trans (read k area pos), n+1, r, i,
      call.active.keep keep (fun k lo _ => same k (by omega)),
      (keep 19 rfl).trans (k₂.trans k₁), (keep 20 rfl).trans (l₂.trans l₁),
      (keep 21 rfl).trans (h₂.trans h₁), tail.keep (fun k live => same k (by omega)),
      (read_same _ _ (fun k lo hi => same k (by omega))).trans tag,
      ⟨fields.1, fields.2, bytes⟩, back.then_tail leaf.toImage (by decide) test⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ProductOp

import ExecExtensionNested

/-! A helper can read multiple numbers using the same logical bank and
register view. Only its stack and the reader cursor change between calls. -/
namespace RegScript.RV64.SailProof.ExtensionOp

noncomputable section

open Verifier

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {domain : Nat → Prop} {v w t u : Registers} {m a z : RAM} {s : Cpu}
  {text : List Nat} {pc p len fuel start byte source word size : Nat}
  {sel : UInt8} {bs xs : Bytes} {value : Option Bytes}


variable {lo hi machine reader : Nat} {values : UInt8 → Option Bytes}

def Unchanged (lo hi reader : Nat) (a m : RAM) :=
  ∀ i, (i < lo ∨ hi ≤ i) → (i < reader+16 ∨ reader+24 ≤ i) → a i = m i

theorem Unchanged.refl : Unchanged lo hi reader m m := fun _ _ _ => rfl

theorem Unchanged.trans (first : Unchanged lo hi reader a m)
    (next : Unchanged lo hi reader z a) : Unchanged lo hi reader z m :=
  fun i away cur => (next i away cur).trans (first i away cur)

structure Input (domain : Nat → Prop) (lo hi machine reader p len : Nat) : Prop where
  machineRoom : machine+352 ≤ 2^64
  header : Mapped domain 24 reader
  program : Mapped domain len p
  above : hi ≤ reader
  separate : p+len ≤ lo ∨ hi ≤ p

theorem Input.keep (h : Input domain lo hi machine reader p len)
    (operand : OperandReader reader p len m bs)
    (same : ∀ i, (i < lo ∨ hi ≤ i) → a i = m i) : OperandReader reader p len a bs := by
  have := h.above
  have := h.separate
  exact operand.keep fun i inside => same i (by omega)

def number (values : UInt8 → Option Bytes) (b : UInt8) :=
  (values b).bind (ReleaseWords.numeric b)

structure Words (text : List Nat) (domain : Nat → Prop) (word byte source : Nat)
    (lo hi machine reader : Nat) (m : RAM) (values : UInt8 → Option Bytes) : Prop where
  code : Word.Code (loadLinked text 0) word byte source
  leaf : Link.Leaf text byte rsByteBytes
  back : address (word+17) < 2^64
  read : ∀ {s : Cpu} {w : Registers} {a : RAM} {fuel : Nat} {sel : UInt8},
    Unchanged lo hi reader a m → w 10 = machine → lo ≤ w 12 → w 12+16 ≤ hi →
    SourceOp.Args w (word+17) sel →
    Link.AtPC text domain s fuel source w a → SourceOp.Reads text domain s w (word+17) a (values sel)

theorem Words.run (words : Words text domain word byte source lo hi machine reader m values)
    (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel word w a)
    (h : Input domain lo hi machine reader p len) (same : Unchanged lo hi reader a m)
    (input : OperandReader reader p len a (sel::bs)) (link : w 1 = address pc)
    (arg : w 10 = machine) (rd : w 11 = reader)
    (low : lo+48 ≤ w 2) (high : w 2 ≤ w 12) (out : w 12+8 ≤ hi)
    (mapped : Mapped domain 48 (Word.base w)) (target : Mapped domain 8 (w 12)) :
    ∃ n t z, Preserved w t ∧ t 10 = (number values sel).isSome.toNat ∧
      Link.AtPC text domain s n pc t z ∧ OperandReader reader p len z bs ∧
      (∀ x, number values sel = some x → readLE z 8 (w 12) = x.toNat) ∧
      Unchanged lo hi reader z m ∧
      ∀ k, (k < Word.base w ∨ w 2 ≤ k) → (k < reader+16 ∨ reader+24 ≤ k) →
        (k < w 12 ∨ w 12+8 ≤ k) → z k = a k := by
  have := h.above
  have := h.separate
  have base : Word.base w+48 = w 2 := Nat.sub_add_cancel (by omega)
  have entry : Word.Input domain w pc p len a sel bs :=
    ⟨link,by omega,mapped,by rw [arg]; exact h.machineRoom,by rw [rd]; exact h.header,
      h.program,by rw [rd]; exact input,target,high,by omega,by omega⟩
  have resolve : Word.Resolve text domain w a word source sel (values sel) := by
    intro cpu t z fuel scratch mac dst abi call
    exact words.read (same.trans (fun i away cur => scratch i (by omega) (by rw [rd]; exact cur)))
      (mac.trans arg) (by omega) (by omega) abi call
  obtain ⟨n,t,z,held,ok,done,current,result,keep⟩ :=
    words.code.run image words.leaf hit words.back entry resolve
  rw [rd] at current keep
  exact ⟨n,t,z,held,ok,done,current,result,
    same.trans (fun i away cur => keep i (by omega) cur (.inr (by omega))),
    fun i a b c => keep i a b (.inr c)⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ExtensionOp

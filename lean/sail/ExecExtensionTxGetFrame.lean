import ExecExtensionSites
import BatchInvokeGuard

namespace RegScript.RV64.SailProof.ExtensionOp.TxGet

noncomputable section

open Verifier

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {domain : Nat → Prop} {v w t u : Registers} {m a z : RAM} {s : Cpu}
  {text : List Nat} {pc p len fuel start byte source word size : Nat}
  {sel : UInt8} {bs xs : Bytes} {value : Option Bytes}

variable {tx : Link.Transaction} {table pcNext fail index src dst data : Nat}
  {post : Cpu → Prop}

open WalkBatch

variable {writer : Nat} {values : UInt8 → Option Bytes}

/-- TXGET uses the enclosing extension frame. Its word reader spills
48 bytes below SP. The returned span occupies the last sixteen bytes
of the scratch area, starting at SP + 1240. -/
abbrev Scope (v : Registers) (a m : RAM) := Unchanged (v 2-48) (v 2+1256) (v 18) a m
abbrev Reader (domain : Nat → Prop) (v : Registers) (p len : Nat) :=
  Input domain (v 2-48) (v 2+1256) (v 8) (v 18) p len

structure Scratch (domain : Nat → Prop) (v : Registers) : Prop where
  room : 48 ≤ v 2
  mapped : Mapped domain 1304 (v 2-48)

theorem Scratch.range (h : Scratch domain v) {i n : Nat}
    (lo : v 2-48 ≤ i) (hi : i+n ≤ v 2+1256) : Mapped domain n i := by
  have := h.room
  exact fun j a b => h.mapped j (by omega) (by omega)

structure Live (domain : Nat → Prop) (v w : Registers) (p len : Nat) (m a : RAM)
    (bs : Bytes) : Prop where
  stack : Scratch domain v
  held : Restores v w
  data : OperandReader (v 18) p len a bs
  same : Scope v a m
  above : v 2+1256 ≤ v 18

theorem Live.fits (h : Live domain v w p len m a bs) : v 2+1256 < 2^64 := by
  have := h.data.room
  have := h.above
  omega

theorem Live.sp (h : Live domain v w p len m a bs) : w 2 = v 2 := h.held 2 (by decide) rfl
theorem Live.machine (h : Live domain v w p len m a bs) : w 8 = v 8 := h.held 8 (by decide) rfl
theorem Live.destination (h : Live domain v w p len m a bs) : w 9 = v 9 := h.held 9 (by decide) rfl
theorem Live.field (h : Live domain v w p len m a bs) : w 20 = v 20 := h.held 20 (by decide) rfl

theorem Live.keep (h : Live domain v w p len m a bs) (regs : Restores w t)
    (scratch : ∀ i, (i < v 2-48 ∨ v 2+1256 ≤ i) → z i = a i)
    (input : Reader domain v p len) : Live domain v t p len m z bs :=
  ⟨h.stack, fun i ne q => (regs i ne q).trans (h.held i ne q), input.keep h.data scratch,
    fun i away cur => (scratch i away).trans (h.same i away cur), h.above⟩

theorem Live.after (h : Live domain v w p len m a bs) (regs : Preserved w t) :
    Live domain v t p len m a bs :=
  { h with held := fun i ne q => (regs i q).trans (h.held i ne q) }

structure Write (text : List Nat) (domain : Nat → Prop) (s : Cpu) (v u : Registers)
    (start writer : Nat) (m : RAM) (data : Nat) (bs : Bytes) : Prop where
  held : Restores v u
  link : u 1 = address (start+111)
  machine : u 10 = v 8
  destination : u 11 = v 9
  ptr : u 12 = data
  length : u 13 = bs.length
  span : SourceOp.Borrow domain m data bs
  hit : ∃ n, Link.AtPC text domain s n writer u m

def Prepared (text : List Nat) (domain : Nat → Prop) (v : Registers)
    (p len start writer data : Nat) (m : RAM) (bs : Bytes) :
    Option Bytes → Cpu → Prop
  | none, s => ∃ t z, Scope v z m ∧ OperandReader (v 18) p len z bs ∧ Restores v t ∧
      t 10 = 0 ∧ ∃ n, Link.AtPC text domain s n (start+530) t z
  | some xs, s => ∃ t z, Scope v z m ∧ OperandReader (v 18) p len z bs ∧
      Write text domain s v t start writer z data xs

theorem Live.failure (h : Live domain v w p len m a bs)
    (hit : Link.AtPC text domain s fuel (start+530) w a) (zero : w 10 = 0) :
    Prepared text domain v p len start writer data m bs none s :=
  ⟨w,a,h.same,h.data,h.held,zero,_,hit⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ExtensionOp.TxGet

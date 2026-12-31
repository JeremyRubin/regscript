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

variable {tx : Link.Transaction} {table pcNext fail machine field index src dst data : Nat}
  {post : Cpu → Prop} {work : CSource.Charge.Work}

open WalkBatch CSource.Charge

variable {writer : Nat} {values : UInt8 → Option Bytes}


abbrev base (v : Registers) := Nested.base v 64
abbrev Scope (v : Registers) (a m : RAM) := Unchanged (v 2-112) (v 2) (v 11) a m
abbrev Reader (domain : Nat → Prop) (v : Registers) (p len : Nat) :=
  Input domain (v 2-112) (v 2) (v 10) (v 11) p len

structure Live (domain : Nat → Prop) (v w : Registers) (pc p len : Nat) (m a : RAM)
    (bs : Bytes) : Prop extends Nested.Frame domain v w 64 pc a where
  data : OperandReader (v 11) p len a bs
  same : Scope v a m
  above : v 2 ≤ v 11
  machine : w 9 = v 10
  destination : w 8 = v 12
  field : w 18 = v 13

theorem Live.fits (h : Live domain v w pc p len m a bs) : v 2 < 2^64 := by
  have := h.data.room
  have := h.above
  omega

theorem Live.keep (h : Live domain v w pc p len m a bs) (regs : Restores w t)
    (scratch : ∀ i, (i < base v ∨ base v+32 ≤ i) → z i = a i)
    (input : Reader domain v p len) : Live domain v t pc p len m z bs := by
  have top : base v+64 = v 2 := h.stack.top
  have := h.stack.room
  exact ⟨h.toFrame.keep regs (fun i lo hi => scratch i (by omega)),
    input.keep h.data (fun i away => scratch i (by omega)),
    fun i away cur => (scratch i (by omega)).trans (h.same i away cur),
    h.above,(regs 9 (by decide) rfl).trans h.machine,
    (regs 8 (by decide) rfl).trans h.destination,(regs 18 (by decide) rfl).trans h.field⟩

theorem Live.after (h : Live domain v w pc p len m a bs) (held : Preserved w t) :
    Live domain v t pc p len m a bs :=
  ⟨h.toFrame.keep (fun i _ q => held i q) (fun _ _ _ => rfl), h.data, h.same,h.above,
    (held 9 rfl).trans h.machine,(held 8 rfl).trans h.destination,(held 18 rfl).trans h.field⟩

structure Write (text : List Nat) (domain : Nat → Prop) (s : Cpu) (v u : Registers)
    (pc start writer : Nat) (m : RAM) (data : Nat) (bs : Bytes) : Prop
    extends Nested.Frame domain v u 64 pc m where
  top : v 2 < 2^64
  link : u 1 = address (start+48)
  machine : u 10 = v 10
  destination : u 11 = v 12
  ptr : u 12 = data
  length : u 13 = bs.length
  span : SourceOp.Borrow domain m data bs
  hit : ∃ n, Link.AtPC text domain s n writer u m

theorem Write.finish {ok : Bool} {cpu : Cpu}
    (write : Write text domain s v u pc start writer m data bs)
    (code : Code (loadLinked text 0) start word writer) (image : Link.Image text)
    (result : Batch.CallResult text domain cpu u (start+48) z ok)
    (same : ∀ i, u 2 ≤ i → i < v 2 → z i = m i) :
    Batch.CallResult text domain cpu v pc z ok := by
  obtain ⟨_,t,held,bit,done⟩ := result
  have top := write.stack.top
  have frame := write.toFrame.keep (a := z) (fun i _ q => held i q)
    (fun i lo hi => same i (by rw [write.sp]; omega) hi)
  obtain ⟨x,kept,status,back⟩ := frame.finish (start := start+48) code.pop image done write.top
  exact ⟨_,x,kept,status.trans bit,back⟩

def Prepared (text : List Nat) (domain : Nat → Prop) (v : Registers)
    (pc p len start writer data : Nat) (m : RAM) (work : Work) (bs : Bytes) :
    Option Bytes → Cpu → Prop
  | none, s => ∃ z, Scope v z m ∧ OperandReader (v 11) p len z bs ∧ Batch.CallResult text domain s v pc z false
  | some xs, s =>
    ∃ t z, Scope v z (receipt v m (bodyCost work (VM.units xs.length))) ∧
      OperandReader (v 11) p len z bs ∧ Write text domain s v t pc start writer z data xs

theorem Code.failure (code : Code (loadLinked text 0) start word writer)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+48) w a)
    (h : Live domain v w pc p len m a bs) (zero : w 10 = 0) :
    Prepared text domain v pc p len start writer data m work bs none s := by
  obtain ⟨x,kept,status,back⟩ := h.toFrame.finish (start := start+48) code.pop image hit h.fits
  exact ⟨a,h.same,h.data,_,x,kept,status.trans zero,back⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ExtensionOp.TxGet

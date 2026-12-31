import ExecExtensionTable
import ExecExtensionLoadPathCode

/-! Both transaction sites load the opaque user pointer and the exact
index from the caller's stack. Only the actual JALR is a service step. -/
namespace RegScript.RV64.SailProof.ExtensionOp.Callback

noncomputable section

open Verifier

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {domain : Nat → Prop} {v w t u : Registers} {m a z : RAM} {s : Cpu}
  {text : List Nat} {pc p len fuel start byte source word size : Nat}
  {sel : UInt8} {bs xs : Bytes} {value : Option Bytes}

variable {tx : Link.Transaction} {table pcNext fail machine field index src dst data : Nat}
  {post : Cpu → Prop} {work : CSource.Charge.Work}


structure Site where
  pc : Nat
  fail : Nat
  input : Nat
  output : Nat

def argument (w : Registers) (user index field out pc : Nat) :=
  put (put (put (put (put w 10 user) 12 index) 13 out) 11 field) 1 (address pc)

def callSegment (code : List Insn) (site : Site) (w : Registers) (field : Nat) :=
  runSegment code rv 5 site.pc w =
    .read 8 (rv.plus (w 10) 0) fun user =>
    .read 8 (rv.plus (w 2) site.input) fun index =>
      dispatch code.length (jalrTarget (w 14) 0)
        (argument w user index field (rv.plus (w 2) site.output) (site.pc+5)) (runSegment code rv 0)

def responseSegment (code : List Insn) (site : Site) :=
  ∀ w, runSegment code rv 3 (site.pc+5) w =
    let t := put (put w 11 (rv.plus (w 10) 0)) 10 (rv.plus 0 0)
    if t 11 = 0 then .tail (address site.fail) t else .tail (address (site.pc+8)) t

def Resume (domain : Nat → Prop) (text : List Nat) (s : Cpu) (site : Site)
    (w : Registers) (a : RAM) (data : Nat) (value : Option Bytes) :=
  ∃ t, Restores w t ∧ t 10 = 0 ∧ Link.AtPC text domain s 3
    (if value.isSome then site.pc+8 else site.fail) t a ∧
    ∀ bs, value = some bs → Returned domain a (w 2+site.output) data bs

variable {site : Site} {lo hi : Nat}

theorem invoke (image : Link.Image text) (hit : Link.AtPC text domain s fuel site.pc w m)
    (call : callSegment (loadLinked text 0) site w field)
    (present : responseSegment (loadLinked text 0) site)
    (h : Table text domain tx machine table m) (pointer : w 10 = table)
    (target : w 14 = address tx.target) (top : w 2+site.input < 2^64)
    (mapped : Mapped domain 8 (w 2+site.input)) (input : readLE m 8 (w 2+site.input) = index)
    (low : lo ≤ w 2+site.output) (high : w 2+site.output+16 ≤ hi) (limit : hi ≤ 2^64)
    (output : Mapped domain 16 (w 2+site.output))
    (available : Storage domain machine lo hi data m (tx.value field index))
    (next : ∀ cpu, Resume domain text cpu site w
      (response tx field index data (w 2+site.output) m) data (tx.value field index) →
      Link.ThroughMemory text domain post cpu) :
    Link.ThroughTransaction text domain tx post s := by
  obtain ⟨_,base,_,context,_,fits⟩ := h.addresses
  let out := w 2+site.output
  let t := argument w tx.user index field out (site.pc+5)
  have launch : Link.AtPC text domain s (fuel+5) tx.target t m := by
    apply hit.then_segment image (by decide)
    unfold callSegment at call
    rw [call,pointer,base,show rv.plus (w 2) site.input = w 2+site.input from Nat.mod_eq_of_lt top,
      show rv.plus (w 2) site.output = out from Nat.mod_eq_of_lt (by omega), target,
      target_aligned fits (by unfold address origin; omega)]
    refine Link.Reaches.load context h.user <| Link.Reaches.load mapped input ?_
    rw [dispatch_zero]
    exact Link.Reaches.tail _ _ _ _
  have args : tx.Call domain t m (site.pc+5) field index out data := by
    refine ⟨rfl,rfl,rfl,rfl,rfl,by unfold out; omega,output,?_⟩
    intro bs eq
    have got := (available.returned low high eq).value
    unfold response at got
    rw [eq] at got
    exact got
  refine .call launch args ?_
  intro back u ready mem saved status
  let z := response tx field index data out m
  let v := put (put u 11 (rv.plus (u 10) 0)) 10 (rv.plus 0 0)
  have held : Restores w v := by
    have regs : Preserved u v := (Preserved.put_reg u 11 (rv.plus (u 10) 0) rfl).trans
      (.put_reg _ 10 (rv.plus 0 0) rfl)
    intro i ne quiet
    have fixed : Preserved w (put (put (put (put w 10 tx.user) 12 index) 13 out) 11 field) :=
      (((Preserved.put_reg w 10 tx.user rfl).trans (.put_reg _ 12 index rfl)).trans
        (.put_reg _ 13 out rfl)).trans (.put_reg _ 11 field rfl)
    exact (regs i quiet).trans ((saved i ne quiet).trans ((if_neg ne).trans (fixed i quiet)))
  refine next back ⟨v,held,rfl,?_,fun bs eq => available.returned low high eq⟩
  apply image.segment (by decide) ready mem
  rw [present u]
  dsimp only
  have test : v 11 = 0 ↔ (tx.value field index).isSome = false := by
    change rv.plus (u 10) 0 = 0 ↔ _
    rw [status]
    cases (tx.value field index).isSome <;> decide
  change Link.Reaches _ (if v 11 = 0 then _ else _) _ _
  by_cases ok : (tx.value field index).isSome = true
  · rw [if_pos ok,if_neg (by rw [test,ok]; decide)]
    exact Link.Reaches.tail _ _ _ _
  rw [if_neg ok,if_pos (test.mpr (Bool.eq_false_iff.mpr ok))]
  exact Link.Reaches.tail _ _ _ _

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ExtensionOp.Callback

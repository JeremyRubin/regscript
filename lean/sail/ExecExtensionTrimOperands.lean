import ExecExtensionTrimChecks

namespace RegScript.RV64.SailProof.ExtensionOp.Trim

noncomputable section

open Verifier

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {domain : Nat → Prop} {v w t u : Registers} {m a z : RAM} {s : Cpu}
  {text : List Nat} {pc p len fuel start byte source word size : Nat}
  {sel : UInt8} {bs xs : Bytes} {value : Option Bytes}

variable {rowPtr first cap count front back pool banks id : Nat} {values : UInt8 → Option Bytes}


variable {link slot : Nat} {last : UInt8}

abbrev ReadyWords (text : List Nat) (domain : Nat → Prop) (word byte source : Nat)
    (v : Registers) (m : RAM) (values : UInt8 → Option Bytes) :=
  Words text domain word byte source (v 2-96) (v 2) (v 10) (v 11) m values

abbrev Reader (domain : Nat → Prop) (v : Registers) (p len : Nat) :=
  Input domain (v 2-96) (v 2) (v 10) (v 11) p len

theorem State.call (h : State domain v w pc p len m a (sel::bs))
    (image : Link.Image text) (words : ReadyWords text domain word byte source v m values)
    (input : Reader domain v p len) (hit : Link.AtPC text domain s fuel word w a)
    (ra : w 1 = address link) (machine : w 10 = v 10) (reader : w 11 = v 11)
    (out : w 12 = Nested.base v 48+slot) (inside : slot ≤ 8) :
    ∃ n t z, Preserved w t ∧ t 10 = (number values sel).isSome.toNat ∧
      Link.AtPC text domain s n link t z ∧ State domain v t pc p len m z bs ∧
      (∀ x, number values sel = some x → readLE z 8 (Nested.base v 48+slot) = x.toNat) ∧
      ∀ k, Nested.base v 48 ≤ k → k < v 2 → (k < w 12 ∨ w 12+8 ≤ k) → z k = a k := by
  have := h.stack.room
  have := h.stack.top
  have := h.sp
  have := h.header
  obtain ⟨n,t,z,held,status,done,current,written,same,other⟩ := words.run image hit input h.same
    h.data ra machine reader (by omega) (by omega) (by omega)
    (h.stack.range (by unfold Word.base; omega) (by unfold Word.base; omega))
    (h.stack.range (by omega) (by omega))
  rw [out] at written
  exact ⟨n,t,z,held,status,done,⟨h.toFrame.keep (fun i _ q => held i q)
    (fun k lo hi => other k (by omega) (by omega) (by omega)), current, same, h.header⟩,
    written,fun k lo hi away => other k (by omega) (by omega) away⟩

def operands (values : UInt8 → Option Bytes) (sel last : UInt8) (first cap count : Nat) := do
  let f ← number values sel
  let b ← number values last
  checked first cap count f.toNat b.toNat

theorem Code.readBack (code : Code (loadLinked text 0) start word)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+27) w a)
    (h : State domain v w pc p len m a (last::bs))
    (bank : Bank domain v rowPtr first cap count m) (apart : rowPtr+24 ≤ p ∨ p+len ≤ rowPtr)
    (words : ReadyWords text domain word byte source v m values) (input : Reader domain v p len)
    (target : w 18 = rowPtr) (machine : w 9 = v 10) (reader : w 8 = v 11)
    (f : readLE a 8 (Nested.base v 48+8) = front) :
    Result text domain s v pc p len rowPtr m bs
      ((number values last).bind fun b => checked first cap count front b.toNat) := by
  have setup := hit.then_tail image (by decide) (code.back rv w)
  have entry := setup.then_tail image (by decide) (Replay.direct_call code.secondCall _)
  let u := put (second rv w) 1 (address (start+32))
  have live : State domain v u pc p len m a (last::bs) := by
    have frame : Nested.Frame domain v u 48 pc a := by
      unfold u second
      iterate 4 refine Nested.Frame.put ?_ _ _ (by decide)
      exact h.toFrame
    exact ⟨frame,h.data,h.same,h.header⟩
  have mac : u 10 = v 10 := (Nat.mod_eq_of_lt (hit.fits 9 (by decide))).trans machine
  have rd : u 11 = v 11 := (Nat.mod_eq_of_lt (hit.fits 8 (by decide))).trans reader
  have out : u 12 = Nested.base v 48+0 := (Nat.mod_eq_of_lt (hit.fits 2 (by decide))).trans h.sp
  obtain ⟨_,t,z,held,status,done,current,written,other⟩ := live.call image words input entry
    (link := start+32) rfl mac rd out (by decide)
  have step := code.secondOK t
  rw [status] at step
  cases value : number values last with
  | none =>
    rw [value, if_pos (by simp)] at step
    exact code.failure image (done.then_tail image (by decide) step) current (status.trans (by rw [value]; rfl))
  | some x =>
    rw [value, if_neg (by simp)] at step
    have := h.stack.top
    have before : readLE z 8 (Nested.base v 48+8) = front :=
      (read_same _ _ (fun k lo hi => other k (by omega) (by omega) (by omega))).trans f
    exact code.limits image (done.then_tail image (by decide) step) current bank apart
      ((held 18 rfl).trans target) before (written x value)

theorem Code.both (code : Code (loadLinked text 0) start word)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+21) w a)
    (h : State domain v w pc p len m a (sel::last::bs))
    (bank : Bank domain v rowPtr first cap count m) (apart : rowPtr+24 ≤ p ∨ p+len ≤ rowPtr)
    (words : ReadyWords text domain word byte source v m values) (input : Reader domain v p len)
    (target : w 18 = rowPtr) (machine : w 10 = v 10) (reader : w 11 = v 11) :
    Result text domain s v pc p len rowPtr m bs (operands values sel last first cap count) := by
  have setup := hit.then_tail image (by decide) (code.front rv w)
  have entry := setup.then_tail image (by decide) (Replay.direct_call code.firstCall _)
  let u := put (args rv w) 1 (address (start+26))
  have live : State domain v u pc p len m a (sel::last::bs) := by
    have frame : Nested.Frame domain v u 48 pc a := by
      unfold u args
      iterate 4 refine Nested.Frame.put ?_ _ _ (by decide)
      exact h.toFrame
    exact ⟨frame,h.data,h.same,h.header⟩
  have mac : u 9 = v 10 := (Nat.mod_eq_of_lt (hit.fits 10 (by decide))).trans machine
  have rd : u 8 = v 11 := (Nat.mod_eq_of_lt (hit.fits 11 (by decide))).trans reader
  have out : u 12 = Nested.base v 48+8 := by
    have := h.stack.top
    have := h.fits
    change rv.plus (w 2) 8 = _
    rw [h.sp]
    exact Nat.mod_eq_of_lt (by omega)
  obtain ⟨_,t,_,held,status,done,current,written,_⟩ := live.call image words input entry
    (link := start+26) rfl machine reader out (by decide)
  have step := code.firstOK t
  rw [status] at step
  unfold operands
  cases value : number values sel with
  | none =>
    rw [value, if_pos (by simp)] at step
    exact code.failure image (done.then_tail image (by decide) step) current (status.trans (by rw [value]; rfl))
  | some x =>
    rw [value, if_neg (by simp)] at step
    exact code.readBack image (done.then_tail image (by decide) step) current bank apart words input
      ((held 18 rfl).trans target) ((held 9 rfl).trans mac) ((held 8 rfl).trans rd) (written x value)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ExtensionOp.Trim

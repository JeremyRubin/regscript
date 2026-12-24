import PolicyDataCharge

/-! Run MOVE through the policy dispatch and rs_operand. A successful
  read updates the cursor and writes exactly the two span words. -/
namespace RegScript.RV64.SailProof.PolicyOp.Move

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier WalkBatch CSource.Charge

variable {domain : Nat → Prop} {v w t : Registers} {s : Cpu} {m a : RAM}
  {text bytes : List Nat} {pc policy fuel source operand writer cell p len : Nat}
  {sel : UInt8} {bs : List UInt8} {work : Work}

structure Read (domain : Nat → Prop) (v t : Registers) (pc policy : Nat)
    (sel : UInt8) (m : RAM) : Prop extends Active domain v t pc m where
  args : SourceOp.Args t (policy+378) sel
  target : t 10 = v 10
  out : t 12 = base v+16

theorem Code.fetch (code : Code (loadLinked text 0) policy operand writer)
    (reader : SourceOp.OperandCode (loadLinked text 0) operand source)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (policy+373) w m)
    (active : Active domain v w pc m) (room : v 10+360 ≤ 2^64) (above : v 2 ≤ v 11)
    (header : Mapped domain 24 (v 11)) (wire : Mapped domain len p)
    (input : OperandReader (v 11) p len m (sel::bs)) :
    let a := OperandReader.advance (v 11) len (sel::bs) 1 m
    ∃ t, Read domain v t pc policy sel a ∧
      Link.AtPC text domain s (fuel+5+3+5+2) source t a := by
  have setup := code.setup rv w
  rw [Replay.direct_call code.call] at setup
  let args := put (verifyArgs rv w) 1 (address (policy+378))
  have start : Link.AtPC text domain s (fuel+5) operand args m :=
    hit.then_tail image (by decide) setup
  have := active.stack.top
  have := active.stack.fits 2
  have out : args 12 = base v+16 := by
    change rv.plus (w 2) 16 = _
    rw [active.sp]
    exact Nat.mod_eq_of_lt (by omega)
  have machine : args 10 = v 10 := by
    change rv.plus (w 8) 0 = _
    rw [active.machine]
    exact Nat.mod_eq_of_lt (active.stack.fits 10)
  have rd : args 11 = v 11 := by
    change rv.plus (w 19) 0 = _
    rw [active.reader]
    exact Nat.mod_eq_of_lt (active.stack.fits 11)
  have frame : Frame domain v args pc m := by
    unfold args verifyArgs
    iterate 4 refine Frame.put ?_ _ _ (by decide)
    exact active.toFrame
  obtain ⟨t, kept, current, selector, dest, next⟩ := reader.enter image start
    (by rw [rd]; exact header) wire (sel := sel) (bs := bs) (by rw [rd]; exact input)
  rw [rd] at next
  have ptr := current.trans machine
  have span := dest.trans out
  refine ⟨t, ⟨⟨frame.keep kept ?_, (kept 8 rfl).trans active.machine,
    (kept 9 rfl).trans active.dest, (kept 18 rfl).trans active.kind,
    (kept 19 rfl).trans active.reader⟩, ⟨kept 1 rfl, code.room, selector,
    by rw [ptr]; exact room, by omega⟩, ptr, span⟩, next⟩
  exact fun k lo hi => store_outside _ _ _ _ _ (by omega)

def spanRAM (v : Registers) (m : RAM) (p len : Nat) :=
  storeLE (storeLE m 8 (base v+16) p) 8 (base v+24) len

def AtSpan (text : List Nat) (domain : Nat → Prop) (s : Cpu) (v : Registers)
    (pc policy writer : Nat) (m : RAM) (work : Work) (p : Nat) (xs : List UInt8) :=
  let a := spanRAM v m p xs.length
  if work.remaining.toNat < VM.units xs.length then Answer text domain s v pc a false
  else
    let z := receipt v a (bodyCost work (VM.units xs.length))
    ∃ n t, Write domain v t pc policy z p xs ∧ Link.AtPC text domain s n writer t z

theorem Read.found {xs : List UInt8}
    (call : Read domain v t pc policy sel m)
    (code : Code (loadLinked text 0) policy operand writer)
    (layout : Layout (loadLinked text 0) policy) (image : Link.Image text)
    (data : VerifyMachine domain v m work)
    (read : SourceOp.Back text domain s t (policy+378) 1 (SourceOp.output t p xs.length m))
    (bytes : SourceOp.Borrow domain (SourceOp.output t p xs.length m) p xs)
    (clear : SourceOp.MeterClear (t 10) p xs.length) :
    AtSpan text domain s v pc policy writer m work p xs := by
  obtain ⟨_, w, kept, one, hit⟩ := read
  let a := SourceOp.output t p xs.length m
  have same (i : Nat) (away : i < base v+16 ∨ base v+32 ≤ i) : a i = m i :=
    SourceOp.output.keep (by rw [call.out]; omega)
  have status := code.status w
  rw [one, if_neg (by decide)] at status
  have ready := (hit.then_tail image (by decide) status).then_tail image (by decide) (code.next w)
  have := bytes.room
  have := call.stack.top
  have := data.above
  have held : Frame domain v w pc a :=
    call.toFrame.keep kept (fun i lo hi => same i (by omega))
  have fields := SourceOp.output.fields (v := t) (m := m)
    (show p < 2^64 by omega) (show xs.length < 2^64 by omega)
  rw [call.out] at fields
  rw [call.target] at clear
  have amount := price bytes data.room clear
  have machine := (kept 8 rfl).trans call.machine
  have data' : VerifyMachine domain v a work := data.keep (fun i lo hi => same i (by omega))
  have next := code.balance image ready held machine data' fields.2 amount
  let r := priced rv w xs.length work.remaining.toNat
  have current : Frame domain v r pc a := by
    unfold r priced
    iterate 4 refine Frame.put ?_ _ _ (by decide)
    exact held
  unfold AtSpan
  dsimp only
  rw [show spanRAM v m p xs.length = a by unfold a SourceOp.output; rw [call.out]; rfl]
  split
  · rename_i short
    rw [if_pos short] at next
    exact code.abort layout image next current
  rename_i enough
  rw [if_neg enough] at next
  have debit := code.pay image next current machine data' fields.1 rfl amount
    (Nat.le_of_not_gt enough)
  let z := receipt v a (bodyCost work (VM.units xs.length))
  have charged : Frame domain v (paid rv r work.spent.toNat p) pc z := by
    unfold paid
    iterate 4 refine Frame.put ?_ _ _ (by decide)
    exact current.keep (.refl _) (fun i lo hi => receipt_outside _ _ _ _ (by omega))
  have live : SourceOp.Borrow domain z p xs :=
    bytes.keep (fun i lo hi => receipt_outside _ _ _ _ (by unfold SourceOp.MeterClear at clear; omega))
  exact ⟨_, code.transfer image debit charged machine ((kept 9 rfl).trans call.dest)
    rfl rfl live⟩

def Result (text : List Nat) (domain : Nat → Prop) (s : Cpu) (v : Registers)
    (pc policy writer : Nat) (m : RAM) (work : Work) : Option (List UInt8) → Prop
  | none => Answer text domain s v pc m false
  | some xs => ∃ p, AtSpan text domain s v pc policy writer m work p xs

theorem Read.finish {value : Option (List UInt8)}
    (call : Read domain v t pc policy sel m)
    (code : Code (loadLinked text 0) policy operand writer)
    (layout : Layout (loadLinked text 0) policy) (image : Link.Image text)
    (data : VerifyMachine domain v m work)
    (read : SourceOp.Reads text domain s t (policy+378) m value) :
    Result text domain s v pc policy writer m work value := by
  cases value with
  | none =>
    obtain ⟨_, w, kept, zero, hit⟩ := read
    have status := code.status w
    rw [if_pos zero] at status
    exact code.abort layout image (hit.then_tail image (by decide) status)
      (call.toFrame.keep kept (fun _ _ _ => rfl))
  | some xs =>
    obtain ⟨p, back, bytes, clear⟩ := read
    exact ⟨p, call.found code layout image data back bytes clear⟩

theorem Handler.enter {addr : Nat}
    (code : Handler text bytes addr policy operand source writer) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel policy v m)
    (stack : Stack domain v pc) (kind : v 12 = 21)
    (data : VerifyMachine domain v m work)
    (header : Mapped domain 24 (v 11)) (above : v 2 ≤ v 11) (below : v 11+24 ≤ v 10)
    (wire : Mapped domain len p) (input : OperandReader (v 11) p len m (sel::bs))
    (apart : p+len ≤ base v ∨ v 2 ≤ p)
    (rom : Link.Rodata domain addr bytes m) (safe : addr+bytes.length ≤ base v ∨ v 2 ≤ addr) :
    let a := verifyRAM v len (sel::bs) m
    ∃ n t, Read domain v t pc policy sel a ∧ Link.AtPC text domain s n source t a ∧
      VerifyMachine domain v a work := by
  have table := code.target (m := saved v m) (domain := domain)
    ⟨rom.mapped, fun j hj => (saved.keep stack.room (by omega)).trans (rom.bytes j hj)⟩
  obtain ⟨_, active, first⟩ := code.entry.run image hit stack kind table
  have held : OperandReader (v 11) p len (saved v m) (sel::bs) :=
    input.keep (fun k h => saved.keep stack.room (by omega))
  obtain ⟨_, call, next⟩ := code.handler.fetch code.reader image first active data.room
    above header wire held
  exact ⟨_, _, call, next, data.keep (fun k lo _ => verifyRAM.keep stack (by omega) (by omega))⟩

theorem Handler.run {value : Option (List UInt8)} {addr : Nat}
    (code : Handler text bytes addr policy operand source writer) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel policy v m)
    (stack : Stack domain v pc) (kind : v 12 = 21)
    (data : VerifyMachine domain v m work)
    (header : Mapped domain 24 (v 11)) (above : v 2 ≤ v 11) (below : v 11+24 ≤ v 10)
    (wire : Mapped domain len p) (input : OperandReader (v 11) p len m (sel::bs))
    (apart : p+len ≤ base v ∨ v 2 ≤ p)
    (rom : Link.Rodata domain addr bytes m) (safe : addr+bytes.length ≤ base v ∨ v 2 ≤ addr)
    (resolve : ∀ {t n}, Read domain v t pc policy sel (verifyRAM v len (sel::bs) m) →
      Link.AtPC text domain s n source t (verifyRAM v len (sel::bs) m) →
      SourceOp.Reads text domain s t (policy+378) (verifyRAM v len (sel::bs) m) value) :
    Result text domain s v pc policy writer (verifyRAM v len (sel::bs) m) work value := by
  obtain ⟨_, t, call, next, fields⟩ := code.enter image hit stack kind data header above below
    wire input apart rom safe
  exact call.finish code.handler code.entry.toLayout image fields (resolve call next)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.Move

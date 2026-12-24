import WalkHeaderMemory

/-! Reject malformed and unaffordable headers through the real
  epilogue. Funded headers hand the remaining wire to bank setup. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Preflight

open Native.Scan CSource.ReleaseScan

open CSource.Charge

variable {domain : Nat → Prop} {v w t u caller : Registers} {s : Cpu} {m a z : RAM}
  {text bytes : List Nat} {origin len site fuel pc addr workspace n : Nat}
  {hdr : Compute.Header} {xs : ReleaseDirectory.Wire} {program : List UInt8}
  {work next : Work}

def admitHeader (program : List UInt8) (work : Work) :
    Option (Compute.Header × ReleaseDirectory.Wire × Work) := do
  let (hdr,xs) ← Compute.readHeader (program.map UInt8.toFin)
  let (ok,next) ← debit (headerCost hdr) work
  guard ok
  return (hdr,xs,next)

structure AtBanks (domain : Nat → Prop) (v w caller : Registers) (pc : Nat) (m : RAM)
    (program : List UInt8) (origin addr : Nat) (bytes : List Nat) (workspace : Nat)
    (hdr : Compute.Header) (xs : ReleaseDirectory.Wire) : Prop where
  args : TableArgs domain v w
  bounds : FieldBounds domain v origin program.length
  pointer : Cell domain v m 8 (v 10) workspace
  room : workspace+2046 < 2^64
  data : BankState domain v m program origin addr bytes hdr.routines
  cursors : readLE m 4 (v 2+9736) = 0
  high : v 2+22576 ≤ v 10
  clear : readLE m 1 (v 2+9720) = 0
  noTable : readLE m 8 (v 2+9744) = 0
  length : w 9 = program.length
  banks : w 10 = hdr.banks
  count : w 18 = hdr.routines
  limit : hdr.banks ≤ 64
  small : hdr.routines ≤ 255
  input : FieldReader v m origin program.length xs
  frame : DequeFrame domain v w caller pc m
  read : Compute.readHeader (program.map UInt8.toFin) = some (hdr,xs)

def HeaderStage (text : List Nat) (domain : Nat → Prop) (s : Cpu) (v caller : Registers)
    (pc : Nat) (m : RAM) (site : Nat) (program : List UInt8) (origin addr : Nat)
    (bytes : List Nat) (workspace : Nat) (parsed : Option (Compute.Header × ReleaseDirectory.Wire × Work)) :=
  match parsed with
  | none => Outcome text domain s v caller pc m site program origin addr bytes (.inl false)
  | some (hdr,xs,next) =>
    ∃ steps t a, Link.AtPC text domain s steps (if hdr.banks = 0 then site-164 else site-286) t a ∧
      LocalWrites v a (receipt v m next) ∧
      AtBanks domain v t caller pc a program origin addr bytes workspace hdr xs

theorem DirectoryCode.invalid (code : DirectoryCode text site addr bytes)
    (hit : Link.AtPC text domain s fuel (site+135) w m)
    (frame : DequeFrame domain v w caller pc m) :
    Outcome text domain s v caller pc m site program origin addr bytes (.inl false) := by
  have step := hit.then_tail code.field.image (by decide) (code.loop.reject rv w)
  have saved := ((FieldSaved.refl w).write 10 (rv.plus 0 0) (by decide)).frame frame
  obtain ⟨_, abi, value, done⟩ := code.exit.finish code.field.image step saved
  exact ⟨_, _, _, fun _ _ => rfl, done, abi, value⟩

theorem HeaderCode.admit (header : HeaderCode text site)
    (charge : HeaderDebit (loadLinked text 0) site) (code : DirectoryCode text site addr bytes)
    (args : TableArgs domain v w) (bounds : FieldBounds domain v origin program.length)
    (input : FieldReader v m origin program.length (program.map UInt8.toFin))
    (hit : Link.AtPC text domain s fuel (site-329) w m)
    (data : HeaderMemory domain v m program origin addr bytes work workspace)
    (frame : DequeFrame domain v w caller pc m) (lenReg : w 9 = program.length) :
    HeaderStage text domain s v caller pc m site program origin addr bytes workspace
      (admitHeader program work) := by
  obtain ⟨_, _, _, step, kept, writes, result⟩ := header.decode args bounds input hit
  have saved := writes.frame (kept.frame frame)
  unfold admitHeader
  cases read : Compute.readHeader (program.map UInt8.toFin) with
  | none =>
    rw [read] at step
    exact (code.invalid (program := program) (origin := origin) step saved).prior writes.localOnly
  | some pair =>
    obtain ⟨hdr,xs⟩ := pair
    rw [read] at step
    obtain ⟨banks, count, limit, small, _, rest⟩ := result hdr xs read
    have current := kept.args args step
    obtain ⟨_, _, same, paid⟩ := charge.run header.image current bounds step (data.balance writes)
      banks count (by unfold headerCost; omega)
    have stable := FieldSaved.ofRestores same
    simp only [Option.bind_eq_bind, Option.bind_some]
    rcases paid with ⟨fail, stop⟩ | ⟨next, ok, value, done⟩
    · rw [fail]
      exact (code.invalid (program := program) (origin := origin) stop (stable.frame saved)).prior writes.localOnly
    rw [ok]
    obtain ⟨state, pointer, empty, clear, noTable⟩ := data.banks bounds writes small next
    exact ⟨_, _, _, done, paidRAM.localOnly writes, stable.args current done, bounds,
      pointer, data.room, state, empty, data.high, clear, noTable,
      ((kept.trans stable) 9 rfl (by decide)).trans lenReg, value,
      (same 18 (by decide) rfl).trans count, limit, small, paidRAM.input data bounds rest,
      paidRAM.frame data.high (stable.frame saved), read⟩

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch

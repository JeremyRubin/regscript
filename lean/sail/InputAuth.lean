import InputDecision
import Link.Host

/-! The declared pooled path calls the verifier's authentication hook with
  three spans passed by value. The callback reports a Boolean and preserves
  the verifier's mapped bytes. It may clobber all caller-saved registers. -/
namespace RegScript.RV64.SailProof.Input

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

structure AuthData (domain : Nat → Prop) (base : Nat) (w : Registers) (m : RAM)
    (callback user wire bytes : Nat) : Prop where
  physical : w 29 ≤ 4000000
  program : readLE m 8 (base+432) = wire
  length : readLE m 8 (base+440) = bytes
  verifier : Mapped domain 8 (w 11)
  apart : w 11+8 ≤ base ∨ base+56 ≤ w 11
  context : readLE m 8 (w 11) = user
  slot : readLE m 8 (w 11+24) = w 28
  target : w 28 = address callback

structure AuthInput (domain : Nat → Prop) (base : Nat) (w : Registers) (m : RAM)
    (callback user wire bytes : Nat) (ticks : UInt32) : Prop
    extends AuthData domain base w m callback user wire bytes where
  pool : w 15 ≠ 0
  mapped : Mapped domain 4 (w 15)
  safe : w 15+4 ≤ base ∨ base+56 ≤ w 15
  balance : readLE m 4 (w 15) = ticks.toNat

def authSpills (m : RAM) (base : Nat) (w : Registers) : RAM :=
  let a := storeLE m 8 (base+48) (w 10)
  let a := storeLE a 8 (base+16) (w 16)
  let a := storeLE a 8 (base+40) (w 15)
  storeLE a 8 (base+32) (w 12)

def countRAM (m : RAM) (base : Nat) (w : Registers) : RAM :=
  storeLE (authSpills m base w) 8 base (w 29)

def contextRAM (m : RAM) (base : Nat) (w : Registers) : RAM :=
  storeLE (countRAM m base w) 8 (base+8) (w 11)

def authRAM (m : RAM) (base : Nat) (w : Registers) : RAM :=
  storeLE (contextRAM m base w) 8 (base+24) (readLE m 8 (base+440))

def AuthWrites (base : Nat) (a m : RAM) : Prop :=
  ∀ k, (k < base ∨ base+56 ≤ k) → a k = m k

structure SavedArgs (a : RAM) (base : Nat) (w : Registers) (wire bytes : Nat) : Prop where
  physical : readLE a 8 base = w 29
  output : readLE a 8 (base+16) = w 16
  pool : readLE a 8 (base+40) = w 15
  workspace : readLE a 8 (base+48) = w 10
  verifier : readLE a 8 (base+8) = w 11
  items : readLE a 8 (base+32) = w 12
  savedLength : readLE a 8 (base+24) = bytes
  program : readLE a 8 (base+432) = wire
  length : readLE a 8 (base+440) = bytes

structure AuthFields (a : RAM) (base : Nat) (w : Registers) (wire bytes : Nat)
    (ticks : UInt32) : Prop extends SavedArgs a base w wire bytes where
  balance : readLE a 4 (w 15) = ticks.toNat

structure AuthRequest (w t : Registers) (start user wire bytes : Nat) : Prop where
  link : t 1 = address (start+140)
  context : t 10 = user
  program : t 11 = wire
  length : t 12 = bytes
  control : t 13 = w 5
  controlLen : t 14 = w 14
  annex : t 15 = w 7
  annexLen : t 16 = w 6

structure AuthReturn (domain : Nat → Prop) (base start : Nat) (caller : Registers)
    (a : RAM) (wire : Nat) (ok : Bool) (back : Cpu) (t : Registers) : Prop where
  ready : Ready back t (ptr (start+140))
  ram : Covers back a domain
  fixed : Fixed base caller t
  arg : t 8 = wire
  verdict : t 10 = ok.toNat

def ThroughAuth (text : List Nat) (domain : Nat → Prop) (s : Cpu) (a : RAM) (w : Registers)
    (start callback user wire bytes : Nat) (post : Bool → Cpu → Prop) : Prop :=
  ∃ fuel t, Link.AtPC text domain s fuel callback t a ∧ AuthRequest w t start user wire bytes ∧
    ∀ (ok : Bool) back u, Ready back u (ptr (start+140)) → Covers back a domain →
      Restores t u → u 10 = ok.toNat → post ok back

variable {text : List Nat} {domain : Nat → Prop} {s : Cpu} {m a : RAM}
  {w t caller : Registers} {pc base start fuel callback user wire bytes : Nat} {ticks : UInt32}
variable {post : Bool → Cpu → Prop}

theorem ThroughAuth.realize (run : ThroughAuth text domain s a w start callback user wire bytes post)
    (ok : Bool) : ∃ back, post ok back := by
  obtain ⟨_, _, reached, request, resume⟩ := run
  obtain ⟨back, u, ready, ram, kept, value⟩ :=
    reached.hostReturn a (p := ok.toNat) (by cases ok <;> decide)
  rw [request.link] at ready
  exact ⟨back, resume ok back u ready ram kept value⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Input

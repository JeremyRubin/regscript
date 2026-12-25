import Link.Epilogue
import Link.Spills

/-! The resident workspace path of rs_workspace_finish. With no overflow
  table and no external provider, only the stored error determines success. -/
namespace RegScript.RV64.SailProof.Input

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {text : List Nat} {domain : Nat → Prop} {s : Cpu} {m a : RAM}
  {w u caller : Registers} {pc base start fuel out : Nat} {ok : Bool}

def spills : List (Nat × Nat) := [(1,40),(8,32),(9,24),(18,16),(19,8)]

def workspaceRegs (op : Alu) (w : Registers) (sp : Nat) :=
  put (put (put w 2 sp) 8 (op.plus (w 10) 0)) 9 (op.plus (w 10) 2047)

structure WorkspaceCode (code : List Insn) (start : Nat) : Prop where
  enter : ∀ op w, runSegment code op 10 start w =
    let sp := op.plus (w 2) (2^64-48)
    let t := workspaceRegs op w sp
    Spill.save op w sp (.read 8 (op.plus (t 9) 2025) fun p =>
      if p = 0 then .tail (address (start+28)) (put t 10 p)
      else .tail (address (start+10)) (put t 10 p)) spills
  provider : ∀ op w, runSegment code op 2 (start+28) w =
    .read 8 (op.plus (w 8) 0) fun p =>
      if p = 0 then .tail (address (start+33)) (put w 10 p)
      else .tail (address (start+30)) (put w 10 p)
  status : ∀ op w, runSegment code op 2 (start+33) w =
    .read 4 (op.plus (w 9) 2001) fun error =>
      .tail (address (start+35))
        (put (put w 10 (op.signed 32 error)) 10 (op.ltU (op.signed 32 error) 1))
  pop : Link.Epilogue code (start+35) 48 spills

def saved (base : Nat) (w : Registers) (m : RAM) :=
  applyStores (Spill.saves w (base-48) spills) m

theorem inside : ∀ x ∈ spills, x.2+8 ≤ 48 := by decide

theorem saved.keep {k : Nat} (away : k < base-48 ∨ base ≤ k) (room : 48 ≤ base) :
    saved base w m k = m k := by
  apply Spill.untouched_byte
  intro x mem
  have := inside x mem
  omega

structure Resident (domain : Nat → Prop) (base p : Nat) (m : RAM) : Prop where
  space : 48 ≤ base
  frame : Mapped domain 48 (base-48)
  fits : p+4080 ≤ 2^64
  away : p+4080 ≤ base-48 ∨ base ≤ p
  mapped : Mapped domain 4080 p
  overflow : readLE m 8 (p+4072) = 0
  external : readLE m 8 p = 0

def workspaceOK (m : RAM) (p : Nat) := decide (readLE m 4 (p+4048) = 0)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Input

import Link.Epilogue
import Link.Spills

/-! The resident workspace path of rs_workspace_finish. With no external
  provider, only the stored error determines success. -/
namespace RegScript.RV64.SailProof.Input

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {text : List Nat} {domain : Nat → Prop} {s : Cpu} {m a : RAM}
  {w u caller : Registers} {pc base start fuel out : Nat} {ok : Bool}

def spills : List (Nat × Nat) := [(1,8),(8,0)]

def workspaceRegs (op : Alu) (w : Registers) (sp : Nat) :=
  put (put w 2 sp) 8 (op.plus (w 10) 0)

structure WorkspaceCode (code : List Insn) (start : Nat) : Prop where
  enter : ∀ op w, runSegment code op 6 start w =
    let sp := op.plus (w 2) (2^64-16)
    let t := workspaceRegs op w sp
    Spill.save op w sp (.read 8 (op.plus (w 10) 0) fun p =>
      if p = 0 then .tail (address (start+9)) (put t 10 p)
      else .tail (address (start+6)) (put t 10 p)) spills
  status : ∀ op w, runSegment code op 3 (start+9) w =
    let p := op.plus (w 8) 2047
    .read 4 (op.plus p 1021) fun error =>
      .tail (address (start+12))
        (put (put (put w 10 p) 10 (op.signed 32 error)) 10 (op.ltU (op.signed 32 error) 1))
  pop : Link.Epilogue code (start+12) 16 spills

def saved (base : Nat) (w : Registers) (m : RAM) :=
  applyStores (Spill.saves w (base-16) spills) m

theorem inside : ∀ x ∈ spills, x.2+8 ≤ 16 := by decide

theorem saved.keep {k : Nat} (away : k < base-16 ∨ base ≤ k) (room : 16 ≤ base) :
    saved base w m k = m k := by
  apply Spill.untouched_byte
  intro x mem
  have := inside x mem
  omega

structure Resident (domain : Nat → Prop) (base p : Nat) (m : RAM) : Prop where
  space : 16 ≤ base
  frame : Mapped domain 16 (base-16)
  fits : p+3080 ≤ 2^64
  away : p+3080 ≤ base-16 ∨ base ≤ p
  mapped : Mapped domain 3080 p
  external : readLE m 8 p = 0

def workspaceOK (m : RAM) (p : Nat) := decide (readLE m 4 (p+3068) = 0)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Input

import InputReturn

/-! After authentication, verify_input clears the machine and initializes
  its workspace, stream, program and receipt. Describe the fields used on
  the pooled path immediately before charging for the program. -/
namespace RegScript.RV64.SailProof.Input

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def SetupWrites (base : Nat) (a m : RAM) : Prop :=
  ∀ k, (k < base+80 ∨ base+432 ≤ k) → a k = m k

structure SetupFields (m : RAM) (base p wire len bytes : Nat) : Prop where
  workspaceSlot : readLE m 8 (base+48) = p
  workspace : readLE m 8 (base+80) = p
  spent : readLE m 4 (base+96) = 0
  size : readLE m 8 (base+24) = bytes
  dispatches : readLE m 4 (base+104) = 0
  hashCalls : readLE m 4 (base+108) = 0
  hashBlocks : readLE m 4 (base+112) = 0
  length : readLE m 8 (base+128) = len
  pos : readLE m 8 (base+136) = 0
  ordinal : readLE m 1 (base+144) = 0
  inactive : readLE m 1 (base+145) = 0
  program : readLE m 8 (base+152) = wire
  programLength : readLE m 8 (base+160) = bytes
  wire : readLE m 8 (base+432) = wire

variable {base : Nat} {m a z : RAM}

theorem SetupWrites.trans (last : SetupWrites base z a) (first : SetupWrites base a m) :
    SetupWrites base z m :=
  fun k away => (last k away).trans (first k away)

theorem SetupWrites.read (same : SetupWrites base a m) (n offset : Nat)
    (away : offset+n ≤ 80 ∨ 432 ≤ offset) :
    readLE a n (base+offset) = readLE m n (base+offset) :=
  read_same _ _ fun k lo hi => same k (by omega)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Input

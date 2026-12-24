import WalkExplicitRun

/-! Both layouts reach the same outcome from the original reader.
  Explicit banks can invoke memset before rejecting or continuing. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Preflight

open Native.Scan CSource.ReleaseScan

variable {domain : Nat → Prop} {v r w t u caller : Registers} {s : Cpu} {m a z : RAM}
  {text bytes : List Nat} {origin len site fuel pc addr workspace n i j used left : Nat}
  {hdr : Compute.Header} {xs ys tail : ReleaseDirectory.Wire} {program : List UInt8}
  {ids : List UInt8} {banks : List ReleaseDirectory.Bank} {bank : ReleaseDirectory.Bank}
  {base layout raw cap cursors count : Nat}

variable {dest : Nat} {ref : RAM}

open CSource.Charge
variable {work : Work}

structure LayoutCode (text : List Nat) (site addr : Nat) (bytes : List Nat) : Prop where
  directory : DirectoryCode text site addr bytes
  header : HeaderCode text site
  charge : HeaderDebit (loadLinked text 0) site
  defaultBank : ImplicitBank (loadLinked text 0) site
  setup : BankSetup (loadLinked text 0) site
  test : BankTest (loadLinked text 0) site
  placement : BankPlacement (loadLinked text 0) site
  finish : BankEnd (loadLinked text 0) site

theorem LayoutCode.explicit (code : LayoutCode text site addr bytes)
    (hit : Link.AtPC text domain s fuel (site-286) w m)
    (bank : AtBanks domain v w caller pc m program origin addr bytes workspace hdr xs)
    (writes : LocalWrites v m ref) (declared : hdr.banks ≠ 0) :
    BankGoal text domain v caller pc ref site program origin addr bytes s := by
  obtain ⟨_, step, same, regs⟩ := code.setup.enter code.header.image bank.args bank.bounds hit
    bank.banks bank.limit
  have ctx : BankContext domain v w caller pc ref m program origin hdr :=
    ⟨bank.args, bank.frame, writes, bank.length, bank.bounds, bank.limit, bank.small⟩
  have current := ctx.step step same bankStartRAM.writes
  apply BankLoop.run code.directory code.header code.test code.placement code.finish
    hdr.banks (fuel := fuel+17) _ current (BankPath.start bank.read) regs bank.tape
    (BankBuild.start bank.limit declared bank.clear bank.noTable)
  rw [if_neg declared]
  exact step

def LayoutResult (text : List Nat) (domain : Nat → Prop) (s : Cpu) (v caller : Registers)
    (pc : Nat) (m : RAM) (site : Nat) (program : List UInt8) (origin addr : Nat)
    (bytes : List Nat) (work : Work) :=
  Link.ThroughFills text domain (fun back =>
    Outcome text domain back v caller pc (preflightRAM v m program work) site
      program origin addr bytes (preflightDecision program work)) s

theorem LayoutCode.preflight (code : LayoutCode text site addr bytes)
    (args : TableArgs domain v w) (bounds : FieldBounds domain v origin program.length)
    (input : FieldReader v m origin program.length (program.map UInt8.toFin))
    (hit : Link.AtPC text domain s fuel (site-329) w m)
    (data : HeaderMemory domain v m program origin addr bytes work workspace)
    (frame : DequeFrame domain v w caller pc m) (lenReg : w 9 = program.length) :
    LayoutResult text domain s v caller pc m site program origin addr bytes work := by
  have start := code.header.admit code.charge code.directory args bounds input hit data frame lenReg
  unfold LayoutResult preflightRAM preflightDecision
  cases read : admitHeader program work with
  | none =>
    rw [read] at start
    exact .done start
  | some triple =>
    obtain ⟨hdr,xs,next⟩ := triple
    rw [read] at start
    obtain ⟨_, _, _, entry, writes, bank⟩ := start
    split at entry
    · rename_i zero
      exact .done ((code.defaultBank.outcome code.finish code.directory bank.args bank.bounds
        entry bank.pointer bank.room bank.data bank.cursors bank.length bank.count bank.small
        bank.input bank.frame bank.read zero bank.high bank.clear).prior writes)
    rename_i declared
    exact code.explicit entry bank writes declared

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch

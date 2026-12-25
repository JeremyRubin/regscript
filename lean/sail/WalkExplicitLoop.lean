import WalkRuntimeBuild

/-! An induction on remaining banks may cross several memset calls.
  Each failure still uses the checked common epilogue and preserves
  the receipt in the reference memory. -/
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

structure BankContext (domain : Nat → Prop) (v w caller : Registers) (pc : Nat) (ref m : RAM)
    (program : List UInt8) (origin : Nat) (hdr : Compute.Header) : Prop where
  args : TableArgs domain v w
  frame : DequeFrame domain v w caller pc m
  writes : LocalWrites v m ref
  length : w 9 = program.length
  bounds : FieldBounds domain v origin program.length
  banks : hdr.banks ≤ 64
  routines : hdr.routines ≤ 255

def BankGoal (text : List Nat) (domain : Nat → Prop) (v caller : Registers) (pc : Nat)
    (ref : RAM) (site : Nat) (program : List UInt8) (origin addr : Nat) (bytes : List Nat) :=
  Link.ThroughFills text domain (fun back =>
    Outcome text domain back v caller pc ref site program origin addr bytes (programDecision program))

def BankLoop (text : List Nat) (domain : Nat → Prop) (v caller : Registers) (pc : Nat)
    (ref : RAM) (site : Nat) (program : List UInt8) (origin addr : Nat)
    (bytes : List Nat) (hdr : Compute.Header) (left : Nat) :=
  ∀ {s w m fuel banks used xs},
    Link.AtPC text domain s fuel (if left = 0 then site-143 else site-261) w m →
    BankContext domain v w caller pc ref m program origin hdr →
    BankPath program hdr banks left used xs →
    BankRegs v w banks.length left →
    BankTape domain v m program origin addr bytes hdr.routines (bankIDs banks) used xs →
    BankBuild v m banks hdr.banks →
    BankGoal text domain v caller pc ref site program origin addr bytes s

theorem BankContext.step (ctx : BankContext domain v w caller pc ref m program origin hdr)
    (hit : Link.AtPC text domain s fuel dest t a) (saved : BankSaved w t)
    (wrote : BankWrites v a m) : BankContext domain v t caller pc ref a program origin hdr :=
  ⟨saved.args ctx.args hit, wrote.frame (saved.frame ctx.frame), ctx.writes.trans wrote.localOnly,
    (saved 9 rfl (by decide)).trans ctx.length, ctx.bounds, ctx.banks, ctx.routines⟩

theorem BankContext.reject (ctx : BankContext domain v w caller pc ref m program origin hdr)
    (code : DirectoryCode text site addr bytes)
    (hit : Link.AtPC text domain s fuel (site+135) t a) (saved : BankSaved w t)
    (wrote : BankWrites v a m) (bad : programDecision program = .inl false) :
    BankGoal text domain v caller pc ref site program origin addr bytes s := by
  have here := ctx.step hit saved wrote
  apply Link.ThroughFills.done
  rw [bad]
  exact (code.invalid (program := program) (origin := origin) hit here.frame).prior here.writes

theorem BankLoop.finish (endCode : BankEnd (loadLinked text 0) site)
    (code : DirectoryCode text site addr bytes) : BankLoop text domain v caller pc ref site program origin addr bytes hdr 0 := by
  intro s w m fuel banks used xs hit ctx path _ tape built
  obtain ⟨_, saved, entry⟩ := endCode.enter code.field.image ctx.args ctx.bounds
    (implicitBank := false) hit (by simp) tape.data.count ctx.routines ctx.length tape.input
  exact .done ((code.outcome entry tape.data (saved.frame ctx.frame)
    (path.finish tape.limit) (built.finish tape path.count)).prior ctx.writes)

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch

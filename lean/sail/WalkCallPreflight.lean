import WalkCallFrame

/-! Instantiate the C reader at the active range of the original wire.
  Connect the three linked call headers to the same physical preflight
  transition as the other instructions with a single successor. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {domain : Nat → Prop} {v w : Registers} {pc p len pos start d addr table origin : Nat}
  {s : Cpu} {m a : RAM} {wire bs : List UInt8} {fs : List Native.Scan.Saved}
  {dir : ReleaseControl.Directory} {current : Option Nat} {b : UInt8}
  {text bytes : List Nat} {l : Site}

structure CallData (domain : Nat → Prop) (v : Registers) (m : RAM) (start p len d : Nat)
    (b : UInt8) (bs : List UInt8) (dir : ReleaseControl.Directory) (current : Option Nat) : Prop where
  restore : b = 0x5e →
    Batch.GuardReads domain (nested start v p len d b bs) (consumed v len b bs m) d ∧
    (current = none → Batch.callCount (consumed v len b bs m) d = 0)
  directory : ∃ table origin, Batch.Loaded domain (nested start v p len d b bs)
    (consumed v len b bs m) d p table origin dir current

theorem Linked.preflight (code : Linked text bytes addr start l)
    (entry : Ready s v (ptr start)) (ram : Covers s m domain)
    (h : Caller domain v pc p len) (input : OperandReader (v 12) p len m (b::bs))
    (scan : v 11 = 1) (pool : d ≠ 0) (rom : Constants domain v addr bytes m)
    (fields : Bank.Bindings domain v m d dir.cursorBanks)
    (state : ScanState v m ⟨pos, len, fs⟩) (ok : Native.Scan.Valid wire.length ⟨pos, len, fs⟩)
    (wireAt : Native.rangeBytes wire pos len = b::bs)
    (apart : v 12+472 ≤ v 2-256 ∨ v 2 ≤ v 12)
    (grammar : Native.Scan.Grammar) (read : grammar.read = ReleaseRange.physical dir current)
    (kind : isCall b) (data : CallData domain v m start p len d b bs dir current) :
    OperandReply text domain s v pc p m wire (grammar.step wire ⟨pos, len, fs⟩) := by
  refine OperandStep.preflight grammar ?_ state ok wireAt input apart
  rw [read]
  apply Returned.operand kind
  let r : CSource.Reader := ⟨⟨some 0,len⟩,pos⟩
  have live : r.Live wire (2^64-1) := by
    refine ⟨ok.window.1, ?_, ?_, by simp [r]⟩
    · exact Nat.le_sub_one_of_lt input.fits
    simpa [r] using (show len ≤ wire.length from ok.window.2)
  have unread : r.unread wire = b::bs := by
    simpa [CSource.Reader.unread, r, Native.rangeBytes] using wireAt
  have := rom.protectedTable.stack
  have := rom.protectedTable.cursor
  obtain ⟨_, _, loaded⟩ := data.directory
  exact code.scan entry ram h live unread (by rw [unread]; exact input) pool scan kind
    rom.toRodata (by omega) (by omega) data.restore loaded (fields.forCall h)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch

import WalkPolicyProduct
import WalkLongScan
import WalkBankScan
import WalkExtendedPolicy

/-! Packed POLICY reaches the shared scanner, a product skip, a marker,
  a specialized slice reader or the bank scanner. Only the bank path
  needs the directory's cursor bindings. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace PackedPolicy

structure Reader (text bytes : List Nat) (addr start policy byte compact take sliceSite : Nat) : Prop where
  sites : PolicySites text bytes addr start policy byte compact take
  slice : LongSlice.Long text start sliceSite take
  bank : ∃ site word cursor, Bank.Reader text start site byte take word cursor
  read : Selector.Code (loadLinked text 0) start byte (start+245) 24
  switch : Switch (loadLinked text 0) start
  product : Product (loadLinked text 0) start
  tail : TailTake text start take
  extension : ∃ ext, Extended.Reader text start ext byte take
  mode : ∀ w, runSegment (loadLinked text 0) rv 1 (start+491) w =
    if w 8 = 0 then .tail (address (start+535)) w else .tail (address (start+492)) w

variable {domain : Nat → Prop} {v w : Registers} {pc p len start fuel : Nat}
  {s : Cpu} {text : List Nat} {a m : RAM} {b k : UInt8} {bs : List UInt8}
variable {addr policy byte compact take sliceSite d pos : Nat} {bytes : List Nat} {wire : List UInt8}

private theorem Reader.shared (code : Reader text bytes addr start policy byte compact take sliceSite)
    (atCall : At text domain s v pc start b k a 491)
    (h : Caller domain v pc p len) (input : OperandReader (v 12) p len a bs)
    (away : Outside v a m) (scan : v 11 ≠ 0) (rom : Constants domain v addr bytes m) :
    OperandStep text domain s v pc p len m
      (Wire.CPolicyFrame.framed (CSource.ReleaseFrame.scanPolicyFormat k).toNat k bs) := by
  obtain ⟨_, w, live, _, hit⟩ := atCall
  change SharedLive domain v pc b k w a at live
  have mode := code.mode w
  rw [live.mode, if_neg scan] at mode
  exact code.sites.packed.run code.sites.scanner code.sites.effectReturn
    (hit.then_tail code.sites.exit_.image (by decide) mode)
    live.toFrame h input away rom live.rd live.kind

theorem Reader.finish (code : Reader text bytes addr start policy byte compact take sliceSite)
    (step : At text domain s v pc start b k a (target k))
    (h : Caller domain v pc p len) (input : OperandReader (v 12) p len a bs)
    (away : Outside v a m) (scan : v 11 ≠ 0) (rom : Constants domain v addr bytes m)
    (family : b.toNat / 16 = 11) (nonnull : p ≠ 0)
    (dir : ReleaseControl.Directory) (fields : Bank.Bindings domain v m d dir.cursorBanks)
    (current : Option Nat) (depth : Nat) :
    OperandStep text domain s v pc p len m
      (ReleaseRange.physical ReleaseControl.frame dir current depth b (k::bs)) := by
  have success (reserved : target k = 144) : OperandStep text domain s v pc p len m (some .success) := by
    rw [reserved] at step
    obtain ⟨_, _, live, two, hit⟩ := step
    change Frame domain v pc _ _ at live
    have out := code.sites.exit_.packed hit live
    rw [show _ = 2 from two] at out
    exact ⟨_, away, out⟩
  rcases cases_target k with slice | prod | bank | reserved | normal
  · rw [policyFrame dir current depth family (.inl slice)]
    rw [slice] at step
    exact code.slice.run h step input away scan nonnull slice
  · rw [policyFrame dir current depth family (.inr (.inl prod)), product_frame prod]
    rw [prod] at step
    exact code.product.run code.tail step h input away scan
  · rw [Bank.physical dir current depth family bank]
    rw [bank] at step
    obtain ⟨_, _, _, reader⟩ := code.bank
    exact reader.run h step fields input away scan
  · rw [marker dir current depth family reserved]
    exact success reserved
  rw [policyFrame dir current depth family (.inr (.inr normal)), standard normal]
  rw [normal] at step
  exact code.shared step h input away scan rom

private theorem ordinaryOpcode (family : b.toNat / 16 = 11)
    (rest : List UInt8) (other : ∀ k, rest.head? = some k → ¬ extensionKind k) :
    Extensions.opcode b rest = none := by
  have empty : Extensions.opcode b [] = none :=
    (show ∀ j : Fin 256, let h := UInt8.ofFin j
      h.toNat / 16 = 11 → Extensions.opcode h [] = none by decide +kernel) b.toFin family
  unfold Extensions.opcode at empty ⊢
  split
  · rename_i op eq
    rw [eq] at empty
    contradiction
  rw [if_pos family]
  cases rest with
  | nil => rfl
  | cons k rest =>
    have ne := not_or.mp (other k rfl)
    simp [ne]

theorem Reader.scan (code : Reader text bytes addr start policy byte compact take sliceSite)
    (headers : Headers text bytes addr start)
    (entry : Ready s v (ptr start)) (ram : Covers s m domain) (h : Caller domain v pc p len)
    (input : OperandReader (v 12) p len m (b::bs)) (scan : v 11 ≠ 0)
    (dir : ReleaseControl.Directory) (fields : Bank.Bindings domain v m d dir.cursorBanks)
    (nonnull : p ≠ 0) (rom : Constants domain v addr bytes m)
    (family : b.toNat / 16 = 11)
    (current : Option Nat) (depth : Nat) :
    OperandStep text domain s v pc p len m (ReleaseRange.physical Extensions.reader dir current depth b bs) := by
  have first := code.read.enter headers code.sites entry ram h input scan
    rom family (by decide)
  cases bs with
  | nil =>
    simp only [ReleaseRange.physical, Extensions.reader, ordinaryOpcode family [] (by simp),
      Extensions.Alu.scan_other (h := b) (by omega)]
    change OperandStep _ _ _ _ _ _ _ _ (ReleaseRange.physical ReleaseControl.frame dir current depth b [])
    rw [empty dir current depth family]
    exact first
  | cons k rest =>
    obtain ⟨_, _, _, live, same, data, out, dst, mode, machine, rd, hit⟩ := first
    by_cases selected : extensionKind k
    · obtain ⟨frame, branch⟩ := code.switch.loadKind headers.image hit live h out
      rw [if_pos selected] at branch
      obtain ⟨_, ext⟩ := code.extension
      exact ext.policy dir current depth branch frame h data same machine rd rfl dst mode scan
        selected family
    have step := code.switch.run headers.image hit live h out dst mode machine rd selected
    have ordinary := ordinaryOpcode family (k::rest) (by simpa using not_or.mp selected)
    have done := code.finish step h data same scan rom family nonnull dir fields current depth
    simp only [ReleaseRange.physical, Extensions.reader, ordinary, Extensions.Alu.scan_other (h := b) (by omega)]
    exact done

theorem Reader.preflight (code : Reader text bytes addr start policy byte compact take sliceSite)
    (headers : Headers text bytes addr start)
    (entry : Ready s v (ptr start)) (ram : Covers s m domain) (h : Caller domain v pc p len)
    (input : OperandReader (v 12) p len m (b::bs)) (scan : v 11 ≠ 0)
    (dir : ReleaseControl.Directory) (fields : Bank.Bindings domain v m d dir.cursorBanks)
    (nonnull : p ≠ 0) (rom : Constants domain v addr bytes m)
    (family : b.toNat / 16 = 11)
    {fs : List Native.Scan.Saved} (state : ScanState v m ⟨pos, len, fs⟩)
    (ok : Native.Scan.Valid wire.length ⟨pos, len, fs⟩)
    (wireAt : Native.rangeBytes wire pos len = b::bs)
    (apart : v 12+472 ≤ v 2-4000 ∨ v 2 ≤ v 12)
    (grammar : Native.Scan.Grammar) (current : Option Nat)
    (read : grammar.read = ReleaseRange.physical Extensions.reader dir current) :
    OperandReply text domain s v pc p m wire (grammar.step wire ⟨pos, len, fs⟩) := by
  refine OperandStep.preflight grammar ?_ state ok wireAt input apart
  rw [read]
  exact code.scan headers entry ram h input scan dir fields nonnull rom family current _

end PackedPolicy

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch

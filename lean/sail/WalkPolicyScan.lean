import WalkPolicyProduct

/-! Packed POLICY reaches the shared scanner, a product skip, a marker,
  a specialized slice reader or the bank scanner. This step closes the
  first three paths and missing selectors. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace PackedPolicy

structure Reader (text bytes : List Nat) (addr start policy byte compact take : Nat) : Prop where
  sites : PolicySites text bytes addr start policy byte compact take
  read : Selector.Code (loadLinked text 0) start byte (start+270) 8
  switch : Switch (loadLinked text 0) start
  product : Product (loadLinked text 0) start
  tail : TailTake text start take
  mode : ∀ w, runSegment (loadLinked text 0) rv 1 (start+564) w =
    if w 14 = 0 then .tail (address (start+580)) w else .tail (address (start+565)) w

def direct : List UInt8 → Prop
  | [] => True
  | k::_ => target k ≠ 286 ∧ target k ≠ 528

variable {domain : Nat → Prop} {v w : Registers} {pc p len start fuel : Nat}
  {s : Cpu} {text : List Nat} {a m : RAM} {b k : UInt8} {bs : List UInt8}
variable {addr policy byte compact take d pos : Nat} {bytes : List Nat} {wire : List UInt8}

private theorem Reader.shared (code : Reader text bytes addr start policy byte compact take)
    (atCall : At text domain s v pc start b k a 564)
    (h : Caller domain v pc p len) (input : OperandReader (v 12) p len a bs)
    (away : Outside v a m) (scan : v 11 ≠ 0) (rom : Constants domain v addr bytes m) :
    OperandStep text domain s v pc p len m
      (Wire.CPolicyFrame.framed (CSource.ReleaseFrame.scanPolicyFormat k).toNat k bs) := by
  obtain ⟨_, w, live, _, hit⟩ := atCall
  have mode := code.mode w
  rw [live.mode, if_neg scan] at mode
  exact code.sites.packed.run code.sites.scanner code.sites.packedReturn
    (hit.then_tail code.sites.exit_.image (by decide) mode)
    live.toFrame h input away rom live.rd live.kind

theorem Reader.finish (code : Reader text bytes addr start policy byte compact take)
    (step : At text domain s v pc start b k a (target k))
    (h : Caller domain v pc p len) (input : OperandReader (v 12) p len a bs)
    (away : Outside v a m) (scan : v 11 ≠ 0) (rom : Constants domain v addr bytes m)
    (family : b.toNat / 16 = 11) (route : target k ≠ 286 ∧ target k ≠ 528)
    (dir : ReleaseControl.Directory) (current : Option Nat) (depth : Nat) :
    OperandStep text domain s v pc p len m
      (ReleaseRange.physical dir current depth b (k::bs)) := by
  rcases cases_target k with slice | prod | bank | reserved | normal
  · exact (route.1 slice).elim
  · rw [policyFrame dir current depth family (.inr (.inl prod)), product_frame prod]
    rw [prod] at step
    exact code.product.run code.tail step h input away scan
  · exact (route.2 bank).elim
  · rw [marker dir current depth family reserved]
    rw [reserved] at step
    obtain ⟨_, _, live, two, hit⟩ := step
    have out := code.sites.exit_.packed hit live.toFrame
    rw [two rfl] at out
    exact ⟨_, away, out⟩
  rw [policyFrame dir current depth family (.inr (.inr normal)), standard normal]
  rw [normal] at step
  exact code.shared step h input away scan rom

theorem Reader.scan (code : Reader text bytes addr start policy byte compact take)
    (headers : Headers text bytes addr start)
    (entry : Ready s v (ptr start)) (ram : Covers s m domain) (h : Caller domain v pc p len)
    (input : OperandReader (v 12) p len m (b::bs)) (scan : v 11 ≠ 0)
    (bound : v 10+360 ≤ 2^64) (field : Mapped domain 8 (v 10+352))
    (pointer : readLE (consumed v len b bs m) 8 (v 10+352) = d) (pool : d ≠ 0)
    (rom : Constants domain v addr bytes m) (family : b.toNat / 16 = 11) (route : direct bs)
    (dir : ReleaseControl.Directory) (current : Option Nat) (depth : Nat) :
    OperandStep text domain s v pc p len m (ReleaseRange.physical dir current depth b bs) := by
  have first := code.read.enter headers code.sites entry ram h input scan bound field pointer rom
    family (by decide) (by rw [if_neg pool])
  cases bs with
  | nil =>
    rw [empty dir current depth family]
    exact first
  | cons k rest =>
    obtain ⟨_, _, _, live, same, data, out, dst, mode, machine, rd, hit⟩ := first
    have step := code.switch.run headers.image hit live h out dst mode machine rd
    exact code.finish step h data same scan rom family route dir current depth

theorem Reader.preflight (code : Reader text bytes addr start policy byte compact take)
    (headers : Headers text bytes addr start)
    (entry : Ready s v (ptr start)) (ram : Covers s m domain) (h : Caller domain v pc p len)
    (input : OperandReader (v 12) p len m (b::bs)) (scan : v 11 ≠ 0)
    (bound : v 10+360 ≤ 2^64) (field : Mapped domain 8 (v 10+352))
    (pointer : readLE (consumed v len b bs m) 8 (v 10+352) = d) (pool : d ≠ 0)
    (rom : Constants domain v addr bytes m) (family : b.toNat / 16 = 11) (route : direct bs)
    {fs : List Native.Scan.Saved} (state : ScanState v m ⟨pos, len, fs⟩)
    (ok : Native.Scan.Valid wire.length ⟨pos, len, fs⟩)
    (wireAt : Native.rangeBytes wire pos len = b::bs)
    (apart : v 12+472 ≤ v 2-256 ∨ v 2 ≤ v 12)
    (grammar : Native.Scan.Grammar) (dir : ReleaseControl.Directory) (current : Option Nat)
    (read : grammar.read = ReleaseRange.physical dir current) :
    OperandReply text domain s v pc p m wire (grammar.step wire ⟨pos, len, fs⟩) := by
  refine OperandStep.preflight grammar ?_ state ok wireAt input apart
  rw [read]
  exact code.scan headers entry ram h input scan bound field pointer pool rom family route dir current _

end PackedPolicy

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch

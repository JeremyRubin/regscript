import WalkEffect
import WalkOperandSwitch

/-! Connect the packed effect mask and kind table to the scanner.
  The branch and batch guards precede this lookup. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Effect

structure Scanner (text bytes : List Nat) (addr start policy byte compact take : Nat)
    (l : BatchId.Site) : Prop where
  sites : PolicySites text bytes addr start policy byte compact take
  branch : Branch (loadLinked text 0) start l
  code : Code (loadLinked text 0) start
  table : ∀ {domain a}, Link.Rodata domain addr bytes a → Table domain a

def handles (b : UInt8) :=
  b.toNat / 16 = 5 ∧ b ≠ 0x50 ∧ b ≠ 0x53 ∧ ¬ (b = 0x5c ∨ b = 0x5d ∨ b = 0x5e)

variable {domain : Nat → Prop} {v w u : Registers}
  {pc p len start policy byte compact take site addr fuel : Nat}
  {m a : RAM} {s : Cpu} {text bytes : List Nat} {bs : List UInt8} {kind : UInt8}
variable {b : UInt8} {d pos : Nat} {wire : List UInt8}
variable {l : BatchId.Site}

theorem physical (dir : ReleaseControl.Directory) (current : Option Nat) (depth : Nat)
    (ok : handles b) :
    ReleaseRange.physical dir current depth b bs = ReleaseEffectFields.control b bs := by
  obtain ⟨family, repeat_, branch, other⟩ := ok
  simp only [not_or] at other
  cases read : ReleaseEffectFields.control b bs <;>
    simp [ReleaseRange.physical, ReleaseControl.frame, family, repeat_, branch, other, read] <;> rfl

private theorem Scanner.run (code : Scanner text bytes addr start policy byte compact take l)
    (hit : Link.AtPC text domain s fuel (start+392) w a)
    (frame : Frame domain v pc w a) (h : Caller domain v pc p len)
    (input : OperandReader (v 12) p len a bs) (same : Outside v a m)
    (rom : Constants domain v addr bytes m) (family : b.toNat / 16 = 5)
    (dst : w 8 = lo b) (status : w 10 = 2) (scan : w 11 ≠ 0) (rd : w 12 = v 12) :
    OperandStep text domain s v pc p len m (ReleaseEffectFields.control b bs) := by
  have test := code.code.test rv w
  dsimp only at test
  have live (op : Alu) : Frame domain v pc (tested op w) a := by
    unfold tested
    iterate 4 refine Frame.write ?_ _ _ (by decide)
    exact frame
  have cond : blocked rv (w 8) ≠ 0 ↔ ReleaseEffectFields.kind b = none := by
    rw [dst]; exact (fields family).2.2
  cases assigned : ReleaseEffectFields.kind b with
  | none =>
    rw [if_pos (cond.mpr assigned)] at test
    have result := code.sites.exit_.finish
      (hit.then_tail code.sites.exit_.image (by decide) test) (live rv)
    rw [show tested rv w 10 = 2 from status] at result
    rw [ReleaseEffectFields.control, assigned]
    exact ⟨a, same, result⟩
  | some kind =>
    rw [if_neg (mt cond.mp (by rw [assigned]; simp))] at test
    have first := hit.then_tail code.sites.exit_.image (by decide) test
    have next := code.code.load code.sites.exit_.image first (code.table (rom.keep same).toRodata)
      family assigned dst scan
    have ready (op : Alu) : Frame domain v pc (selected op (tested rv w) kind.toNat) a := by
      unfold selected
      iterate 4 refine Frame.write ?_ _ _ (by decide)
      exact live rv
    exact operands assigned (code.sites.effect.run code.sites.scanner code.sites.effectReturn
      next (ready rv) h input same rom rd rfl)

private theorem Scanner.group (code : Scanner text bytes addr start policy byte compact take l)
    (dispatch : Dispatch (loadLinked text 0) start)
    (hit : Link.AtPC text domain s fuel (start+226) w a)
    (frame : Frame domain v pc w a) (h : Caller domain v pc p len)
    (input : OperandReader (v 12) p len a bs) (same : Outside v a m)
    (rom : Constants domain v addr bytes m) (ok : handles b)
    (dst : w 8 = lo b) (scan : w 11 ≠ 0) (rd : w 12 = v 12) (hdr : w 15 = b.toNat) :
    OperandStep text domain s v pc p len m (ReleaseEffectFields.control b bs) := by
  obtain ⟨family, _, branch, other⟩ := ok
  have group := dispatch.group rv w
  dsimp only at group
  have skip : w 15 ≠ rv.plus 0 83 := by
    rw [hdr]; exact fun eq => branch (UInt8.toNat_inj.mp eq)
  rw [if_pos skip] at group
  have first := hit.then_tail code.sites.exit_.image (by decide) group
  let t := put w 10 (rv.plus 0 83)
  have test := code.branch.guard rv t
  dsimp only at test
  have above : range rv t 10 < range rv t 14 :=
    Classical.byContradiction fun no => other ((in_range t b hdr).mp no)
  rw [if_pos above] at test
  have live : Frame domain v pc (range rv t) a := by
    unfold range t
    iterate 3 refine Frame.write ?_ _ _ (by decide)
    exact frame
  exact code.run (first.then_tail code.sites.exit_.image (by decide) test)
    live h input same rom family dst rfl scan rd

theorem Scanner.scan (code : Scanner text bytes addr start policy byte compact take l)
    (headers : Headers text bytes addr start)
    (entry : Ready s v (ptr start)) (ram : Covers s m domain) (h : Caller domain v pc p len)
    (input : OperandReader (v 12) p len m (b::bs)) (scan : v 11 ≠ 0)
    (bound : v 10+360 ≤ 2^64) (field : Mapped domain 8 (v 10+352))
    (pointer : readLE (consumed v len b bs m) 8 (v 10+352) = d) (pool : d ≠ 0)
    (rom : Constants domain v addr bytes m) (ok : handles b)
    (dir : ReleaseControl.Directory) (current : Option Nat) (depth : Nat) :
    OperandStep text domain s v pc p len m (ReleaseRange.physical dir current depth b bs) := by
  have ff : b ≠ 0xcf := fun eq =>
    (show (0xcf : UInt8).toNat / 16 ≠ 5 by decide) (eq ▸ ok.1)
  have route : handler b = 226 := by rw [handler, if_neg ok.2.1, if_neg ff, ok.1]; rfl
  have normal : Pending d b := ⟨fun z => (pool z).elim, fun _ => by rw [route]; decide⟩
  obtain ⟨_, w, keep, frame, hit⟩ := headers.scan entry ram h input bound field pointer scan
    normal (fun _ => ⟨rom.toRodata, rom.protectedTable⟩)
  rw [offset, if_neg (not_or.mpr ⟨pool, ok.2.1⟩), route] at hit
  rw [physical dir current depth ok]
  have mode : w 11 = v 11 := keep 11 (by decide) (by decide) (by decide) (by decide)
  exact code.group headers.dispatch hit frame h (h.afterHeader input) h.consumedOutside rom ok
    (keep 8 (by decide) (by decide) (by decide) (by decide)) (by rw [mode]; exact scan)
    (keep 12 (by decide) (by decide) (by decide) (by decide))
    (keep 15 (by decide) (by decide) (by decide) (by decide))

theorem Scanner.preflight (code : Scanner text bytes addr start policy byte compact take l)
    (headers : Headers text bytes addr start)
    (entry : Ready s v (ptr start)) (ram : Covers s m domain) (h : Caller domain v pc p len)
    (input : OperandReader (v 12) p len m (b::bs)) (scan : v 11 ≠ 0)
    (bound : v 10+360 ≤ 2^64) (field : Mapped domain 8 (v 10+352))
    (pointer : readLE (consumed v len b bs m) 8 (v 10+352) = d) (pool : d ≠ 0)
    (rom : Constants domain v addr bytes m) (selected : handles b)
    {fs : List Native.Scan.Saved} (state : ScanState v m ⟨pos, len, fs⟩)
    (ok : Native.Scan.Valid wire.length ⟨pos, len, fs⟩)
    (wireAt : Native.rangeBytes wire pos len = b::bs)
    (apart : v 12+472 ≤ v 2-256 ∨ v 2 ≤ v 12)
    (grammar : Native.Scan.Grammar) (dir : ReleaseControl.Directory) (current : Option Nat)
    (read : grammar.read = ReleaseRange.physical dir current) :
    OperandReply text domain s v pc p m wire (grammar.step wire ⟨pos, len, fs⟩) := by
  refine OperandStep.preflight grammar ?_ state ok wireAt input apart
  rw [read]
  exact code.scan headers entry ram h input scan bound field pointer pool rom selected dir current _

end Effect

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch

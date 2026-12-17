import RegScript.ReleasePresented

namespace RegScript.AncestorSighash

open ReleaseMachine

abbrev tag := "RegScript/AncestorSighash"

/-- The sibling bytes come from the control item that authenticated the
decoded leaf. Depth counts TapBranch steps upward from that leaf. -/
def node (sha : Bytes → Bytes) (path leaf : Bytes) (depth : Nat) : Option Bytes := do
  guard (1 ≤ depth ∧ depth ≤ 128 ∧ 32 * depth ≤ path.length)
  return Host.merkleRoot sha (path.take (32 * depth)) leaf

theorem node_eq_of_valid (sha : Bytes → Bytes) (path leaf : Bytes) (depth : Nat)
    (ok : 1 ≤ depth ∧ depth ≤ 128 ∧ 32 * depth ≤ path.length) :
    node sha path leaf depth = some (Host.merkleRoot sha (path.take (32 * depth)) leaf) := by
  simp [node, ok, guard]

def digest (sha : Bytes → Bytes) (tx : Host.Tx) (idx : UInt32)
    (path leaf : Bytes) (annex : Option Bytes) (site depth : Nat) : Option Bytes := do
  let ancestor ← node sha path leaf depth
  Host.sighashWithTag tag sha tx idx ancestor annex site 0

/-- Leaves at different depths can select the same signing scope. The
transaction, input, annex and signature site are held fixed. -/
theorem digest_eq_of_same_ancestor (sha : Bytes → Bytes) (tx : Host.Tx) (idx : UInt32)
    (path₁ leaf₁ path₂ leaf₂ root : Bytes) (annex : Option Bytes) (site n₁ n₂ : Nat)
    (first : node sha path₁ leaf₁ n₁ = some root)
    (second : node sha path₂ leaf₂ n₂ = some root) :
    digest sha tx idx path₁ leaf₁ annex site n₁ = digest sha tx idx path₂ leaf₂ annex site n₂ := by
  simp only [digest, first, second]

def selected (head : UInt8) (tail : Bytes) : Bool :=
  head.toNat / 16 == 11 && tail.head? == some 0x2f

/-- Scanning consumes one immediate in either IF arm and in definitions.
The selected execution path checks the depth. -/
def frame : ReleaseControl.FrameReader := fun d defs loops head tail =>
  if selected head tail then (Wire.fixed 2 tail).map ReleaseControl.Frame.ordinary
  else ReleaseControl.frame d defs loops head tail

theorem frame_of_other (d : ReleaseDirectory.Directory) (defs : Bool) (loops : Nat)
    (head : UInt8) (tail : Bytes) (other : selected head tail = false) :
    frame d defs loops head tail = ReleaseControl.frame d defs loops head tail := by simp [frame, other]

abbrev Provider := Nat → Nat → Option Bytes

def instruction (provider : Provider) (levels depth dst : Nat) : Op Unit := do
  guard (1 ≤ depth ∧ depth ≤ levels)
  debit (25 + 3 * depth)
  let state ← get
  let value ← liftM (provider state.site depth)
  guard (value.length = 32)
  write dst value

def effects (provider : Provider) (levels : Nat) (host : ReleaseMachine.Host) :
    ReleaseControl.Effects State :=
  { ReleaseInterpreter.effects host with
    ordinary := fun ords pc head args state =>
      if selected head args then do
        let [_,depth] := args | none
        ((instruction provider levels depth.toNat (head.toNat % 16)) {state with code := []}).map Prod.snd
      else ordinary host ords pc head args state }

theorem ordinary_of_other (provider : Provider) (levels : Nat) (host : ReleaseMachine.Host)
    (ords : List Nat) (pc : Nat) (head : UInt8) (args : Bytes) (s : State)
    (other : selected head args = false) :
    (effects provider levels host).ordinary ords pc head args s = ordinary host ords pc head args s := by
  simp [effects, other]

def run (provider : Provider) (levels : Nat) :=
  ReleaseInterpreter.runWithEffects (effects provider levels) frame

/-- Transaction entry uses the path from the same control item and the leaf
from the same raw-first authentication that selected the executable program. -/
def verifyWith (interpreter : Provider → Nat → CSource.ReleasePublic.Body)
    (tx : Host.Tx) (idx : UInt32) (witness : List Bytes) (ticks : UInt32) : PooledEntry.Observation :=
  (do
    let input ← tx.inputs[idx.toNat]?
    let e ← ReleaseHost.authenticate input.spent witness
    let stream :: item :: control :: tail := witness | none
    let path := control.drop 1
    let ctx := ReleaseHost.context tx idx input e
    let host : ReleaseMachine.Host := {
      context := ctx, schnorr := fun d pk sig msg => some (ctx.schnorr d pk sig msg)
      mainSize := 0, siteAt := fun _ _ => none }
    let body := interpreter (digest Hash.sha256 tx idx path e.leaf e.annex) (path.length / 32)
    return CSource.ReleasePublic.pooled body host (fun _ _ _ => true) true
      (stream :: e.program :: control :: tail) item.length (some ticks)).getD CSource.ReleasePublic.zero

abbrev verify := verifyWith run

end RegScript.AncestorSighash

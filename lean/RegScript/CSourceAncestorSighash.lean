import RegScript.AncestorSighash
import RegScript.CSourceReleaseHeader

namespace RegScript.CSource.Ancestor
open ReleaseMachine AncestorSighash

/-- Import the whole leaf-specific helper, including success during scan,
depth bounds, short-circuit payment and the uncached host callback. -/
private def body (base per : Nat) := r#"static _Bool ancestor_sighash(Machine *m, Reader *r, unsigned int dst, _Bool scan) {
    uint8_t depth, digest[32];
    if (!rs_byte(r, &depth))
        return 0;
    if (scan)
        return 1;
    return depth && depth <= m->path_depth && debit(m, "# ++ toString base ++ " + " ++
      toString per ++ r#"U * depth) && m->v->ancestor_sighash && m->v->ancestor_sighash(m->v->user, depth, m->site, digest) && rs_write_value(m, dst, (RsSpan){digest, sizeof (digest)});
}"#

private def charges : {p : Nat × Nat // cFunction! "ancestor_sighash" = body p.1 p.2} :=
  ⟨(25,3), by decide +kernel⟩

def kind : Nat := cEnumValue! "RS_ANCESTOR_SIGHASH"

def selected (h : UInt8) (tail : Bytes) := (ReleaseHeader.baseArgs h).1 == 11 &&
  tail.head? == some kind.toUInt8

theorem selected_eq (h : UInt8) (tail : Bytes) : selected h tail = AncestorSighash.selected h tail := by
  rw [selected, ReleaseHeader.baseArgs_eq]
  rfl

/-- The C arm has already read the selector before calling rs_byte. -/
def scan (tail : Bytes) : Option ReleaseControl.Frame :=
  match tail with
  | k :: n :: rest => some (.ordinary (.op [k,n] rest))
  | _ => none

def frame : ReleaseControl.FrameReader := fun d defs loops h tail =>
  if selected h tail then scan tail else ReleaseControl.frame d defs loops h tail

theorem frame_eq : frame = AncestorSighash.frame := by
  funext d defs loops h tail
  simp only [frame, AncestorSighash.frame, selected_eq]
  split
  · cases tail with
    | nil => rfl
    | cons k tail => cases tail <;> rfl
  · rfl

def execute (provider : Provider) (levels depth dst : Nat) : Op Unit := do
  guard (depth ≠ 0 ∧ depth ≤ levels)
  debit (charges.val.1 + charges.val.2 * depth)
  let state ← get
  let value ← liftM (provider state.site depth)
  guard (value.length = 32)
  MemoryServices.write dst value

theorem execute_eq (provider : Provider) (levels depth dst : Nat) :
    execute provider levels depth dst = instruction provider levels depth dst := by
  have positive : depth ≠ 0 ↔ 1 ≤ depth := by omega
  simp only [execute, instruction, positive, MemoryServices.write_eq]
  rfl

/-- Use the C selector, handler and source-derived ordinary operations in
the structured directory, control-flow and bank interpreter. -/
def effects (provider : Provider) (levels : Nat) (host : ReleaseMachine.Host) :
    ReleaseControl.Effects State :=
  { ReleaseInterpreter.effects host with
    ordinary := fun ords pc h args state =>
      if selected h args then do
        let [_, depth] := args | none
        ((execute provider levels depth.toNat (ReleaseHeader.baseArgs h).2) {state with code := []}).map Prod.snd
      else sourceOrdinary host ords pc h args state }

theorem effects_eq (provider : Provider) (levels : Nat) :
    effects provider levels = AncestorSighash.effects provider levels := by
  funext host
  simp only [effects, AncestorSighash.effects, selected_eq, execute_eq,
    ReleaseHeader.baseArgs_eq, sourceOrdinary_eq]
  rfl

theorem run_eq (provider : Provider) (levels : Nat) :
    ReleaseInterpreter.runWithEffects (effects provider levels) frame =
      AncestorSighash.run provider levels := by
  rw [effects_eq, frame_eq]
  rfl

/-- Substitution of the source-derived handler and framing preserves
the public receipt of the structured verifier, including raw and 4HALF
authentication and the caller-supplied transaction budget. -/
theorem verify_eq :
    verifyWith (fun p n => ReleaseInterpreter.runWithEffects (effects p n) frame) =
      AncestorSighash.verify := by
  simp only [run_eq]

end RegScript.CSource.Ancestor

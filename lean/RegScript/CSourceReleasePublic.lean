import RegScript.Admission
import RegScript.CSourceReleaseReplay

namespace RegScript.CSource.ReleasePublic

open PooledEntry RegScript.Compute Header Admission

/-- Backed C input spans in ABI order. Pool entry receives the transmitted
length separately because the commitment callback sees decoded code. -/
def unpack (items : List Bytes) (transmitted : Option Nat) : Option PooledEntry.Input :=
  match items with
  | [stream,program,control] =>
    some ⟨stream,program,transmitted.getD program.length,control,none⟩
  | [stream,program,control,annex] =>
    some ⟨stream,program,transmitted.getD program.length,control,some annex⟩
  | _ => none

/-- The public standalone call uses the decoded length. The null
balance argument selects the single-input reservation path. -/
private def standaloneCall : RestrictedC.Verifier.Stmt → Bool
  | .block [.ret (.call "_Bool" (.convert .function _ (.fn "verify_input" _))
      [.load (.param "w" _), .load (.param "v" _), .load (.param "items" _),
       .load (.param "count" _), .convert .integral "size_t" (.num 0 "int"),
       .convert .nullPtr "const uint32_t *" .null, .load (.param "result" _)])] => true
  | _ => false

theorem public_source : standaloneCall RestrictedC.Verifier.Walk.rsVerify.body = true := rfl

abbrev Body := ReleaseMachine.Host → Bytes → Bytes → Nat → Option ReleaseMachine.State
abbrev Auth := Bytes → Bytes → Option Bytes → Bool

def zero : PooledEntry.Observation := ⟨false,0,{}⟩

/-- Standalone rs_verify supplies one compute input to the C reservation
loop. Its program length and on-wire program length are identical. -/
def rawBudget (e : PooledEntry.Input) : Option UInt32 := do
  let (header,_) ← Header.nativeHeader (e.decoded.map UInt8.toFin)
  let (_,ticks) ← Admission.reserve blockLimit [.register e.physical header.declared]
  return ticks.toUInt32

def budget (e : PooledEntry.Input) : Option UInt32 := do
  let (header,_) ← readHeader (e.decoded.map UInt8.toFin)
  let units := header.declared.getD (164+e.physical)
  guard (units ≤ blockLimit)
  return (4*units).toUInt32

theorem rawBudget_eq (e : PooledEntry.Input) : rawBudget e = budget e := by
  unfold rawBudget budget
  rw [show Header.nativeHeader = readHeader from funext read_header_eq]
  cases h : readHeader (e.decoded.map UInt8.toFin) with
  | none => rfl
  | some pair =>
    obtain ⟨header,tail⟩ := pair
    dsimp only [bind,Option.bind_some]
    rw [Admission.reserve_eq]
    by_cases room : header.declared.getD (164+e.physical) ≤ blockLimit <;>
      simp [reservation,RegScript.Compute.Input.participates,RegScript.Compute.Input.contribution,guard,failure,room]

def pooled (body : Body) (host : ReleaseMachine.Host) (auth : Auth) (finish : Bool)
    (items : List Bytes) (transmitted : Nat) (balance : Option UInt32) : PooledEntry.Observation :=
  match balance, unpack items (some transmitted) with
  | some ticks,some e => PooledEntry.pooled e ticks (ReleaseInterpreter.bodyServices body host auth finish)
  | _,_ => zero

/-- Raw verification reserves a single-input balance after authenticating.
The result pointer receives a zeroed receipt on any failed path. -/
def standalone (reserve : PooledEntry.Input → Option UInt32) (body : Body)
    (host : ReleaseMachine.Host) (auth : Auth) (finish : Bool) (items : List Bytes) :
    PooledEntry.Receipt × Bool :=
  match unpack items none with
  | none => ({},false)
  | some e =>
    if e.admissible 0 && auth e.decoded e.control e.annex then
      match reserve e with
      | none => ({},false)
      | some ticks =>
        let out := PooledEntry.pooled e ticks
          (ReleaseInterpreter.bodyServices body host (fun _ _ _ => true) finish)
        (out.result,out.ok)
    else ({},false)

theorem pooled_replay (host : ReleaseMachine.Host) (auth : Auth) (finish : Bool)
    (items : List Bytes) (physical : Nat) (ticks : Option UInt32) :
    pooled ReleaseReplay.body host auth finish items physical ticks =
      pooled ReleaseInterpreter.run host auth finish items physical ticks := by
  rw [show ReleaseReplay.body = ReleaseInterpreter.run from
    funext fun h => funext fun p => funext fun s => funext (ReleaseReplay.body_eq h p s)]

theorem standalone_replay (host : ReleaseMachine.Host) (auth : Auth) (finish : Bool)
    (items : List Bytes) :
    standalone rawBudget ReleaseReplay.body host auth finish items =
      standalone budget ReleaseInterpreter.run host auth finish items := by
  rw [show rawBudget = budget from funext rawBudget_eq,
    show ReleaseReplay.body = ReleaseInterpreter.run from
      funext fun h => funext fun p => funext fun s => funext (ReleaseReplay.body_eq h p s)]

end RegScript.CSource.ReleasePublic

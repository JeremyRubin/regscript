import RegScript.CSource.Physical.Site
import RegScript.CSource.Batch.Peek
import RegScript.ReleasePresented

/-! Source-level observations for the declared 0xda verifier. Both entries
use the actual rescan at SIGSITE, native-order BATCH cursors, and the
uint32 receipt accumulated by the physical machine. -/
namespace RegScript.CSource.ReleaseVerifier
open PooledEntry ReleasePublic

structure Environment where
  workspace : DeclaredWorkspace.Workspace
  cellWidth : workspace.cellWidth = 520
  residentSlots : 15 ≤ workspace.residentSlots ∧ workspace.residentSlots ≤ 1015
  order : BatchCursor.Order
  scratch : Driver.Scratch
  layoutScratch : Driver.Scratch

noncomputable def bodyIn (workspace : DeclaredWorkspace.Workspace) (order : BatchCursor.Order)
    (scratch layoutScratch : Driver.Scratch) (host : ReleaseMachine.Host) : ReceiptBody :=
  fun e entry => PhysicalBody.run (PhysicalSite.engine layoutScratch) order workspace
    scratch host e.decoded e.stream entry

noncomputable def body (env : Environment) (host : ReleaseMachine.Host) : ReceiptBody :=
  bodyIn env.workspace env.order env.scratch env.layoutScratch host

theorem body_eq (env : Environment) (available : env.workspace.available) (host : ReleaseMachine.Host) :
    BodyAgrees (body env host) host := by
  intro e entry size
  exact PhysicalBody.run_eq_of_main _ (PhysicalSite.main_agrees env.layoutScratch)
    (fun _ _ _ => Physical.peek_bounded _) env.order env.workspace available env.scratch host _ _ entry size

noncomputable def pooled (env : Environment) (host : ReleaseMachine.Host) (auth : Auth)
    (finish : Bool) (items : List Bytes) (transmitted : Nat) (ticks : Option UInt32) : Observation :=
  pooledEntry (body env host) auth finish items transmitted ticks

theorem pooled_eq (env : Environment) (available : env.workspace.available) (host : ReleaseMachine.Host)
    (auth : Auth) (finish : Bool) (items : List Bytes) (transmitted : Nat) (ticks : Option UInt32) :
    pooled env host auth finish items transmitted ticks =
      ReleasePublic.pooled ReleaseInterpreter.run host auth finish items transmitted ticks :=
  pooledEntry_eq (body_eq env available host) auth finish items transmitted ticks

noncomputable def standalone (env : Environment) (host : ReleaseMachine.Host) (auth : Auth)
    (finish : Bool) (items : List Bytes) : Receipt × Bool :=
  standaloneEntry (body env host) auth finish items

theorem standalone_eq (env : Environment) (available : env.workspace.available) (host : ReleaseMachine.Host)
    (auth : Auth) (finish : Bool) (items : List Bytes) :
    standalone env host auth finish items =
      ReleasePublic.standalone budget ReleaseInterpreter.run host auth finish items :=
  standaloneEntry_eq (body_eq env available host) auth finish items

/-- Execute an on-wire witness against its actual transaction and prevout.
The pool passes the original physical item length and the decoded program. -/
theorem presented_eq (env : Environment) (available : env.workspace.available) (m : FourHNative.Memory)
    (tx : Host.Tx) (idx : UInt32) (witness : List Bytes) (ticks : Option UInt32) (finish : Bool) :
    ReleaseHost.presented (ReleaseHost.nativeDecoder m)
      (fun h w n => pooled env h (fun _ _ _ => true) finish w n ticks) tx idx witness =
    ReleaseHost.presented FourHWire.decode
      (fun h w n => ReleasePublic.pooled ReleaseInterpreter.run h (fun _ _ _ => true) finish w n ticks)
      tx idx witness :=
  ReleaseHost.presented_eq m _ _ (fun h w n => pooled_eq env available h _ finish w n ticks) tx idx witness

end RegScript.CSource.ReleaseVerifier

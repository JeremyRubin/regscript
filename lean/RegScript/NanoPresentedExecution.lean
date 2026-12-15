import RegScript.NanoFreshStore
import RegScript.NanoPresentedWalk
import RegScript.NanoReceiptStage

namespace RegScript.NanoBase.PresentedExecution
open OperandFrame CandidateProbe PooledEntry

private abbrev workspace (extra : Nat) := FreshBank.count+extra
abbrev Machine (s : PresentedFrame.Shape) (cells extra : Nat) := PresentedWalk.size s 64 cells (workspace extra)
abbrev Size (s : PresentedFrame.Shape) (cells extra : Nat) := FinalReceipt.Size (Machine s cells extra)

def extension (s : PresentedFrame.Shape) (cells extra : Nat) :=
  (PresentedWalk.extension s 64 cells (workspace extra)).inside (Product.right FreshBank.count extra)

private def descriptors (s : PresentedFrame.Shape) : FreshBank.Ports (PresentedScan.size s) :=
  let word := fun r => ((PresentedScan.program s).inside (DirectoryMachine.words (PresentedDirectory.capacity s) r)).pin
  ⟨word DirectoryMachine.banks,fun i => word (DirectoryMachine.bankRow i 1),
    fun i => word (DirectoryMachine.bankRow i 2),fun i => word (DirectoryMachine.bankRow i 3)⟩

private def fresh (s : PresentedFrame.Shape) (cells extra : Nat) : Body (Machine s cells extra) :=
  let w := workspace extra
  let ext := PresentedWalk.extension s 64 cells w
  let local_ := Product.left FreshBank.count extra
  let scratch := ext.inside local_
  let src := PresentedWalk.scanned s 64 cells w
  let store := PresentedWalk.store s 64 cells w
  let away : before src scratch := outside_embedding ext local_ src (PresentedWalk.scanned_extension s 64 cells w)
  let free : before scratch store := before_symm _ _ (outside_embedding ext local_ store (before_symm _ _ (PresentedWalk.extension_store s 64 cells w)))
  FreshBank.start (descriptors s) cells src store scratch away free (PresentedWalk.scanned_store s 64 cells w)

private def receipt (s : PresentedFrame.Shape) (cells extra : Nat) : FinalReceipt.Ports (Machine s cells extra) :=
  let w := workspace extra
  ⟨(PresentedWalk.receipt s 64 cells w).pin,(PresentedWalk.counters s 64 cells w).pin,PresentedWalk.zero s 64 cells w⟩

/-- Admission, structural scan, installation, execution and terminal
publication share one pin file. Each supplied opcode arm operates on it. -/
def body (s : PresentedFrame.Shape) (cells extra : Nat) (arms : TapeWalk.Handlers (Machine s cells extra)) :
    Body (Size s cells extra) :=
  FinalReceipt.close (PresentedWalk.body s 64 cells (workspace extra) (by decide) (fresh s cells extra) arms)
    (receipt s cells extra)

/-- Only the authenticated spend inputs and the original budget are
loaded here. Executable code, bank declarations, counters, and the final
receipt all come from the program. -/
def input (script stream item control : Bytes) (annex : Option Bytes) (ticks : UInt32) (cells extra : Nat) :
    Frame (Size (PresentedFrame.shape script stream item control annex) cells extra) :=
  let s := PresentedFrame.shape script stream item control annex
  let entry := PresentedScan.input script stream item control annex ticks
  let raw := (PresentedWalk.scanned s 64 cells (workspace extra)).put (fun _ => false) entry
  (FinalReceipt.input _).put (fun _ => false) raw

theorem receipt_eq (s : PresentedFrame.Shape) (cells extra : Nat) (arms : TapeWalk.Handlers (Machine s cells extra))
    (f : Frame (Size s cells extra)) :
    FinalReceipt.observe (run (body s cells extra arms) f) =
      ((run (PresentedWalk.body s 64 cells (workspace extra) (by decide) (fresh s cells extra) arms)
        ((FinalReceipt.input _).get f)).map (fun g => FinalReceipt.observation
          (bits ((PresentedWalk.receipt s 64 cells (workspace extra)).get g))
          (bits ((PresentedWalk.counters s 64 cells (workspace extra)).get g))
          (g (PresentedWalk.zero s 64 cells (workspace extra))))).getD CSource.ReleasePublic.zero :=
  FinalReceipt.close_eq ..

end RegScript.NanoBase.PresentedExecution

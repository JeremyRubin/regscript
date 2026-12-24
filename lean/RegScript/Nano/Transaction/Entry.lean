import RegScript.Nano.Admission.SpentScript
import RegScript.Nano.Presented.Layout

namespace RegScript.NanoBase.TransactionEntry
open TransactionFields CandidateProbe

abbrev size (s : Shape) (p : PresentedFrame.Shape) := total s*8 + PresentedDirectory.size p
def raw (s : Shape) (p : PresentedFrame.Shape) := Product.left (total s*8) (PresentedDirectory.size p)
def witness (s : Shape) (p : PresentedFrame.Shape) := Product.right (total s*8) (PresentedDirectory.size p)
def script (s : Shape) (p : PresentedFrame.Shape) :=
  ((witness s p).inside (PresentedDirectory.source p)).inside (spent p)

/-- One selected input supplies the spent commitment to the existing
raw/4HALF authenticator before it parses any directory values. -/
def body (s : Shape) (p : PresentedFrame.Shape) : Body (size s p) :=
  .seq (loadSpent s (raw s p) (script s p)) ((witness s p).link (PresentedDirectory.body p))

private theorem patchedPair (l : Layout k b) (x : Frame a) (y : Frame b) (z : Frame c) (v : Frame k) :
    (((Product.right a (b+c)).inside (Product.left b c)).inside l).put (Product.pack x (Product.pack y z)) v =
      Product.pack x (Product.pack (l.put y v) z) := by
  simp only [Layout.inside_put,Layout.inside_get,Product.right_get,Product.left_get,Product.left_put,Product.right_put]

private theorem runPair (p : Body b) (x : Frame a) (y : Frame b) :
    run ((Product.right a b).link p) (Product.pack x y) = (run p y).bind (fun z => some (Product.pack x z)) := by
  rw [Product.run_right]; cases run p y <;> rfl

-- Abstract over the verifier so the frame proof never expands the directory circuit.
set_option maxRecDepth 4096 in
private theorem attach (tx : Host.Tx) (idx : UInt32) (p : PresentedFrame.Shape) (a : Frame (PresentedFrame.size p))
    (scratch : Frame (DirectoryMachine.size (PresentedDirectory.capacity p))) (verify : Body (PresentedDirectory.size p)) :
    let s := shape tx
    let input := Product.pack (encode tx idx) (Product.pack a scratch)
    run (.seq (loadSpent s (raw s p) (script s p)) ((witness s p).link verify)) input = do
      let inp ← tx.inputs[idx.toNat]?
      guard (inp.spent.script.length=p.candidate.script)
      let patched := (spent p).put a (scriptBits inp.spent.script p.candidate.script)
      let g ← run verify (Product.pack patched scratch)
      return Product.pack (encode tx idx) g := by
  let s := shape tx
  let input := Product.pack (encode tx idx) (Product.pack a scratch)
  have view : (raw s p).get input=encode tx idx := Product.left_get ..
  have sep (j : Fin (total s*8)) : (script s p).localPin ((raw s p).pin j)=none := by
    have off : (witness s p).localPin ((raw s p).pin j)=none := by
      simp [witness,raw,Product.left,Product.right,Layout.slice,Nat.not_le_of_gt j.isLt]
    simp [script,Layout.inside,off]
  change (run (loadSpent s (raw s p) (script s p)) input).bind _=_
  rw [loadSpent_eq tx idx _ _ _ view sep]
  cases selected : tx.inputs[idx.toNat]? with
  | none => rfl
  | some i =>
    by_cases lengthOK : i.spent.script.length=p.candidate.script
    · simp only [lengthOK,guard,if_true,bind,Option.bind_some]
      let payload := (spent p).put a (scriptBits i.spent.script p.candidate.script)
      have patched : (script s p).put input (scriptBits i.spent.script p.candidate.script) =
          Product.pack (encode tx idx) (Product.pack payload scratch) := patchedPair (spent p) _ _ _ _
      change run ((witness s p).link _) ((script s p).put input _) = _
      rw [patched]
      exact runPair verify (encode tx idx) (Product.pack payload scratch)
    · simp [lengthOK,guard,failure]

set_option maxRecDepth 4096 in
theorem body_eq (tx : Host.Tx) (idx : UInt32) (p : PresentedFrame.Shape) (a : Frame (PresentedFrame.size p))
    (scratch : Frame (DirectoryMachine.size (PresentedDirectory.capacity p))) :
    let s := shape tx
    let input := Product.pack (encode tx idx) (Product.pack a scratch)
    run (body s p) input = do
      let inp ← tx.inputs[idx.toNat]?
      guard (inp.spent.script.length=p.candidate.script)
      let patched := (spent p).put a (scriptBits inp.spent.script p.candidate.script)
      let g ← run (PresentedDirectory.body p) (Product.pack patched scratch)
      return Product.pack (encode tx idx) g :=
  attach tx idx p a scratch (PresentedDirectory.body p)

end RegScript.NanoBase.TransactionEntry

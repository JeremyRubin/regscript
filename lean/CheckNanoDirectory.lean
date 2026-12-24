import RegScript.Nano.Directory.Machine
import RegScript.Nano.Directory.Spans

open RegScript RegScript.NanoBase
open DirectoryMachine

private def getWord (cap : Nat) (f : Frame (size cap)) (r : Row) : Nat :=
  (CandidateProbe.bits ((words cap r).get f)).toNat

private def putNat (cap : Nat) (f : Frame (size cap)) (r : Row) (v : Nat) :=
  (words cap r).put f (fun j => v.testBit j.val)

private def parse (cap : Nat) (bc : Body (size cap)) (ds : List UInt8) :
    Option (DirectorySpans.Plan × Nat) := do
  let wire := ds.map UInt8.toFin
  let (h,rest) ← Compute.readHeader wire
  let storage := (bytes cap).put (fun _ => true) fun i =>
    (ds[i.val/8]?.getD 255).toBitVec.getLsbD (i.val%8)
  let f := putNat cap (putNat cap (putNat cap storage live ds.length) position (wire.length-rest.length)) banks h.banks
  let out ← runVector bc (Vector.ofFn (putNat cap f routines h.routines))
  let w := getWord cap (readVector out)
  let slots := (List.finRange 64).take (w banks) |>.map fun i =>
    ReleaseDirectory.Bank.mk (w (bankRow i 0)) (w (bankRow i 1)) (w (bankRow i 2)) (w (bankRow i 3)) (w (bankRow i 4))
  let spans := (List.finRange 255).take (w routines) |>.map fun i =>
    DirectorySpans.Span.mk (w (routineRow i 0)) (w (routineRow i 1))
  let entries := (List.finRange 255).take (w routines) |>.map fun i =>
    let prev : Fin 255 := ⟨i.val-1,by have := i.isLt; omega⟩
    let alias := i.val != 0 && w (routineRow i 0) == w (routineRow prev 0)
    ReleaseDirectory.Descriptor.mk (if alias then 0 else w (routineRow i 1)) (w (arityRow i)) (w (returnsRow i))
  return (⟨h,slots,w arena,spans,⟨w position,w mainSize⟩,entries⟩,w charge)

def main : IO Unit := do
  let tests : List (List UInt8) := [
    [0], [8,16,40], [8,30,40], [8,31,15,40], [8,31,255,255,127,40],
    [8,31,33,40], [8,31,240,5,0,40], [8,31,240,7,0,40],
    [8,31], [8,31,14,40], [8,31,240,5], [8,31,240,5,128,40],
    [8,0], [16,16,2,40], [24,16,15,33,15,240,5,0,40],
    [1,129,32,1], [1,129,224,63,1], [2,129,224,63,1,129,32,1],
    [0,0,32],[0,0],[0,1,1,40],[0,1,1],[0,1,0,40],[0,2,1,2,40,41,42,43],
    [0,3,1,0,0,40,43],[0,4,1,0,1,0,40,41,43],
    [1,0,1,0,32],[1,1,0,0,32],[1,1,2,0,32],[1,137,4,2,0,32],
    [1,255,127,2,0,32],[1,1,255,255,255,255,15,0],[1,128,0,1,0],
    [0,128,2],[0,128],[0,128,0],[128,2,0,32],[2,1,1,2,2,1,2,40,41,51]]
  let cap := 10
  let code := body cap
  for xs in tests do
    let got := parse cap code xs
    let expected := DirectorySpans.parse (xs.map UInt8.toFin)
    unless got == expected do throw (IO.userError s!"mismatch {xs}: {repr got}; expected {repr expected}")
  IO.println s!"{tests.length} directory circuits matched, including dirty tails, descriptors, spans and charges"

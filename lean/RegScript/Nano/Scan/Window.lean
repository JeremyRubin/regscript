import RegScript.Nano.Program.CompiledScan
import RegScript.Nano.Circuit.CircuitWord
import RegScript.Nano.Circuit.Wiring

namespace RegScript.NanoBase.ScanWindow
open Std.Tactic.BVDecide CompiledScan Compile

def bytes (v : BitVec w) (bitOffset n : Nat) : Vector UInt8 n :=
  Vector.ofFn fun i => ⟨v.extractLsb' (bitOffset+8*i.val) 8⟩

private abbrev width (p : Circuit.WordProgram w) (n : Nat) (d : ReleaseControl.Depth) :=
  p.size + Interval.rows n d * 8

private def source (p : Circuit.WordProgram w) (n : Nat) (d : ReleaseControl.Depth) :
    Layout p.size (width p n d) := .slice 0 (by unfold width; omega)
private def dest (p : Circuit.WordProgram w) (n : Nat) (d : ReleaseControl.Depth) :
    Layout (Interval.rows n d * 8) (width p n d) := .slice p.size (by unfold width; omega)

private def lane (p : Circuit.WordProgram w) (n start : Nat) (j : Fin k) : Source p.size :=
  if h : j.val < 8*n ∧ start+j.val < w then .pin (p.output ⟨start+j.val,h.2⟩) else .literal false

/-- Run the producer, feed a byte interval of its output pins straight
to the scanner, and retain both results in the same physical frame. -/
def body (p : Circuit.WordProgram w) (bitOffset n : Nat) (d : ReleaseControl.Depth) : Body (width p n d) :=
  let src := source p n d
  let dst := dest p n d
  .seq (src.link p.body) (.seq (src.load dst (lane p n bitOffset) (List.finRange _))
    (dst.link (Interval.program n d)))

def input (p : Circuit.WordProgram w) (n : Nat) (d : ReleaseControl.Depth) (a : BVExpr.Assignment) :=
  (source p n d).put (fun _ => false) (p.input a)

def output (p : Circuit.WordProgram w) (n : Nat) (d : ReleaseControl.Depth) (f : Frame (width p n d)) :=
  (p.read ((source p n d).get f), Interval.read n d ((dest p n d).get f))

private theorem apart (p : Circuit.WordProgram w) (n : Nat) (d : ReleaseControl.Depth) (i : Fin p.size) :
    (dest p n d).localPin ((source p n d).pin i) = none := by
  simp [source, dest, Layout.slice, Nat.not_le_of_gt i.isLt]

private theorem input_lanes (p : Circuit.WordProgram w) (n start : Nat) (d : ReleaseControl.Depth)
    (f : Frame p.size) :
    (fun j : Fin (Interval.rows n d * 8) => (lane p n start j).read f) =
      pack (bits fun r => (bytes (p.read f) start n).toArray[r.val]?.getD 0) := by
  funext j
  let row := j.val / 8
  let bit := j.val % 8
  have bitLt : bit < 8 := Nat.mod_lt _ (by decide)
  have rowBit : 8*row+bit = j.val := Nat.div_add_mod j.val 8
  by_cases inRow : row < n
  · have inData : j.val < 8*n := by omega
    have get : (bytes (p.read f) start n).toArray[row]?.getD 0 =
        UInt8.ofBitVec ((p.read f).extractLsb' (start+8*row) 8) := by simp [bytes, inRow]
    change (lane p n start j).read f = ((bytes (p.read f) start n).toArray[row]?.getD 0).toBitVec.getLsbD bit
    rw [get]
    simp only [BitVec.getLsbD_extractLsb', bitLt, decide_true, Bool.true_and]
    rw [show start+8*row+bit = start+j.val by omega]
    by_cases pin : start+j.val < w
    · simp only [lane, inData, pin, and_self, dite_true, Source.read]
      exact (Circuit.read_bit p f ⟨_,pin⟩).symm
    · simp [lane, pin, Source.read, BitVec.getLsbD_of_ge _ _ (Nat.le_of_not_lt pin)]
  · have off : ¬j.val < 8*n := by omega
    change (lane p n start j).read f = ((bytes (p.read f) start n).toArray[row]?.getD 0).toBitVec.getLsbD bit
    simp [lane, off, Source.read, bytes, inRow]

theorem body_eq (e : BVExpr w) (start n : Nat) (d : ReleaseControl.Depth) (a : BVExpr.Assignment) :
    let p := Circuit.wordProgram e
    (run (body p start n d) (input p n d a)).map (output p n d) =
      some (e.eval a, Interval.scan (bytes (e.eval a) start n).toList d) := by
  let p := Circuit.wordProgram e
  let src := source p n d
  let dst := dest p n d
  let initial : Frame (width p n d) := fun _ => false
  have comp := Circuit.wordProgram_eq e a
  change (run p.body (p.input a)).map p.read = _ at comp
  cases done : run p.body (p.input a) with
  | none => simp [done] at comp
  | some sf =>
    have value : p.read sf = e.eval a := by simpa [done] using comp
    change (run (.seq (src.link p.body) (.seq (src.load dst (lane p n start) (List.finRange _))
      (dst.link (Interval.program n d)))) (src.put initial (p.input a))).map _ = _
    rw [run, ← Layout.link_put, done, Option.map_some, Option.bind_some, run,
      Layout.load_all src dst (apart p n d), Option.bind_some, Layout.get_put, input_lanes p n start d sf, value,
      ← Layout.link_put]
    let bs := bytes (e.eval a) start n
    let file : File (Interval.rows n d) := fun r => bs.toArray[r.val]?.getD 0
    have scan := Interval.run_bytes bs d
    change (run (Interval.program n d) (pack (bits file))).map (Interval.read n d) = _ at scan
    cases next : run (Interval.program n d) (pack (bits file)) with
    | none => simp [next] at scan
    | some df =>
      have result : Interval.read n d df = Interval.scan bs.toList d := by simpa [next] using scan
      have unchanged : src.get (dst.put (src.put initial sf) df) = sf := by
        funext i
        change (dst.put (src.put initial sf) df) (src.pin i) = _
        simp [Layout.put, show dst.localPin (src.pin i) = none from apart p n d i, Layout.read_pin]
      rw [Option.map_some, Option.map_some]
      change some (p.read (src.get _), Interval.read n d (dst.get _)) = _
      rw [unchanged, Layout.get_put, result, value]

end RegScript.NanoBase.ScanWindow

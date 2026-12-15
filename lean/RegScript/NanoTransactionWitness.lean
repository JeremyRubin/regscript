import RegScript.NanoTransactionEntry

namespace RegScript.NanoBase.TransactionEntry
open TransactionFields

private theorem patch (a : Layout v s) (b : Layout w v) (c : Layout k w) (f : Frame s)
    (g : Frame v) (h : Frame w) (x y : Frame k) (extra : Frame t) :
    ((((Product.left s t).inside a).inside b).inside c).put
      (Product.pack (a.put f (b.put g (c.put h x))) extra) y =
      Product.pack (a.put f (b.put g (c.put h y))) extra := by
  simp only [Layout.inside_put,Layout.inside_get,Product.left_get,Layout.get_put,Layout.put_put,Product.left_put]

theorem fill (length : Nat) (stream item control : Bytes) (annex : Option Bytes) (old new : Frame (8*length)) :
    let p := PresentedFrame.forWidth length stream item control annex
    (spent p).put (PresentedFrame.inputWith length old stream item control annex) new =
      PresentedFrame.inputWith length new stream item control annex := by
  exact patch _ _ _ _ _ _ _ _ _

private theorem shape_bits (xs : Bytes) : scriptBits xs xs.length =
    (fun q => Auth.Symbol.bitAt ⟨xs.toArray⟩ q.val) := by
  funext q
  have fit : q.val/8<xs.length := by have := q.isLt; omega
  have arr : (⟨xs.toArray⟩ : ByteArray)[q.val/8]?=some xs[q.val/8] := by
    rw [getElem?_pos _ _ (by simpa [ByteArray.size] using fit)]; exact congrArg some (List.getElem_toArray ..)
  simp only [scriptBits,Auth.Symbol.bitAt,arr,List.getElem?_eq_getElem fit,Option.getD_some]
  rfl

/-- The public witness-side input consists of stream, item, control and
optional annex. The spent script has no separate caller-provided value. -/
def input (tx : Host.Tx) (idx : UInt32) (stream item control : Bytes) (annex : Option Bytes) :=
  let p := PresentedFrame.forWidth 34 stream item control annex
  let a : Frame (PresentedFrame.size p) := PresentedFrame.inputWith 34 (fun _ => false) stream item control annex
  Product.pack (encode tx idx) (Product.pack a (fun _ : Fin (DirectoryMachine.size (PresentedDirectory.capacity p)) => false))

set_option maxRecDepth 4096 in
theorem public_eq (tx : Host.Tx) (idx : UInt32) (stream item control : Bytes) (annex : Option Bytes) :
    let s := shape tx
    let p := PresentedFrame.forWidth 34 stream item control annex
    run (body s p) (input tx idx stream item control annex) = (do
      let i ← tx.inputs[idx.toNat]?
      if i.spent.script.length=34 then
        let slots := scriptBits i.spent.script 34
        let verified ← run (PresentedDirectory.body p) (Product.pack (PresentedFrame.inputWith 34 slots stream item control annex)
          (fun _ : Fin (DirectoryMachine.size (PresentedDirectory.capacity p)) => false))
        return Product.pack (encode tx idx) verified
      else none) := by
  let p := PresentedFrame.forWidth 34 stream item control annex
  let a : Frame (PresentedFrame.size p) := PresentedFrame.inputWith 34 (fun _ => false) stream item control annex
  have connected := body_eq tx idx p a (fun _ => false)
  apply connected.trans
  apply congrArg (tx.inputs[idx.toNat]?).bind
  funext i
  have width : p.candidate.script=34 := rfl
  by_cases ok : i.spent.script.length=34
  · simp only [width,ok,guard,if_true,bind]
    have patch := fill 34 stream item control annex (fun _ => false) (scriptBits i.spent.script 34)
    change (run (PresentedDirectory.body p) (Product.pack ((spent p).put a _) _)).bind _ = _
    erw [patch]
  · simp [width,ok,guard,failure]

private theorem preserve {a : Option α} {b : Option β} {P : α → β → Prop} {Q : γ → β → Prop}
    (same : Option.Rel P a b) (emit : α → γ) (view : ∀ x y,P x y → Q (emit x) y) :
    Option.Rel Q (a.bind (fun x => some (emit x))) b := by
  cases same with | none => exact .none | some h => exact .some (view _ _ h)

def describes (s : Shape) (p : PresentedFrame.Shape) (f : Frame (size s p))
    (r : ReleaseHost.Envelope × DirectorySpans.Plan × Nat) : Prop :=
  let g := (witness s p).get f
  PresentedFrame.observe p ((PresentedDirectory.source p).get g)=some r.1 ∧
    DirectoryMachine.Reports (r.1.program.map UInt8.toFin) r.2.1.header
      (DirectoryMachine.state (PresentedDirectory.capacity p) ((PresentedDirectory.directory p).get g)) r.2

set_option maxRecDepth 4096 in
set_option maxHeartbeats 750000 in
private theorem selected_layout (tx : Host.Tx) (idx : UInt32) (script stream item control : Bytes) (annex : Option Bytes)
    (n : Nat) (eq : script.length=n) :
    let p := PresentedFrame.forWidth n stream item control annex
    Option.Rel (describes (shape tx) p)
      ((run (PresentedDirectory.body p) (Product.pack
        (PresentedFrame.inputWith n (scriptBits script n) stream item control annex) (fun _ => false))).bind
          (fun g => some (Product.pack (encode tx idx) g)))
      (do let e ← PresentedFrame.frame script stream item control annex
          let (plan,k) ← DirectoryPosition.parse (e.program.map UInt8.toFin)
          return (e,plan,k)) := by
  subst n
  let p := PresentedFrame.shape script stream item control annex
  have src := PresentedDirectory.input_layout script stream item control annex
    (fun _ : Fin (DirectoryMachine.size (PresentedDirectory.capacity p)) => false)
  have wired : PresentedFrame.inputWith script.length (scriptBits script script.length) stream item control annex =
    PresentedFrame.input script stream item control annex := congrArg
      (fun v => PresentedFrame.inputWith script.length v stream item control annex) (shape_bits script)
  dsimp only
  erw [wired]
  let emit (x : Frame (PresentedDirectory.size p)) := Product.pack (encode tx idx) x
  have view (x : Frame (PresentedDirectory.size p)) (y : ReleaseHost.Envelope × DirectorySpans.Plan × Nat)
      (h : PresentedFrame.observe p ((PresentedDirectory.source p).get x)=some y.1 ∧
        DirectoryMachine.Reports (y.1.program.map UInt8.toFin) y.2.1.header (DirectoryMachine.state (PresentedDirectory.capacity p)
          ((PresentedDirectory.directory p).get x)) y.2) : describes (shape tx) p (emit x) y := by
    simpa only [describes,emit,witness,Product.right_get] using h
  exact preserve src emit view

set_option maxRecDepth 4096 in
/-- The authenticated envelope and complete directory now originate
from the transaction and witness alone, including the selected index. -/
theorem source (tx : Host.Tx) (idx : UInt32) (stream item control : Bytes) (annex : Option Bytes) :
    let p := PresentedFrame.forWidth 34 stream item control annex
    Option.Rel (describes (shape tx) p)
      (run (body (shape tx) p) (input tx idx stream item control annex))
      (do let i ← tx.inputs[idx.toNat]?
          guard (i.spent.script.length=34)
          let e ← PresentedFrame.frame i.spent.script stream item control annex
          let (plan,k) ← DirectoryPosition.parse (e.program.map UInt8.toFin)
          return (e,plan,k)) := by
  dsimp only
  erw [public_eq]
  cases found : tx.inputs[idx.toNat]? with
  | none => exact .none
  | some i =>
    by_cases good : i.spent.script.length=34
    · simp only [good,if_true,bind,guard,Option.bind_some]
      exact selected_layout tx idx i.spent.script stream item control annex 34 good
    · simp [good,guard,failure]


end RegScript.NanoBase.TransactionEntry

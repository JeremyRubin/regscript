import RegScript.Nano.Ordinary.Projection
import RegScript.Nano.Ordinary.Funding

set_option maxRecDepth 8192

namespace RegScript.NanoBase.OrdinaryFrame
open CandidateProbe OperandFrame ReleaseMachine

def prepared (op : OrdinaryRow.Op) (g : Frame (width op)) (s : Frame n) (x y : Transfer n) (meter : Frame 128) :=
  let a := (left op).put g (materialize s x)
  (old op).put (if OrdinaryRow.binary op then (right op).put a (materialize s y) else a) meter

private theorem keep (a : Layout k m) (b : Layout w m) (apart : before a b) (f : Frame m) (v : Frame w) :
    a.get (b.put f v)=a.get f := by funext i;simp [Layout.get,Layout.put,apart i]

private theorem endBefore (start x stop y n : Nat) (hx : start+x≤n) (hy : stop+y≤n) (ok : start+x≤stop) :
    before (Layout.slice start hx) (Layout.slice stop hy) := by
  intro i;have := i.isLt;simp [Layout.slice];omega

private theorem stagedLeft (op : OrdinaryRow.Op) (g : Frame (width op)) (s : Frame n) (x y : Transfer n) (meter : Frame 128) :
    (left op).get (prepared op g s x y meter)=materialize s x := by
  rw [prepared,keep (left op) (old op) (endBefore _ _ _ _ _ _ _ (by omega))]
  split
  · rw [keep (left op) (right op) (endBefore _ _ _ _ _ _ _ (by omega)),Layout.get_put]
  · rw [Layout.get_put]

private theorem stagedRight (op : OrdinaryRow.Op) (pair : OrdinaryRow.binary op=true) (g : Frame (width op))
    (s : Frame n) (x y : Transfer n) (meter : Frame 128) :
    (right op).get (prepared op g s x y meter)=materialize s y := by
  rw [prepared,keep (right op) (old op) (endBefore _ _ _ _ _ _ _ (by omega)),if_pos pair,Layout.get_put]

private def word (t : Frame TransferWidth) : Bytes :=
  ValueProgram.read (bits fun i : Fin Width => t ⟨i.val,by have := i.isLt;unfold TransferWidth;omega⟩)

private def charge (t : Frame TransferWidth) : Nat :=
  (bits (fun i : Fin 64 => t ⟨Width+i.val,by have := i.isLt;unfold TransferWidth;omega⟩)).toNat

private theorem word_eq (s : Frame n) (x : Transfer n) : word (materialize s x)=rowValue s x.1 := by
  unfold word;rw [transfer_row];exact ValueProgram.read_frame _

private theorem charge_eq (s : Frame n) (x : Transfer n) : charge (materialize s x)=x.2.toNat := by
  apply number_of _ _ _ x.2.toNat_lt
  intro i;exact transfer_charge s x i

private theorem rightWord (op : OrdinaryRow.Op) (v : Frame (width op)) :
    ValueProgram.read (bits fun i => (args op).get v (ports.right i))=word ((right op).get v) := by
  simp [word,args,ports,right,Layout.get,Layout.slice]

private theorem leftCharge (op : OrdinaryRow.Op) (v : Frame (width op)) :
    number ((args op).get v) ports.leftCost=charge ((left op).get v) := by
  simp [number,charge,args,ports,left,Layout.get,Layout.slice]

private theorem rightCharge (op : OrdinaryRow.Op) (v : Frame (width op)) :
    number ((args op).get v) ports.rightCost=charge ((right op).get v) := by
  simp [number,charge,args,ports,right,Layout.get,Layout.slice,Nat.add_assoc]

private theorem meterBits (op : OrdinaryRow.Op) (v : Frame (width op)) :
    (fun i => (args op).get v (ports.counters i))=(old op).get v := by
  funext i;simp [args,ports,old,Layout.get,Layout.slice]

theorem invocation (op : OrdinaryRow.Op) (g : Frame (width op)) (s : Frame n) (x y : Transfer n) (meter : Frame 128)
    (st : State) (oldMeter : ExecMeter.unpack (bits meter)=ExecMeter.ofState st) (bound : st.remaining<2^32)
    (hx : (rowValue s x.1).length≤520) (hy : OrdinaryRow.binary op=true → (rowValue s y.1).length≤520) :
    let b := if OrdinaryRow.binary op then rowValue s y.1 else []
    (run (calculate op) (prepared op g s x y meter)).map (observed op) =
      if OrdinaryRow.valid op (rowValue s x.1) then
        (OrdinaryRow.payment op st (rowValue s x.1) b x.2.toNat (if OrdinaryRow.binary op then y.2.toNat else 0)).map
          (fun t => (ExecMeter.ofState t,OrdinaryRow.result op (rowValue s x.1) b)) else none := by
  let v := prepared op g s x y meter
  let f := (args op).get v
  have l := stagedLeft op g s x y meter
  have X : ValueProgram.read (bits fun i => f (ports.left i))=rowValue s x.1 := by
    change word ((left op).get v)=_;rw [l,word_eq]
  have Y (pair : OrdinaryRow.binary op=true) : ValueProgram.read (bits fun i => f (ports.right i))=rowValue s y.1 := by
    unfold f v;rw [rightWord,stagedRight op pair,word_eq]
  have C : number f ports.leftCost=x.2.toNat := by unfold f v;rw [leftCharge,l,charge_eq]
  have D (pair : OrdinaryRow.binary op=true) : number f ports.rightCost=y.2.toNat := by
    unfold f v;rw [rightCharge,stagedRight op pair,charge_eq]
  have M : ExecMeter.unpack (bits fun i => f (ports.counters i))=ExecMeter.ofState st := by
    unfold f v;rw [meterBits,prepared,Layout.get_put,oldMeter]
  dsimp only
  rw [calculated op v (X.symm ▸ hx) (fun pair => (Y pair).symm ▸ hy pair)]
  apply OrdinaryRow.receipt op ports f st _ _ _ _ M X _ C _ bound
  · split <;> first | apply Y (by assumption) | rfl
  · split <;> first | apply D (by assumption) | rfl

end RegScript.NanoBase.OrdinaryFrame

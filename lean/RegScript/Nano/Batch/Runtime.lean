import RegScript.Nano.Batch.Peek
import RegScript.Nano.Batch.Policy

namespace RegScript.NanoBase.WalkBatch
open OperandFrame ReleaseBatch ControlBranch CandidateProbe

def debit (e : Effects σ) (fuel dispatch : Nat) (st : σ) :=
  (e.debit fuel st).map (fun paid => if dispatch=0 then paid else e.dispatch paid)

/-- All input ports remain live after an argument write, cursor move
or callee invocation. Only the meter must preserve the pending source
row, since the copy follows the debit. -/
structure Runtime (p : Ports n m bs cs) (fee : Fee m) (call : Invoke m)
    (e : Effects σ) (rel : Frame m → σ → Prop) (d : ReleaseControl.Directory) (code : Bytes) : Prop where
  valid : BatchPolicy.Valid d
  inputStore : before p.source p.state
  encoded : ∀ f st, rel f st → UlebSelect.Encoded p.bytes (p.source.get f) code
  arity : ∀ f st, rel f st → ∀ j : Fin 255, ∀ a, d.arities[j.val]?=some a →
    TapeInvocation.readWord f (p.arity j)=a
  counts : ∀ f st, rel f st → ∀ j : Fin 64, ∀ b, d.banks[j.val]?=some b →
    TapeInvocation.readWord f (p.counts j)=b.cursorCount
  charge : ∀ f st fuel dispatch,rel f st → fuel<2^32 → dispatch≤1 →
    Option.Rel (fun g t => rel g t ∧ ∀ c:BankCell bs cs,(c.row p).get g=(c.row p).get f)
      (run (fee fuel dispatch) f) (debit e fuel dispatch st)
  write : ∀ f st (dst : Fin 15) row,rel f st → (BankProgram.decodeRow 520 row).length≤520 →
    Option.Rel rel (some ((reg p dst).put f row)) (e.write dst.val (BankProgram.decodeRow 520 row) st)
  peek : ∀ f st id age,rel f st →
    (cellAt p f id (age:Nat)).map (fun c => valueOf (c.row p) f)=e.peek id age st
  cursor : ∀ f st sel v, rel f st → (sel-1)/2<d.cursorBanks.length →
    ∀ k, eval (WalkBank.cursor p.state sel v k) f =
      (e.move sel v st).bind (fun (age,_) => eval (k age) (WalkBank.moved p.state sel age f))
  moved : ∀ f st sel v age t,rel f st → (sel-1)/2<d.cursorBanks.length → e.move sel v st=some (age,t) →
    age<2^32 ∧ rel (WalkBank.moved p.state sel age f) t
  invoke : ∀ f st id, rel f st → id<d.routines.length →
    Option.Rel rel (eval (call id) f) (e.call id st)

theorem debit_zero (e : Effects σ) (n : Nat) (st : σ) : debit e n 0 st=e.debit n st := by
  simp [debit]

variable {p : Ports n m bs cs} {fee : Fee m} {call : Invoke m} {e : Effects σ}
  {rel : Frame m → σ → Prop} {d : ReleaseControl.Directory} {code : Bytes}

theorem Runtime.literal (model : Runtime p fee call e rel d code) (f : Frame m) (st : σ)
    (held : rel f st) (dst : Fin 15) (start len : Nat) (wire : Bytes) (seg : Section code start wire)
    (fits : len≤520) (size : len≤wire.length) :
    Option.Rel rel (eval (WalkBatch.literal p fee dst start len) f)
      (load e d.cursorBanks dst.val st (.literal (wire.take len))) := by
  have room := seg.extent
  have charge := model.charge f st (1+(len+7)/8) 0 held (by omega) (by decide)
  rw [debit_zero] at charge
  simp only [WalkBatch.literal,eval,load,bind,Option.bind_some,List.length_take,Nat.min_eq_left size]
  apply LoopOrdinal.bind charge
  intro g t pay
  have outside : before p.source (reg p dst) := outside_embedding p.state ((StoreFrame.store bs cs).register dst) _ model.inputStore
  rw [Layout.load_all _ _ outside,LiteralRow.pins_eq _ _ code (model.encoded g t pay.1) _ _ fits (by omega),
    seg.take len size]
  have value : BankProgram.decodeRow 520 (BankProgram.encodeValue 520 (wire.take len)) = wire.take len :=
    BankProgram.decode_encode 520 _ (by simp;omega) (by simp;omega)
  have ok := model.write g t dst (BankProgram.encodeValue 520 (wire.take len)) pay.1 (by rw [value];simp;omega)
  rwa [value] at ok

private theorem copy_eq (p : Ports n m bs cs) (fee : Fee m) (dst : Fin 15) (id age : Nat)
    (f : Frame m) (small : age<2^32) :
    eval (copyValue p fee dst id age) f =
      (cellAt p f id age).bind fun c =>
        (run (fee (1+((valueOf (c.row p) f).length+7)/8) 0) f).bind fun g =>
          some ((reg p dst).put g ((c.row p).get g)) := by
  by_cases haveAge : age<cs
  · have cap : 0≤(age:Int) ∧ (age:Int)≤(min (cs-1) (2^32-1) : Nat) := by omega
    rw [copyValue,dif_pos haveAge,cellAt,if_pos cap]
    simp only [Int.toNat_natCast,dif_pos haveAge]
    by_cases haveId : id<bs
    · let c : BankCell bs cs := ⟨⟨id,haveId⟩,⟨age,haveAge⟩⟩
      have apart : before (c.row p) (reg p dst) :=
        embedding_before p.state _ _ (before_symm _ _ (StoreFrame.register_slot_before dst c.bank c.age))
      have loaded (g : Frame m) :
          run ((c.row p).load (reg p dst) (fun i => .pin i) (List.finRange _)) g =
            some ((reg p dst).put g ((c.row p).get g)) := Layout.load_all _ _ apart _ g
      rw [dif_pos haveId,dif_pos haveId]
      change eval (.branch (p.state.pin (StoreFrame.bank c.bank cs).present)
        (.branch ((c.row p).pin live) (.word (rowSize (c.row p).pin) 520 (fun len =>
          (Plan.action (fee (1+(len+7)/8) 0)).seq
            (.action ((c.row p).load (reg p dst) (fun i => .pin i) (List.finRange _))))) stop) stop) f =
          (if f (p.state.pin (StoreFrame.bank c.bank cs).present) && f ((c.row p).pin live) &&
            decide (TapeInvocation.readWord f (rowSize (c.row p).pin)≤520) then some c else none).bind _
      have width := value_length (c.row p) f
      change TapeInvocation.readWord f (rowSize (c.row p).pin) = _ at width
      simp only [eval,stop,run,Bool.and_eq_true,decide_eq_true_eq,loaded]
      unfold TapeInvocation.readWord at width ⊢
      rw [width]
      cases present : f (p.state.pin (StoreFrame.bank c.bank cs).present) <;>
        cases active : f ((c.row p).pin live) <;>
        by_cases len : (valueOf (c.row p) f).length≤520 <;>
        simp only [len,Bool.false_eq_true,true_and,false_and,and_false,if_true,if_false] <;> rfl
    · simp [haveId,stop,eval,run]
  · rw [copyValue,dif_neg haveAge,cellAt]
    split
    · simp [haveAge,stop,eval,run]
    · rfl

theorem Runtime.copy (model : Runtime p fee call e rel d code) (f : Frame m) (st : σ)
    (held : rel f st) (dst : Fin 15) (id age : Nat) (small : age<2^32) :
    Option.Rel rel (eval (copyValue p fee dst id age) f)
      ((e.peek id age st).bind (fun v => (e.debit (1+(v.length+7)/8) st).bind (e.write dst.val v))) := by
  rw [copy_eq _ _ _ _ _ _ small,←model.peek f st id age held]
  cases got : cellAt p f id age with
  | none => exact .none
  | some c =>
    have fit : (valueOf (c.row p) f).length≤520 := by
      rw [←value_length]
      unfold cellAt at got
      split at got <;> try contradiction
      split at got <;> try contradiction
      split at got <;> try contradiction
      dsimp only at got
      split at got <;> try contradiction
      rename_i good
      cases got
      simp only [Bool.and_eq_true,decide_eq_true_eq] at good
      exact good.2
    have charge := model.charge f st (1+((valueOf (c.row p) f).length+7)/8) 0 held (by omega) (by decide)
    rw [debit_zero] at charge
    simp only [Option.bind_some,Option.map_some]
    apply LoopOrdinal.bind charge
    intro g t paid
    rw [paid.2 c]
    exact model.write g t dst _ paid.1 fit

end RegScript.NanoBase.WalkBatch

import RegScript.Nano.Ordinary.Commit

namespace RegScript.NanoBase.OrdinaryFrame
open CandidateProbe OperandFrame ReleaseMachine

private theorem join {x : Option α} {y : Option β} (p : α → γ) (q : β → γ) (act : α → Option δ)
    (obs : δ → ε) (step : β → Option ε) (match_ : x.map p=y.map q)
    (agrees : ∀ a b, x=some a → y=some b → p a=q b → (act a).map obs=step b) :
    (x.bind act).map obs=y.bind step := by
  cases x <;> cases y <;> simp_all

private theorem afterRow (op : OrdinaryRow.Op) (bs cs : Nat) (stack : 0<bs) (store : Layout (StoreFrame.size bs cs) m)
    (temp : Layout (width op) m) (off : before store temp) (f : Frame m) (st : State)
    (dst : Nat) (x y : Transfer (StoreFrame.size bs cs))
    (stored : StoreHolds (StoreFrame.store bs cs) (store.get f) st)
    (meter : ExecMeter.unpack (bits ((StoreFrame.counters bs cs).get (store.get f)))=ExecMeter.ofState st)
    (wire : number (store.get f) (StoreFrame.instructionByte bs cs 3)=dst) (bound : st.remaining<2^32)
    (left : (rowValue (store.get f) x.1).length≤520)
    (right : OrdinaryRow.binary op=true → (rowValue (store.get f) y.1).length≤520) :
    let s := store.get f
    let fee := if OrdinaryRow.binary op then y.2.toNat else 0
    let a := rowValue s x.1
    let b := if OrdinaryRow.binary op then rowValue s y.1 else []
    ((run (calculate op) (prepared op (temp.get f) s x y ((StoreFrame.counters bs cs).get s))).bind
      (commit op bs cs stack store temp f)).map (observation op bs cs stack store temp st) =
      (pay st x.2.toNat fee).bind (OrdinaryRow.publish op dst a b) := by
  dsimp only
  let s := store.get f
  let a := rowValue s x.1
  let b := if OrdinaryRow.binary op then rowValue s y.1 else []
  let l := x.2.toNat
  let r := if OrdinaryRow.binary op then y.2.toNat else 0
  let graph := run (calculate op) (prepared op (temp.get f) s x y ((StoreFrame.counters bs cs).get s))
  let paid := OrdinaryRow.approved op st a b l r
  rw [←OrdinaryRow.publish_eq]
  have pair := invocation op (temp.get f) s x y _ st meter bound left right
  have receipt : graph.map (observed op)=paid.map (fun t => (ExecMeter.ofState t,OrdinaryRow.result op a b)) := by
    change _=if OrdinaryRow.valid op a then _ else _ at pair
    unfold paid OrdinaryRow.approved
    rw [pair]; split <;> rfl
  apply join _ _ _ _ _ receipt
  intro u t _ accepted result
  have funding : OrdinaryRow.payment op st a b l r=some t := by
    unfold paid OrdinaryRow.approved at accepted;split at accepted <;> first | assumption | contradiction
  obtain ⟨recovered,reg,banks⟩ := OrdinaryRow.fields op st t a b l r bound funding
  have c := congrArg Prod.fst result
  have v := congrArg Prod.snd result
  change ExecMeter.unpack (bits ((next op).get u))=ExecMeter.ofState t at c
  change valueOf (row op) u=OrdinaryRow.result op a b at v
  rw [committed op bs cs stack store temp off f u st t dst (c.symm ▸ recovered)
    (ArithmeticCall.preservedStore stored t reg banks) wire,v]
  rfl

/-- Complete the physical source reads, metered ALU and destination on
an existing caller, including aliased register and bank-zero writes. -/
theorem instruction (op : OrdinaryRow.Op) (bs cs : Nat) (short : 8≤bs) (store : Layout (StoreFrame.size bs cs) m)
    (temp : Layout (width op) m) (off : before store temp) (f : Frame m) (st : State) (dst : Nat) (ords : List Nat)
    (x y : UInt8) (tail : Bytes)
    (stored : StoreHolds (StoreFrame.store bs cs) (store.get f) st)
    (meter : ExecMeter.unpack (bits ((StoreFrame.counters bs cs).get (store.get f)))=ExecMeter.ofState st)
    (ordinal : (if (store.get f) (StoreFrame.ordinalPresent bs cs) then some (number (store.get f) (StoreFrame.ordinal bs cs)) else none)=ords.head?)
    (wire : number (store.get f) (StoreFrame.instructionByte bs cs 3)=dst)
    (lx : number (store.get f) (StoreFrame.instructionByte bs cs 1)=x.toNat)
    (ry : OrdinaryRow.binary op=true → number (store.get f) (StoreFrame.instructionByte bs cs 2)=y.toNat)
    (bound : st.remaining<2^32) (code : st.code=x::(if OrdinaryRow.binary op then y::tail else tail))
    (lengths : ∀ (tag : Fin 16) (q : Transfer (StoreFrame.size bs cs)),
      selected ((StoreFrame.store bs cs).reader short (StoreFrame.instructionByte bs cs tag)
        (StoreFrame.ordinalPresent bs cs) (StoreFrame.ordinal bs cs)) (store.get f)=some q →
      (rowValue (store.get f) q.1).length≤520) :
    (run (body op bs cs short store temp) f).map (observation op bs cs (by omega) store temp {st with code:=tail}) =
      OrdinaryRow.release op ords dst st := by
  let p := ArithmeticCall.args bs cs short
  let s := store.get f
  let t := {st with code:=tail}
  have left : Holds p.left s st ords.head? := stored.reader _ short _ _ _ ords.head? ordinal
  have right : Holds p.right s st ords.head? := stored.reader _ short _ _ _ ords.head? ordinal
  rw [←OrdinaryRow.afterInputs_eq op p.left p.right s st ords dst x y tail left right lx ry code,
    fired op bs cs short store temp f off]
  have after_ (a b : Transfer (StoreFrame.size bs cs)) (ha : selected p.left s=some a)
      (hb : OrdinaryRow.binary op=true → selected p.right s=some b) :=
    afterRow op bs cs (by omega) store temp off f t dst a b (ArithmeticCall.preservedStore stored t rfl rfl)
      meter wire bound (lengths 1 a ha) (fun pair => lengths 2 b (hb pair))
  simp only [transfers,OrdinaryRow.afterInputs,bind]
  change (((selected p.left s).bind _).bind _).map _=(selected p.left s).bind _
  cases L : selected p.left s with
  | none => rfl
  | some a =>
    by_cases two : OrdinaryRow.binary op=true
    · simp only [two,if_true,Option.bind_some]
      rw [←show s=store.get f from rfl,←show p=ArithmeticCall.args bs cs short from rfl]
      cases R : selected p.right s with
      | none => rfl
      | some b => simpa only [two,if_true,pure,Option.bind_some] using after_ a b L (fun _ => R)
    · simp only [if_neg two,Option.bind_some]
      simpa [two,t,s,pure,bind] using after_ a (constant [],0) L (fun h => False.elim (two h))

end RegScript.NanoBase.OrdinaryFrame

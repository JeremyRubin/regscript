import RegScript.Nano.Operand.Source

namespace RegScript.NanoBase.OperandFrame
open BankProgram ReleaseMachine

structure Holds (p : Inputs n cells) (f : Frame n) (st : State) (ord : Option Nat) : Prop where
  register : ∀ i, rowValue f (fromPins (p.register i)) = st.registers i
  ordinal : (if f p.ordinalPresent then some (number f p.ordinal) else none) = ord
  installed : ∀ id, f (p.bank id).present = (st.banks[id.val]?).isSome
  count : ∀ (id : Fin 8) (b : Bank), st.banks[id.val]? = some b → number f (p.bank id).count = b.values.length
  room : ∀ (id : Fin 8) (b : Bank), st.banks[id.val]? = some b → b.values.length ≤ cells
  occupied : ∀ (id : Fin 8) (b : Bank) (_exists : st.banks[id.val]? = some b) (age : Fin cells),
    f ((p.bank id).values age live) = decide (age.val < b.values.length)
  payload : ∀ (id : Fin 8) (b : Bank) (_exists : st.banks[id.val]? = some b) (age : Fin cells) (ok : age.val < b.values.length),
    rowValue f (fromPins ((p.bank id).values age)) = b.values.reverse[age.val]'(by simpa using ok)

def charged (f : Frame n) (st : State) (q : Transfer n) : Option (Bytes × State) :=
  (debit q.2.toNat st).map (fun r => (rowValue f q.1,r.2))

private theorem charged_free (f : Frame n) (st : State) (r : RowSource n) :
    charged f st (r,0) = some (rowValue f r,st) := by simp [charged,debit]

private theorem getLift (x : Option α) (st : State) :
    (liftM x : Op α) st = x.map (fun v => (v,st)) := by cases x <;> rfl
private theorem getPure (x : α) (st : State) : (pure x : Op α) st = some (x,st) := rfl
private theorem getFail (st : State) : (failure : Op α) st = none := rfl
private theorem getGuard (p : Prop) [Decidable p] (st : State) :
    (guard p : Op Unit) st = if p then some ((),st) else none := by by_cases ok : p <;> simp [guard,ok] <;> rfl

private theorem bankSlot_eq (p : Inputs n cells) (f : Frame n) (st : State) (ord : Option Nat)
    (ok : Holds p f st ord) (id : Fin 8) (b : Bank) (yes : st.banks[id.val]? = some b) (age : Nat) :
    ((bankSlot (p.bank id) age).eval f).bind (charged f st) = readBank id.val age st := by
  have bound := ok.room id b yes
  have spec : readBank id.val age st = (b.values.reverse[age]?).bind (fun v =>
      (debit (VM.units v.length) st).map (fun r => (v,r.2))) := by
    simp only [readBank,ReleaseMachine.peek,bank,BankStorage.peek,bind,StateT.bind,yes,Option.bind_some,getLift,getPure,show (pure (b,st) : Option (Bank × State)) = some (b,st) from rfl]
    cases b.values.reverse[age]? with
    | none => rfl
    | some v => simp only [Option.map_some,Option.bind_some]; cases debit (VM.units v.length) st <;> rfl
  rw [spec]
  by_cases room : age < cells
  · let i : Fin cells := ⟨age,room⟩
    rw [bankSlot,dif_pos room,Route.eval,ok.occupied id b yes i]
    by_cases present : age < b.values.length
    · have fit : number f (rowSize ((p.bank id).values i)) < 1024 := (CandidateProbe.bits _).isLt
      have val := ok.payload id b yes i present
      rw [if_pos (by simpa [i] using present),Route.eval,if_pos fit,Route.eval,Option.bind_some,
        getElem?_pos b.values.reverse age (by simpa using present),Option.bind_some]
      dsimp only [i] at val
      have amount : (VM.units (number f (rowSize ((p.bank id).values ⟨age,room⟩)))).toUInt64.toNat =
          VM.units (number f (rowSize ((p.bank id).values ⟨age,room⟩))) := by
        rw [UInt64.toNat_ofNat',Nat.mod_eq_of_lt (by dsimp only [i] at fit; unfold VM.units; omega)]
      simp only [charged]; rw [amount,size_eq,val]
    · rw [if_neg (by simpa [i] using present), Route.eval,Option.bind_none,getElem?_neg _ _ (by simpa using present),Option.bind_none]
  · rw [bankSlot,dif_neg room,Route.eval,Option.bind_none,getElem?_neg _ _ (by simp; omega),Option.bind_none]

private def ordinalSpec (id mode : Nat) (ord : Option Nat) : Op Bytes := do
  let index ← liftM ord
  let b ← bank id
  guard (index < b.values.length)
  readBank id (if mode=6 then index else b.values.length-1-index)

private theorem bankSource_eq (p : Inputs n cells) (f : Frame n) (st : State) (ord : Option Nat)
    (ok : Holds p f st ord) (id : Fin 8) (mode : Nat) :
    ((bankSource p id mode).eval f).bind (charged f st) =
      if mode ≤ 5 then readBank id.val mode st else ordinalSpec id.val mode ord st := by
  have presence := ok.installed id
  cases yes : st.banks[id.val]? with
  | none =>
    rw [yes] at presence
    simp only [bankSource,Route.eval,presence,Option.isSome_none,Bool.false_eq_true,if_false,Option.bind_none]
    split
    · simp [readBank,ReleaseMachine.peek,bank,bind,StateT.bind,yes]
    · cases ord <;> simp [ordinalSpec,bank,bind,StateT.bind,yes,getLift,getGuard]
  | some b =>
    rw [yes] at presence
    simp only [bankSource,Route.eval,presence,Option.isSome_some,if_true]
    by_cases direct : mode ≤ 5
    · rw [if_pos direct,if_pos direct]; exact bankSlot_eq _ _ _ _ ok _ _ yes _
    · rw [if_neg direct,if_neg direct,Route.eval]
      have count_eq := ok.count id b yes
      have room := ok.room id b yes
      have ord_eq := ok.ordinal
      cases isOrd : f p.ordinalPresent with
      | false =>
        simp [isOrd] at ord_eq
        rw [←ord_eq]
        simp [Route.eval,ordinalSpec,bind,StateT.bind,getLift,getGuard]
      | true =>
        simp [isOrd] at ord_eq
        rw [←ord_eq]
        simp only [if_true,Route.eval,count_eq,if_pos (show b.values.length < cells+1 by omega)]
        by_cases inside : number f p.ordinal < b.values.length
        · rw [if_pos inside,bankSlot_eq _ _ _ _ ok _ _ yes]
          simp [ordinalSpec,bank,bind,StateT.bind,yes,inside,getLift,getGuard]
        · simp [inside,ordinalSpec,bank,bind,StateT.bind,yes,getLift,getGuard]

private theorem const_eq (f : Frame n) (v : Bytes) (fits : v.length ≤ 520) : rowValue f (constant v) = v :=
  decode_encode 520 v fits fits

theorem selector_eq (p : Inputs n cells) (f : Frame n) (st : State) (ord : Option Nat)
    (ok : Holds p f st ord) (sel : UInt8) :
    ((selector p sel.toNat).eval f).bind (charged f st) = ReleaseMachine.source ord sel st := by
  let i := sel.toNat
  unfold selector ReleaseMachine.source
  by_cases reg : sel.toNat < 15
  · simp only [dif_pos reg,Route.eval,Option.bind_some,charged_free,ok.register]; rfl
  rw [dif_neg reg,dif_neg reg]
  by_cases small : 16 ≤ sel.toNat ∧ sel.toNat < 32
  · simp only [if_pos small,Route.eval,Option.bind_some,charged_free,const_eq f [(sel.toNat-16).toUInt8] (by simp)]; rfl
  rw [if_neg small,if_neg small]
  by_cases zero : 32 ≤ sel.toNat ∧ sel.toNat < 48
  · simp only [if_pos zero,Route.eval,Option.bind_some,charged_free,const_eq f (List.replicate (sel.toNat-32) 0) (by simp; omega)]; rfl
  rw [if_neg zero,if_neg zero]
  by_cases ordinal : sel.toNat=48
  · rw [if_pos ordinal,if_pos ordinal,Route.eval]
    have isOrd := ok.ordinal
    cases exists_ : f p.ordinalPresent <;> simp [exists_] at isOrd <;> rw [←isOrd] <;>
      simp [Route.eval,charged_free,ordinal_eq,bind,StateT.bind,getLift,getPure]
  rw [if_neg ordinal,if_neg ordinal]
  by_cases inbank : 64≤sel.toNat ∧ sel.toNat<128
  · rw [dif_pos inbank,bankSource_eq _ _ _ _ ok]
    change (if _ then _ else _) = ((guard (64≤sel.toNat ∧ sel.toNat<128) : Op Unit) st).bind _
    rw [getGuard,if_pos inbank,Option.bind_some]
    dsimp only; by_cases direct : sel.toNat % 8 ≤ 5 <;> simp only [direct,↓reduceIte] <;> rfl
  · simp [inbank,Route.eval,getGuard,bind,StateT.bind]

def delivered (out : Layout (Width+64) frame) (f : Frame frame) : Bytes :=
  decodeRow 520 fun i => f (out.pin ⟨i.val,by have : i.val < Width := i.isLt; omega⟩)

def cost (out : Layout (Width+64) frame) (f : Frame frame) :=
  number f fun i : Fin 64 => out.pin ⟨Width+i.val,by have := i.isLt; omega⟩

private theorem delivered_eq (out : Layout (Width+64) frame) (f : Frame frame) (s : Frame n) (q : Transfer n) :
    delivered out (out.put f fun i => (transfer q i).read s) = rowValue s q.1 := by
  unfold delivered rowValue
  congr 1; funext i
  simp only [Layout.put,out.read_pin,transfer,dif_pos i.isLt]

private theorem cost_eq (out : Layout (Width+64) frame) (f : Frame frame) (s : Frame n) (q : Transfer n) :
    cost out (out.put f fun i => (transfer q i).read s) = q.2.toNat := by
  apply number_of _ _ _ q.2.toNat_lt
  intro i
  simp [Layout.put,out.read_pin,transfer,Source.read,show ¬Width+i.val < Width by omega]

/-- Read the physical row and debit bits after executing the source
body. Applying the debit produces precisely the release state/result,
including a short budget or any invalid operand. -/
theorem source_release (p : Inputs n cells) (src : Layout n frame) (out : Layout (Width+64) frame)
    (f : Frame frame) (st : State) (ord : Option Nat) (sel : UInt8)
    (ok : Holds p (src.get f) st ord) (wire : number (src.get f) p.selector = sel.toNat)
    (apart : ∀ i, out.localPin (src.pin i) = none) :
    (run (source p src out) f).bind (fun g => (debit (cost out g) st).map (fun r => (delivered out g,r.2))) =
      ReleaseMachine.source ord sel st := by
  rw [source_eq _ _ _ _ apart,wire,←selector_eq p (src.get f) st ord ok sel]
  cases (selector p sel.toNat).eval (src.get f) with
  | none => rfl
  | some q => simp only [Option.map_some,Option.bind_some,delivered_eq,cost_eq,charged]

end RegScript.NanoBase.OperandFrame

import RegScript.Nano.Batch.Payload

namespace RegScript.NanoBase.WalkBatch
open ReleaseBatch ControlBranch CandidateProbe

private def valid (available : Nat) : Phase → Prop
  | .ready => True
  | .args id _ => id<available

abbrev Active (p : Ports n m bs cs) (rel : Frame m → σ → Prop) (ord available count : Nat) : VisitState m σ := fun ph k off f as s =>
  Context p rel ord ph k off f as s ∧ valid available ph ∧ as.length=count

private theorem validPhase (id dst k : Nat) {available : Nat} (live : id<available) : valid available (phase id dst k) := by
  unfold phase;split <;> first | trivial | exact live

private theorem finishCount {e : Effects σ} {ord id k a x} (done_ : finishStep e ord id k a=some x) : x.1=a.1 := by
  unfold finishStep at done_;split at done_
  · cases c : e.call id ord a.2 <;> simp_all <;> subst x <;> rfl
  · cases done_;rfl

private theorem openCount {e : Effects σ} {ord id k as st x} (done_ : openStep e ord id k as st=some x) : x.1=as := by
  unfold openStep at done_
  simp only [bind,Option.bind_eq_some_iff] at done_
  obtain ⟨t,_,ok⟩ := done_
  exact finishCount ok

private theorem loadCount {e : Effects σ} {banks ord id dst k arg as st x} (done_ : loadStep e banks ord id dst k arg as st=some x) :
    x.1.length=as.length := by
  unfold loadStep at done_
  simp only [bind,Option.bind_eq_some_iff,Prod.exists] at done_
  obtain ⟨ages,s,got,done_⟩ := done_
  have same := finishCount done_
  change x.1=ages at same
  rw [same]
  cases arg with
  | literal v =>
    simp [load,Option.bind_eq_some_iff] at got
    grind
  | fromBank index delta =>
    simp [load,Option.bind_eq_some_iff,guard] at got
    grind [List.length_set]

private theorem strengthen {x : Option α} {y : Option β} (h : Option.Rel r x y) (more : ∀ a b,y=some b → r a b → q a b) : Option.Rel q x y := by
  cases h with | none => exact .none | some found => exact .some (more _ _ rfl found)

/-- The three contiguous spans in the authenticated program suffice for
all physical record and argument steps, including bank IDs and arities. -/
structure Payload (code arities banks wire : Bytes) (arityStart bankStart first : Nat) : Prop where
  arityBytes : Section code arityStart arities
  bankBytes : Section code bankStart banks
  data : Section code first wire
  ids : arities.length≤255
  widths : ∀ a∈arities,a.toNat≤15

theorem Runtime.steps (p : Ports n m bs cs) (fee : Nat → Nat → Body m) (call : Nat → Layout 8 m → Plan m)
    (e : Effects σ) (rel : Frame m → σ → Prop)
    (ord arityStart bankStart first : Nat) (code arities banks wire : Bytes) (model : Runtime p fee call e rel arities.length)
    (payload : Payload code arities banks wire arityStart bankStart first)
    (encoded : ∀ f st,rel f st → UlebSelect.Encoded p.bytes (p.source.get f) code)
    (bound : first+wire.length<2^32) :
    VisitSteps p fee call arities banks wire e ord arityStart bankStart (first+wire.length) (Active p rel ord arities.length banks.length) := by
  let finish := first+wire.length
  have subsection_ (w : Bytes) (off : Nat) (suffix : w <:+ wire) (end_ : off+w.length=finish) : Section code off w := by
    have le := suffix.length_le
    have seg := payload.data.suffix suffix
    rwa [show first+(wire.length-w.length)=off by dsimp [finish] at end_;omega] at seg
  constructor
  case cursor => intro ph k off f as st h;exact h.1.2.1.cursor
  case header =>
    intro off f as st act w id rest arity suffix end_ read ar
    have h := act.1
    have seg  := subsection_ w off suffix end_
    obtain ⟨live,hit⟩ := List.getElem?_eq_some_iff.mp ar
    have count := payload.widths arity (List.mem_of_getElem? ar)
    have fits := (UlebWidth.width_eq read).2.1
    have curr := h.2.1.cursor
    have ready := h.2.1.selection
    change TapeInvocation.readWord f (byteCursor p.scratch).pin=off at curr
    change TapeInvocation.readWord f (destination p.scratch).pin=TapeInvocation.readWord f (argumentCount p.scratch).pin at ready
    rw [stage_eq _ _ _ _ _ _ _ _ _ _ (by omega),curr,if_pos rfl,ready,if_pos (Nat.le_refl _),if_pos rfl]
    have header_ := model.header p fee call e rel ord arityStart arities.length off finish id arity.toNat f as st w rest h payload.ids live live count bound read end_
      (fun j room => seg.pins p f code w off (encoded f st h.1) j (by omega))
      ((congrArg UInt8.toNat (payload.arityBytes.pins p f code arities arityStart (encoded f st h.1) id live)).trans (congrArg UInt8.toNat hit))
    apply strengthen header_
    intro g x ran good
    exact ⟨good,validPhase _ _ _ live,(congrArg List.length (openCount ran)).trans act.2.2⟩
  case arg =>
    intro id dst k off f ages st act w a rest suffix end_ read
    have h := act.1
    have live : id<arities.length := act.2.1
    have seg  := subsection_ w off suffix end_
    have wireSize := payload.data.extent
    have ⟨_,where_,argc⟩ := h.2.1.selection
    have cur := h.2.1.cursor
    change TapeInvocation.readWord f (destination p.scratch).pin=dst at where_
    change TapeInvocation.readWord f (argumentCount p.scratch).pin=dst+(k+1) at argc
    change TapeInvocation.readWord f (byteCursor p.scratch).pin=off at cur
    have cap : dst+(k+1)<16 := by
      rw [←argc];exact (bits _).isLt
    let reg : Fin 15 := ⟨dst,by omega⟩
    rw [stage_eq _ _ _ _ _ _ _ _ _ _ (by omega),cur,if_pos rfl,where_,argc,if_pos (by omega),if_neg (by omega)]
    refine strengthen (r := fun g x => Context p rel ord (phase id (dst+1) k) k (finish-rest.length) g x.1 x.2) ?effect ?more
    case more =>
      intro g x ran good
      exact ⟨good,validPhase _ _ _ live,(loadCount ran).trans act.2.2⟩
    have cases_ := Argument.ofRead banks.length w rest a read
    cases cases_ with
    | @literal field tail size parsed fits ample =>
      have eq : off+1+field.length=finish := by simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm,finish] using end_
      have number := (u32_suffix parsed).length_le
      have digits : Section code (off+1) field := by simpa using seg.suffix (List.suffix_cons 0 field)
      have body := digits.suffix (u32_suffix parsed)
      have next : off+1+(field.length-tail.length)+size=finish-(tail.drop size).length := by simp;omega
      have lit := model.literal p fee call e rel ord id bankStart banks.length off finish k reg size field tail code banks f ages st h live
        (by have b := seg.pins p f code (0::field) off (encoded f st h.1) 0 (by simp)
            change octet f (getByte p (off+0))=0 at b; exact b) parsed fits (by omega) (by omega)
        (fun j ok => digits.pins p f code field (off+1) (encoded f st h.1) j (by omega)) (by omega) wireSize bound encoded
      dsimp only at lit
      rwa [next,body.take size ample] at lit
    | @bank b field tail value positive allowed parsed uint =>
      have eq : off+1+field.length=finish := by simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm,finish] using end_
      let slot : Fin 255 := ⟨b.toNat-1,by have := b.toNat_lt;omega⟩
      have idx : slot.val<banks.length := by dsimp [slot];omega
      have inside : slot.val<ages.length := by rw [act.2.2];exact idx
      have name := List.getElem?_eq_getElem idx
      have old := List.getElem?_eq_getElem inside
      have digits : Section code (off+1) field := by simpa using seg.suffix (List.suffix_cons b field)
      have number := (u32_suffix parsed).length_le
      have next : off+1+(field.length-rest.length)=finish-rest.length := by omega
      have mode := congrArg UInt8.toNat (seg.pins p f code (b::field) off (encoded f st h.1) 0 (by simp))
      have bank := congrArg UInt8.toNat (payload.bankBytes.pins p f code banks bankStart (encoded f st h.1) slot.val idx)
      have loaded := model.fromBank p fee call e rel ord id bankStart off finish k reg slot ages[slot.val] value field rest banks banks[slot.val] f ages st h live
        (by change TapeInvocation.readWord f (getByte p off)=slot.val+1
            have m : TapeInvocation.readWord f (getByte p off)=b.toNat := by change (octet f (getByte p off)).toNat=b.toNat; simpa only [Nat.add_zero,List.getElem_cons_zero] using mode
            rw [m];dsimp [slot];omega) (by omega) parsed uint (by omega) (by omega) bound (by omega)
        (fun j hj => digits.pins p f code field (off+1) (encoded f st h.1) j (by omega)) name bank old
      dsimp only at loaded
      rwa [next] at loaded

end RegScript.NanoBase.WalkBatch

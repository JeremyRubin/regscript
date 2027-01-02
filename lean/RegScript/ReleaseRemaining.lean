import RegScript.Extensions.Instructions

namespace RegScript.ReleaseMachine
open CSource VM

/-- Count three units per remaining tick. A paid hash block can add
one call and one block. Dispatch adds one instruction and leaves room
for an UPDATE that counts a call even when it compresses no blocks. -/
private def State.meterTotal (s : State) : Nat :=
  3 * s.remaining + s.dispatched + s.hashCalls + s.hashBlocks

/-- A successful machine effect may consume part of its input balance. -/
private def Bounded (op : Op α) : Prop :=
  ∀ s v t, op s=some (v,t) → t.meterTotal ≤ s.meterTotal

private theorem bindBound (op : Op α) (next : α → Op β) (h : Bounded op) (k : ∀ a,Bounded (next a)) :
    Bounded (op >>= next) := by
  intro s v t ran
  change ((op s).bind fun p => next p.1 p.2)=_ at ran
  obtain ⟨⟨a,u⟩,first,second⟩ := Option.bind_eq_some_iff.mp ran
  exact Nat.le_trans (k a u v t second) (h s a u first)

private theorem pureBound (a : α) : Bounded (pure a) := by intro s v t ran;cases ran;exact Nat.le_refl _
private theorem liftBound (a : Option α) : Bounded (liftM a) := by
  intro s v t ran;cases a <;> cases ran;exact Nat.le_refl _
private theorem guardBound (p : Prop) [Decidable p] : Bounded (guard p : Op Unit) := by
  by_cases h : p <;> simp only [guard,h,if_true,if_false]
  · exact pureBound _
  · intro s v t ran;contradiction
private theorem getBound : Bounded (get : Op State) := by intro s v t ran;cases ran;exact Nat.le_refl _
private theorem modifyBound (upd : State → State) (h : ∀ s,(upd s).meterTotal ≤ s.meterTotal) :
    Bounded (modify upd) := by intro s v t ran;cases ran;exact h s
private theorem failBound : Bounded (failure : Op α) := by intro s v t ran;contradiction
private theorem foldBound (as : List α) (b : β) (step : β → α → Op β) (h : ∀ x y,Bounded (step x y)) :
    Bounded (as.foldlM step b) := by
  induction as generalizing b with
  | nil => exact pureBound b
  | cons a as ih =>
    simp only [List.foldlM_cons]
    exact bindBound _ _ (h b a) ih
private theorem mapBound (op : Op α) (g : α → β) (h : Bounded op) : Bounded (g <$> op) := by
  rw [←bind_pure_comp]; exact bindBound _ _ h fun _ => pureBound _

private theorem debitBound (n : Nat) : Bounded (debit n) := by
  intro s v t ran
  unfold debit at ran
  split at ran <;> cases ran
  simp only [State.meterTotal]; omega

/-- An instruction can use the units released by its preceding
debit. The credit is local to this proof and never enters the VM. -/
private def Paid (n : Nat) (op : Op α) : Prop :=
  ∀ s v t, op s = some (v,t) → t.meterTotal ≤ s.meterTotal + n

private theorem addCredit (n k : Nat) (next : Unit → Op α) (h : Paid (k + 3*n) (next ())) :
    Paid k (debit n >>= next) := by
  intro s v t ran
  change (debit n s).bind _ = _ at ran
  unfold debit at ran
  split at ran <;> try contradiction
  rw [Option.bind_some] at ran
  have bound := h _ _ _ ran
  simp only [State.meterTotal] at bound ⊢
  omega

private theorem payBound (n : Nat) (next : Unit → Op α) (h : Paid (3*n) (next ())) :
    Bounded (debit n >>= next) :=
  addCredit n 0 next (by rw [Nat.zero_add]; exact h)

private theorem covered (n : Nat) (op : Op α) (ok : Bounded op) : Paid n op := by
  intro s v t ran
  exact Nat.le_trans (ok s v t ran) (Nat.le_add_right ..)

private theorem prefixBound (n : Nat) (op : Op α) (next : α → Op β)
    (h : Bounded op) (k : ∀ a, Paid n (next a)) : Paid n (op >>= next) := by
  intro s v t ran
  obtain ⟨⟨a,u⟩,first,second⟩ := Option.bind_eq_some_iff.mp ran
  exact Nat.le_trans (k a u v t second) (Nat.add_le_add_right (h s a u first) _)

private theorem counted (n c b : Nat) (next : Unit → Op α)
    (afford : c + b ≤ n) (rest : Bounded (next ())) :
    Paid n (hashCount c b >>= next) := by
  intro s v t ran
  have bound := rest {s with hashCalls := s.hashCalls+c, hashBlocks := s.hashBlocks+b} v t ran
  simp only [State.meterTotal] at bound ⊢
  omega

private theorem chainCost (pre parts w sz rounds : Nat) :
    rounds + rounds * blocks (pre+w+sz) ≤ 3 * Compute.chain pre parts w sz rounds := by
  have h := Compute.chain_covers_blocks pre parts w sz rounds
  have le : rounds ≤ rounds * Compute.blocks (pre+w+sz) :=
    Nat.le_mul_of_pos_right rounds (by unfold Compute.blocks; omega)
  change rounds + rounds * Compute.blocks _ ≤ _
  omega

private theorem pathCost (n sz d leaf : Nat) :
    d + leaf + (d * blocks n + leaf * blocks (n-sz)) ≤ 3 * Compute.path n d leaf := by
  have h : blocks (n-sz) ≤ blocks n := by unfold blocks; omega
  have := Nat.mul_le_mul_left leaf h
  unfold Compute.path
  rw [Nat.mul_add (d+leaf), Nat.mul_one, Nat.add_mul]
  change _ ≤ 3 * (1 + (2+d+7)/8 + (d*blocks n + leaf*blocks n + (d+leaf)))
  omega

private theorem vectorCost (n parts : Nat) : 1 + blocks n ≤ 3 * (blocks n + units parts) := by
  unfold blocks; omega

private theorem tapCost (count : Nat) :
    count + Compute.blocks 128 * count ≤ 3 * Compute.path 128 count 0 := by
  unfold Compute.path
  change count + 3 * count ≤ 3 * (1 + (2 + count + 7)/8 + (count+0)*(3+1))
  omega

private theorem streamCredit (parts work : Nat) : 1 + work ≤ 1 + 3*(units parts + work) := by omega

private theorem taken {read : State → Option (α × β)} (upd : State → β → State)
    (h : ∀ s a,(upd s a).meterTotal = s.meterTotal) :
    Bounded (fun s => do let (a,b) ← read s; return (a,upd s b)) := by
  intro s v t ran
  obtain ⟨⟨a,b⟩,_,eq⟩ := Option.bind_eq_some_iff.mp ran
  cases eq
  exact Nat.le_of_eq (h s b)

private theorem codeBound (n : Nat) : Bounded (takeCode n) :=
  taken (fun s b => {s with code:=b}) (fun _ _ => rfl)
private theorem streamBound (n : Nat) : Bounded (takeStream n) :=
  taken (fun s b => {s with stream:=b}) (fun _ _ => rfl)
private theorem byteBound : Bounded codeByte := by
  intro s v t ran
  unfold codeByte at ran
  split at ran <;> cases ran;exact Nat.le_refl _
private theorem compactCodeBound : Bounded compactCode := by
  intro s v t ran
  obtain ⟨⟨a,b⟩,_,eq⟩ := Option.bind_eq_some_iff.mp ran
  cases eq;exact Nat.le_refl _
private theorem compactStreamBound : Bounded compactStream := by
  intro s v t ran
  obtain ⟨⟨a,b⟩,_,eq⟩ := Option.bind_eq_some_iff.mp ran
  cases eq;exact Nat.le_refl _
private theorem bankBound (id : Nat) : Bounded (bank id) := by
  intro s v t ran
  obtain ⟨a,_,eq⟩ := Option.bind_eq_some_iff.mp ran
  cases eq;exact Nat.le_refl _

attribute [local irreducible] Bounded Paid

local macro "fuel_steps" : tactic => `(tactic|
  repeat' first
    | with_reducible first
        | apply counted
        | apply addCredit
        | apply prefixBound
        | apply covered
        | apply payBound
        | apply bindBound
        | apply mapBound
        | apply foldBound
        | apply modifyBound
        | exact pureBound _
        | exact failBound
        | exact liftBound _
        | exact guardBound _
        | exact getBound
        | exact debitBound _
        | exact codeBound _
        | exact streamBound _
        | exact byteBound
        | exact compactCodeBound
        | exact compactStreamBound
        | exact bankBound _
    | exact chainCost ..
    | exact pathCost ..
    | exact vectorCost ..
    | exact tapCost ..
    | exact streamCredit ..
    | exact Nat.le_refl _
    | contradiction
    | (dsimp only; split)
    | solve | simp
    | split
    | intro x)
private theorem peekBound (id age : Nat) : Bounded (peek id age) := by unfold peek;fuel_steps
private theorem pushBound (id : Nat) (over : Bool) (v : Bytes) : Bounded (push id over v) := by unfold push setBank;fuel_steps
private theorem pushFrontBound (id : Nat) (v : Bytes) : Bounded (pushFront id v) := by
  unfold pushFront setBank;fuel_steps
private theorem popBound (id : Nat) (o : Bool) : Bounded (pop id o) := by unfold pop setBank;fuel_steps
private theorem replaceBound (id age : Nat) (v : Bytes) : Bounded (replace id age v) := by
  unfold replace setBank;fuel_steps

private theorem readBound (id age : Nat) : Bounded (readBank id age) := by
  unfold readBank
  apply bindBound _ _ (peekBound id age);intro;fuel_steps

attribute [local simp] peekBound pushBound pushFrontBound popBound replaceBound readBound

private theorem sourceBound (ord : Option Nat) (sel : UInt8) : Bounded (source ord sel) := by
  unfold source;fuel_steps
attribute [local simp] sourceBound

private theorem writeBound (dst : Nat) (value : Bytes) : Bounded (write dst value) := by
  unfold write;fuel_steps
private theorem segmentBound (ord : Option Nat) (parts : List Bytes) (sel : UInt8) :
    Bounded (appendSegment ord parts sel) := by unfold appendSegment setBank;fuel_steps
attribute [local simp] writeBound segmentBound
private theorem segmentListBound (ord : Option Nat) (n : Nat) :
    Bounded (segmentList ord n) := by unfold segmentList;fuel_steps
attribute [local simp] segmentListBound
private theorem segmentsBound (ord : Option Nat) : Bounded (segments ord) := by unfold segments;fuel_steps
private theorem bankCountBound (id : Nat) : Bounded (bankCount id) := by unfold bankCount;fuel_steps
private theorem bankAgeBound (ord : Option Nat) (op : UInt8) (n : Nat) : Bounded (bankAge ord op n) := by
  unfold bankAge;fuel_steps
private theorem moveCursorBound (selector n : Nat) : Bounded (moveCursor selector n) := by
  unfold moveCursor;fuel_steps
private theorem resolveAgeBound (ord : Option Nat) (age : ReleaseControl.BankAge) : Bounded (resolveAge ord age) := by
  cases age with
  | indexed op n => exact bankAgeBound ord op n
  | cursor selector n => exact moveCursorBound selector n
attribute [local simp] segmentsBound bankCountBound resolveAgeBound
private theorem bankOpBound (ord : Option Nat) (dst kind id : Nat) (age : Option ReleaseControl.BankAge) :
    Bounded (bankOp ord dst kind id age) := by unfold bankOp;fuel_steps

private theorem effectCode (o) : (effects o).codeByte=codeByte := rfl
private theorem effectTake (o) : (effects o).takeStream=takeStream := rfl
private theorem effectCompact (o) : (effects o).compactStream=compactStream := rfl
private theorem effectSource (o) : (effects o).source=source o := rfl
private theorem effectDebit (o) : (effects o).debit=debit := rfl
private theorem effectWrite (o) : (effects o).write=write := rfl

private theorem readValueBound (ord : Option Nat) : Bounded (readValue false ord) := by
  simp only [readValue,ReleaseEffects.operand_eq,ReleaseWords.operand,effectCode,effectSource];fuel_steps
private theorem inputBound (ords : List Nat) : Bounded (input false ords) := readValueBound ords.head?
private theorem numberBound (ord : Option Nat) : Bounded (ReleaseWords.readNumber (effects ord)) := by
  unfold ReleaseWords.readNumber;simp only [effectCode,effectSource];fuel_steps
attribute [local simp] readValueBound inputBound numberBound

private theorem arithmeticBound (ord : Option Nat) (op : UInt8) (dst : Nat) :
    Bounded (ReleaseWords.arithmetic (effects ord) op dst) := by
  unfold ReleaseWords.arithmetic;simp only [effectWrite];fuel_steps
private theorem boundaryBound (ord : Option Nat) (op : UInt8) (dst : Nat) :
    Bounded (ReleaseWords.boundary (effects ord) op dst) := by
  unfold ReleaseWords.boundary ReleaseWords.operand;simp only [effectCode,effectTake,effectCompact,effectSource,effectDebit,effectWrite];fuel_steps
private theorem curveBound (host : Host) : Bounded (curve false host) := by
  simp only [curve,setCurve,ReleaseEffects.choose_eq,ReleaseEffects.compactCode_eq,ReleaseEffects.takeCode_eq,effectCode];fuel_steps
private theorem signatureBound (host : Host) (ords : List Nat) (dst : Nat) : Bounded (verifySchnorr false host ords dst) := by
  simp only [verifySchnorr,signature,finishSignature,checkVerdict,getCurve,Bool.false_eq_true,if_false];fuel_steps
private theorem bytesBound (ords : List Nat) (dst : Nat) (k : CPolicyBytes.Kind) : Bounded (bytesOp false ords dst k) := by
  simp only [bytesOp,ReleaseEffects.choose_eq,effectWrite];fuel_steps
attribute [local simp] arithmeticBound boundaryBound curveBound signatureBound bytesBound

private theorem policyBound (host : Host) (ords : List Nat) (op : UInt8) (dst : Nat) (arm : ReleaseRoute.Arm) :
    Bounded (runArm false host ords op dst arm) := by
  cases arm <;> simp only [runArm,Bool.false_eq_true,if_false,ReleaseEffects.choose_eq,ReleaseEffects.takeCode_eq,
    ReleaseEffects.compactCode_eq,effectCode,effectTake,effectCompact,effectWrite,effectSource] <;> fuel_steps
private theorem sliceBound (program : Bytes) (form : ReleaseSliceFields.Form) (ord : Option Nat) (dst : Nat) :
    Bounded (slice false program form ord dst) := by
  simp only [slice,ReleaseEffects.choose_eq,ReleaseEffects.takeCode_eq,effectSource,effectWrite,
    Bool.false_eq_true,if_false]
  fuel_steps
private theorem productBound (ord : Option Nat) (kind : UInt8) (dst : Nat) :
    Bounded (ReleaseProduct.execute (effects ord) kind dst) := by
  simp only [ReleaseProduct.execute,ReleaseProduct.store,effectCode,effectDebit,effectWrite]
  fuel_steps
attribute [local simp] policyBound sliceBound productBound
private theorem policyExecution (host : Host) (ords : List Nat) (offset dst : Nat) : Bounded (policy host ords offset dst) := by
  unfold policy;fuel_steps

private theorem baseExecution (host : Host) (ord : Option Nat) (offset dst : Nat) (arm : BaseExec.Target) :
    Bounded (baseTarget false host ord offset dst arm) := by
  cases arm with
  | helper k =>
    cases k <;> simp only [baseTarget,hashVector,ReleaseHashFields.read,ReleaseEffects.segmentList_eq,path,chain,withIndex,joinBits,digits,reduceBytes,verifyEqual,sigHash,
      getCache,changeCache,ReleaseEffects.choose_eq,ReleaseEffects.takeCode_eq,ReleaseEffects.segments_eq,effectCode,effectTake,effectSource,effectWrite,
      Bool.false_eq_true,if_false] <;> fuel_steps
  | read | reject => simp only [baseTarget,ReleaseEffects.choose_eq,effectCode,effectTake,effectWrite];fuel_steps
attribute [local simp] baseExecution policyExecution
private theorem specialStringBound (dst : Nat) : Bounded (specialString false dst) := by
  simp only [specialString,ReleaseEffects.choose_eq,effectCode,ReleaseEffects.compactCode_eq,effectWrite]
  fuel_steps

private theorem constantBound (host : Host) (ords : List Nat) (dst : Nat) :
    Bounded (constant false host ords dst) := by
  have tag := specialStringBound dst
  have literal := policyBound host ords 0 dst .literal
  unfold Bounded at tag literal ⊢
  intro s v t ran
  unfold constant at ran
  split at ran
  · exact tag s v t ran
  · exact literal s v t ran

attribute [local simp] constantBound
private theorem executeBound (host : Host) (ords : List Nat) (offset : Nat) (head : UInt8) :
    Bounded (execute host ords offset head) := by
  unfold execute; fuel_steps

attribute [local semireducible] Bounded Paid

private theorem ordinaryBound (host : Host) (ords : List Nat) (pc : Nat) (h : UInt8) (args : Bytes)
    (s t : State) (done_ : ordinary host ords pc h args s=some t) : t.meterTotal ≤ s.meterTotal := by
  obtain ⟨⟨_,u⟩,applied,ok⟩ := Option.bind_eq_some_iff.mp done_
  obtain ⟨_,_,same⟩ := Option.bind_eq_some_iff.mp ok
  cases same
  exact executeBound host ords pc h {s with code:=args} () _ applied

open Extensions
attribute [local irreducible] Bounded Paid

private theorem partsBound (ord : Option Nat) (count : Nat) (framed : Bool) :
    Bounded (StreamingSha.readParts ord count framed) := by
  unfold StreamingSha.readParts; fuel_steps

attribute [local simp] partsBound
private theorem streamCost (ord : Option Nat) (dst : Nat) :
    Paid 1 (StreamingSha.stream dst ord) := by
  unfold StreamingSha.stream
  fuel_steps

private theorem performBound (op : Opcode) (ctx : TxGet.Context) (host : Host)
    (ord : Option Nat) (dst : Nat) : Paid 1 (op.perform ctx host ord dst) := by
  cases op with
  | stream => exact streamCost ord dst
  | tapBranch =>
    apply covered
    have countEq (count : Nat) :
        (modify (fun s : State =>
          {s with hashCalls := s.hashCalls + count, hashBlocks := s.hashBlocks + Compute.blocks 128 * count}) : Op Unit) =
        hashCount count (Compute.blocks 128 * count) := rfl
    simp only [Opcode.perform, region, TapPath.tapBranch, setBank, countEq]
    fuel_steps
  | _ =>
    apply covered
    simp only [Opcode.perform, Trim.trim, region, TapPath.loadPath, txGet, StreamingSha.join,
      StreamingSha.singleCode, Extensions.chain, chainStart, withIndex, Bool.false_eq_true, if_false, setBank]
    fuel_steps

attribute [local semireducible] Bounded Paid

private abbrev Post (P : α → Prop) (r : Option α) := ∀ a,r=some a → P a

private theorem foldPost (l : List α) (step : β → α → Option β) (P : β → Prop)
    (stable : ∀ s i,P s → Post P (step s i)) (s : β) (start : P s) : Post P (l.foldlM step s) := by
  induction l generalizing s with
  | nil => intro x ok;cases ok;exact start
  | cons a l ih =>
    intro x ran
    obtain ⟨t,first,rest⟩ := Option.bind_eq_some_iff.mp ran
    exact ih t (stable s a start t first) x rest

private structure Budget (e : ReleaseControl.Effects State) where
  debit : ∀ n s,Post (fun t => t.meterTotal ≤ s.meterTotal) (e.debit n s)
  dispatch : ∀ s u, e.debit 1 s = some u → (e.dispatch u).meterTotal + 1 ≤ s.meterTotal
  source : ∀ os h s,Post (fun t => t.2.meterTotal ≤ s.meterTotal) (e.source os h s)
  write : ∀ d bs s,Post (fun t => t.meterTotal ≤ s.meterTotal) (e.write d bs s)
  move : ∀ selector n s,Post (fun t => t.2.meterTotal ≤ s.meterTotal) (e.move selector n s)
  ordinary : ∀ os pc h bs s,Post (fun t => t.meterTotal ≤ s.meterTotal + 1) (e.ordinary os pc h bs s)
  restore : ∀ mask s t, (e.restore mask s t).meterTotal ≤ t.meterTotal
  bank : ∀ os d k id age s,Post (fun t => t.meterTotal ≤ s.meterTotal) (e.bank os d k id age s)

private theorem effectsBound (host : Host) : Budget (ReleaseInterpreter.effects host) := by
  have sndBound (op : Op Unit) (bound : Bounded op) (s : State) :
      Post (fun t => t.meterTotal ≤ s.meterTotal) ((op s).map Prod.snd) := by
    intro t ran;obtain ⟨⟨_,u⟩,ok,rfl⟩ := Option.map_eq_some_iff.mp ran;exact bound s () u ok
  have dispatch (s u : State) (paid : (ReleaseInterpreter.effects host).debit 1 s = some u) :
      ((ReleaseInterpreter.effects host).dispatch u).meterTotal + 1 ≤ s.meterTotal := by
    change (debit 1 s).map Prod.snd = some u at paid
    unfold debit at paid
    split at paid <;> try contradiction
    cases paid
    simp only [ReleaseInterpreter.effects, State.meterTotal]
    omega
  exact ⟨fun n => sndBound _ (debitBound n),dispatch,fun os h s x => sourceBound os.head? h s x.1 x.2,
    fun d bs => sndBound _ (writeBound d bs),fun selector n s x => moveCursorBound selector n s x.1 x.2,
    fun os pc h bs s t ok => Nat.le_succ_of_le (ordinaryBound host os pc h bs s t ok),fun _ _ _ => Nat.le_refl _,fun os d k id age => sndBound _ (bankOpBound os.head? d k id age)⟩

private theorem activeBound (ctx : TxGet.Context) (host : Host) :
    Budget (services ctx host) := by
  have b := effectsBound host
  refine ⟨b.debit,b.dispatch,b.source,b.write,b.move,?_,b.restore,b.bank⟩
  intro os pc h bs s t ok
  cases sel : opcode h bs with
  | none =>
    simp only [services, sel] at ok
    cases step : Extensions.Packing.operands h bs with
    | none => rw [step] at ok; contradiction
    | some pair =>
      rw [step] at ok
      exact b.ordinary os pc pair.1 pair.2 s t ok
  | some op =>
    simp only [services, sel] at ok
    cases step : op.operands bs with
    | none => rw [step] at ok; contradiction
    | some fields =>
      rw [step] at ok
      obtain ⟨⟨_,u⟩,applied,rest⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨_,_,same⟩ := Option.bind_eq_some_iff.mp rest
      cases same
      exact performBound op ctx host os.head? (h.toNat % 16) {s with code := fields} () _ applied

private theorem locatedBound {e : ReleaseControl.Effects State} (b : Budget e) (d : ReleaseControl.Directory) :
    Budget (e.located d) := by
  exact ⟨b.debit,b.dispatch,b.source,b.write,b.move,fun os pc => b.ordinary os (d.starts.1+pc),b.restore,b.bank⟩

private theorem calleeBound {e : ReleaseControl.Effects State} (b : Budget e) (d : ReleaseControl.Directory) (id : Nat) :
    Budget ((e.located d).callee id) := by
  exact ⟨b.debit,b.dispatch,b.source,b.write,b.move,
    fun os pc => b.ordinary os (d.starts.2[id]?.getD 0+pc),b.restore,b.bank⟩

private abbrev Calls (call : ReleaseControl.Invoke State) := ∀ os ifs id s,
  Post (fun t => t.meterTotal ≤ s.meterTotal) (call os ifs id s)

private theorem argumentsBound (e : ReleaseBatch.Effects State)
    (debit : ∀ n s,Post (fun t => t.meterTotal ≤ s.meterTotal) (e.debit n s))
    (write : ∀ d bs s,Post (fun t => t.meterTotal ≤ s.meterTotal) (e.write d bs s))
    (move : ∀ selector n s,Post (fun t => t.2.meterTotal ≤ s.meterTotal) (e.move selector n s))
    (banks : Bytes) (as : List ReleaseBatch.Arg) (d : Nat) (st : State) :
    Post (fun p => p.meterTotal ≤ st.meterTotal) (ReleaseBatch.loadArgs e banks as d st) := by
  have load (banks : Bytes) (d : Nat) (st : State) (a : ReleaseBatch.Arg) :
      Post (fun p => p.meterTotal ≤ st.meterTotal) (ReleaseBatch.load e banks d st a) := by
    intro p ran
    have finish (value : Bytes) (u : State)
        (ok : (do let v ← e.debit (1+(value.length+7)/8) u
                  e.write d value v)=some p) : p.meterTotal ≤ u.meterTotal := by
      obtain ⟨v,paid,wrote⟩ := Option.bind_eq_some_iff.mp ok
      exact Nat.le_trans (write _ _ _ _ wrote) (debit _ _ _ paid)
    cases a with
    | literal value => exact finish value st ran
    | fromBank selector n =>
      obtain ⟨id,_,next⟩ := Option.bind_eq_some_iff.mp ran
      obtain ⟨⟨age,t⟩,moved,next⟩ := Option.bind_eq_some_iff.mp next
      obtain ⟨value,_,rest⟩ := Option.bind_eq_some_iff.mp next
      exact Nat.le_trans (finish value t rest) (move selector n st _ moved)
  induction as generalizing d st with
  | nil => intro p ran; cases ran; exact Nat.le_refl _
  | cons a as ih =>
    intro p ran
    obtain ⟨u,one,rest⟩ := Option.bind_eq_some_iff.mp ran
    exact Nat.le_trans (ih _ _ _ rest) (load _ _ _ _ _ one)

private theorem batchBound (e : ReleaseBatch.Effects State)
    (debit : ∀ n s,Post (fun t => t.meterTotal ≤ s.meterTotal) (e.debit n s))
    (dispatch : ∀ s u, e.debit 1 s = some u → (e.dispatch u).meterTotal + 1 ≤ s.meterTotal)
    (write : ∀ d bs s,Post (fun t => t.meterTotal ≤ s.meterTotal) (e.write d bs s))
    (move : ∀ selector n s,Post (fun t => t.2.meterTotal ≤ s.meterTotal) (e.move selector n s))
    (call : ∀ id s, Post (fun t => t.meterTotal ≤ s.meterTotal) (e.call id s))
    (b : ReleaseBatch.Batch) (s : State) :
    Post (fun t => t.meterTotal ≤ s.meterTotal) (ReleaseBatch.execute e b s) := by
  have invoked (r : ReleaseBatch.Call) (st : State) :
      Post (fun p => p.meterTotal ≤ st.meterTotal) (ReleaseBatch.invoke e b.banks r st) := by
    intro p ran
    obtain ⟨u,paid,more⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨v,loaded,called⟩ := Option.bind_eq_some_iff.mp more
    exact Nat.le_trans (call _ _ _ called)
      (Nat.le_trans (argumentsBound e debit write move _ _ _ _ _ loaded)
        (Nat.le_of_succ_le (dispatch _ _ paid)))
  unfold ReleaseBatch.execute
  induction b.records generalizing s with
  | nil => intro t done_;cases done_;exact Nat.le_refl _
  | cons r rs ih =>
    intro t done_
    obtain ⟨u,one,rest⟩ := Option.bind_eq_some_iff.mp done_
    exact Nat.le_trans (ih u t rest) (invoked _ s _ one)

private theorem atomBound (e : ReleaseControl.Effects State) (ok : Budget e)
    (call : ReleaseControl.Invoke State) (calls : Calls call) (os : List Nat) (ifs pc : Nat)
    (s : State) (a : ReleaseControl.Atom) : Post (fun t => t.meterTotal ≤ s.meterTotal + 1) (ReleaseControl.runAtom e call os ifs pc s a) := by
  cases a with
  | ordinary h args => exact ok.ordinary os pc h args s
  | bank d k id age => exact fun t ran => Nat.le_succ_of_le (ok.bank os d k id age s t ran)
  | call d =>
    intro t done_
    obtain ⟨u,loaded,next⟩ := Option.bind_eq_some_iff.mp done_
    obtain ⟨v,ran,ret⟩ := Option.bind_eq_some_iff.mp next
    have spent := Nat.le_trans (calls os ifs d.target.id u v ran)
      (argumentsBound (ReleaseControl.callEffects e call os ifs) ok.debit ok.write ok.move
         d.banks d.target.arguments 0 s u loaded)
    apply Nat.le_succ_of_le
    cases mask : d.restore with
    | none => rw [mask] at ret; cases ret; exact spent
    | some m => rw [mask] at ret; cases ret; exact Nat.le_trans (ok.restore m s v) spent
  | batch b =>
    exact fun t ran => Nat.le_succ_of_le (batchBound _ ok.debit ok.dispatch ok.write ok.move (calls os ifs) b s t ran)

mutual
  private theorem instrBound (e : ReleaseControl.Effects State) (ok : Budget e) (call : ReleaseControl.Invoke State)
      (calls : Calls call) (os : List Nat) (ifs : Nat) (s : State) (i : ReleaseControl.Instr) :
      Post (fun t => t.meterTotal ≤ s.meterTotal) (ReleaseControl.execInstr e call os ifs s i) := by
    intro t done_
    rw [ReleaseControl.execInstr] at done_
    obtain ⟨u,charged,ran⟩ := Option.bind_eq_some_iff.mp done_
    have room := ok.dispatch s u charged
    have bound := Nat.le_of_succ_le room
    cases i with
    | atom pc a =>
      exact Nat.le_trans (atomBound e ok call calls os ifs pc _ a t ran) room
    | branch sel yes no =>
      obtain ⟨⟨value,v⟩,src,rest⟩ := Option.bind_eq_some_iff.mp ran
      have left := Nat.le_trans (ok.source os sel _ _ src) bound
      obtain ⟨choice,_,arm⟩ := Option.bind_eq_some_iff.mp rest
      cases choice
      · exact Nat.le_trans (listBound e ok call calls os (ifs+1) v no t arm) left
      · exact Nat.le_trans (listBound e ok call calls os (ifs+1) v yes t arm) left
    | loop last len body =>
      obtain ⟨_,_,next⟩ := Option.bind_eq_some_iff.mp ran
      obtain ⟨v,fee,rest⟩ := Option.bind_eq_some_iff.mp next
      apply foldPost _ _ (fun x : State => x.meterTotal ≤ s.meterTotal) _ v (Nat.le_trans (ok.debit _ _ _ fee) bound) t rest
      intro w ord b x done_;exact Nat.le_trans (listBound e ok call calls (ord::os) ifs w body x done_) b

  private theorem listBound (e : ReleaseControl.Effects State) (ok : Budget e) (call : ReleaseControl.Invoke State)
      (calls : Calls call) (os : List Nat) (ifs : Nat) (s : State) (is : List ReleaseControl.Instr) :
      Post (fun t => t.meterTotal ≤ s.meterTotal) (ReleaseControl.execList e call os ifs s is) := by
    cases is with
    | nil => intro t ran;cases ran;exact Nat.le_refl _
    | cons i is =>
      intro t ran;obtain ⟨u,one,rest⟩ := Option.bind_eq_some_iff.mp ran
      exact Nat.le_trans (listBound e ok call calls os ifs u is t rest) (instrBound e ok call calls os ifs s i u one)
end

private theorem callsBound {e : ReleaseControl.Effects State} (b : Budget e) (d : ReleaseControl.Directory)
    (defs : List ReleaseControl.Routine) (fuel : Nat) :
    Calls (ReleaseControl.invokeFuel (e.located d) defs fuel) := by
  induction fuel with
  | zero => intro _ _ _ _ _ h; contradiction
  | succ fuel ih =>
    intro os ifs id u v invoked
    rw [ReleaseControl.invokeFuel] at invoked
    obtain ⟨r,_,more⟩ := Option.bind_eq_some_iff.mp invoked
    obtain ⟨_,_,exec⟩ := Option.bind_eq_some_iff.mp more
    exact listBound _ (calleeBound b d id) _ ih os ifs u r.code v exec


/-- Early success, an empty main and ordinary completion all conserve
the initial allowance for the residual balance and public counters. -/
private theorem runBound {svc : ReleaseMachine.Host → ReleaseControl.Effects State}
    (ok : ∀ h, Budget (svc h)) (reader : ReleaseControl.FrameReader)
    (host : Host) (program stream : Bytes) (available : Nat) (s : State)
    (ran : ReleaseInterpreter.runWithEffects svc reader host program stream available = some s) :
    ∃ d cost, ReleaseDirectory.parse program = some (d,cost) ∧
      s.meterTotal ≤ 3 * (available-cost) := by
  change (ReleaseDirectory.parse program).bind _ = some s at ran
  obtain ⟨⟨d,cost⟩,parsed,ran⟩ := Option.bind_eq_some_iff.mp ran
  refine ⟨d,cost,parsed,?_⟩
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨defs,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain _ | ⟨defs⟩ := defs
  · cases rest;exact Nat.le_refl _
  dsimp only at rest
  split at rest
  · contradiction
  · cases rest;exact Nat.le_refl _
  · obtain ⟨t,walk,done_⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨_,_,ret⟩ := Option.bind_eq_some_iff.mp done_
    change some t=some s at ret
    cases Option.some.inj ret
    have b := ok {host with program}
    exact listBound _ (locatedBound b d) _ (callsBound b d _ _) [] 0 _ _ _ walk

theorem activeCounters (ctx : TxGet.Context) (host : Host) (live stream : Bytes)
    (available : Nat) (s : State) (ran : Extensions.run ctx host live stream available = some s) :
    s.remaining ≤ available ∧ s.dispatched ≤ 3*available ∧
      s.hashCalls ≤ 3*available ∧ s.hashBlocks ≤ 3*available := by
  obtain ⟨_,_,_,bound⟩ := runBound (activeBound ctx) Extensions.reader host live stream available s ran
  unfold State.meterTotal at bound
  omega

/-- The body can only spend the balance remaining after directory admission.
This applies to early success, batch calls, routine execution and every
ordinary opcode, including any host callback result. -/
theorem remaining_after_directory (host : Host) (live stream : Bytes) (available cost : Nat) (d : ReleaseControl.Directory)
    (parsed : ReleaseDirectory.parse live=some (d,cost)) (s : State) (ran : ReleaseInterpreter.run host live stream available=some s) :
    s.remaining≤available-cost := by
  obtain ⟨_,_,hit,bound⟩ := runBound effectsBound ReleaseControl.frame host live stream available s ran
  rw [parsed] at hit
  cases hit
  unfold State.meterTotal at bound
  omega

end RegScript.ReleaseMachine

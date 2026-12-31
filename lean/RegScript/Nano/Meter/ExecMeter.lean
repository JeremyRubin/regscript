import RegScript.Nano.Circuit.BitFacts
import RegScript.Nano.Control.Call
import RegScript.Nano.Circuit.Product
import RegScript.ReleaseInterpreter

namespace RegScript.NanoBase.ExecMeter
open Std.Tactic.BVDecide

/-- The four counters observable at body exit. The initial debit and
the final spent counter belong to the pooled wrapper. -/
structure Counters where
  remaining : UInt32
  dispatched : UInt32
  calls : UInt32
  blocks : UInt32
  deriving DecidableEq, Repr

def ofState (s : ReleaseMachine.State) : Counters :=
  ⟨s.remaining.toUInt32,s.dispatched.toUInt32,s.hashCalls.toUInt32,s.hashBlocks.toUInt32⟩

def encode (v : Counters) : BitVec 128 :=
  v.blocks.toBitVec ++ (v.calls.toBitVec ++ (v.dispatched.toBitVec ++ v.remaining.toBitVec))

def unpack (v : BitVec 128) : Counters :=
  ⟨⟨v.extractLsb' 0 32⟩,⟨v.extractLsb' 32 32⟩,⟨v.extractLsb' 64 32⟩,⟨v.extractLsb' 96 32⟩⟩

theorem unpack_encode (v : Counters) : unpack (encode v) = v := by
  obtain ⟨r,d,c,b⟩ := v
  simp only [unpack,encode,Counters.mk.injEq,UInt32.toBitVec_inj.symm]
  bv_normalize

/-- Delta uses the same four lanes. The low word charges fuel and the
three high words add dispatches, hash calls and compression blocks. -/
def applyDelta (old delta : Counters) : Option Counters :=
  if delta.remaining ≤ old.remaining then
    some ⟨old.remaining-delta.remaining,old.dispatched+delta.dispatched,
      old.calls+delta.calls,old.blocks+delta.blocks⟩
  else none

def update (old delta : BVExpr 128) : BVExpr 129 :=
  let a := BVExpr.extract 0 32 old
  let b := BVExpr.extract 0 32 delta
  let aa : BVExpr 33 := .append (.const 0#1) a rfl
  let bb : BVExpr 33 := .append (.const 0#1) b rfl
  let left := BVExpr.bin aa .add (.bin (.un .not bb) .add (.const 1))
  let sum := fun i => BVExpr.bin (.extract i 32 old) .add (.extract i 32 delta)
  let body : BVExpr 128 := .append (sum 96) (.append (sum 64) (.append (sum 32) (.extract 0 32 left) rfl) rfl) rfl
  .append (.un .not (.extract 32 1 left)) body rfl

private def expr := update (.extract 0 128 (.var (w := 257) 0)) (.extract 129 128 (.var (w := 257) 0))
def answer (v : BitVec 129) : Option Counters :=
  if v.getLsbD 128 then some (unpack (v.extractLsb' 0 128)) else none

private def current (v : BitVec 257) := unpack (v.extractLsb' 0 128)
private def charge (v : BitVec 257) := unpack (v.extractLsb' 129 128)

private theorem update_eq (v : BitVec 257) :
    answer (expr.eval (.leaf ⟨v⟩)) = applyDelta (current v) (charge v) := by
  let a := current v
  let b := charge v
  have select : (expr.eval (.leaf ⟨v⟩)).getLsbD 128 = decide (b.remaining ≤ a.remaining) := by
    simp only [expr,update,BVExpr.eval_var,BVExpr.Assignment.get,Lean.RArray.get,BitVec.setWidth_eq,
      BVExpr.eval_append,BVExpr.eval_const,BVExpr.eval_un,BVExpr.eval_extract,BVExpr.eval_bin,BVBinOp.eval_add,
      BVUnOp.eval_not,a,b,current,charge,unpack]
    rw [BitVec.getLsbD_append, if_neg (by decide), Nat.sub_self]
    exact BitFacts.noBorrow _ _
  have output : (expr.eval (.leaf ⟨v⟩)).extractLsb' 0 128 =
      encode ⟨a.remaining-b.remaining,a.dispatched+b.dispatched,a.calls+b.calls,a.blocks+b.blocks⟩ := by
    simp only [expr,update,BVExpr.eval_var,BVExpr.Assignment.get,Lean.RArray.get,BitVec.setWidth_eq,
      BVExpr.eval_append,BVExpr.eval_const,BVExpr.eval_un,BVExpr.eval_extract,BVExpr.eval_bin,BVBinOp.eval_add,
      BVUnOp.eval_not,a,b,current,charge,unpack,encode]
    bv_normalize
  simp only [answer,select,output,unpack_encode,applyDelta,a,b,decide_eq_true_eq]

theorem update_words (old delta : BVExpr 128) (a : BVExpr.Assignment) :
    answer ((update old delta).eval a) = applyDelta (unpack (old.eval a)) (unpack (delta.eval a)) := by
  let pair := delta.eval a ++ (0#1 ++ old.eval a)
  have hi : pair.extractLsb' 129 128 = delta.eval a := BitVec.extractLsb'_append_eq_left
  have lo : pair.extractLsb' 0 128 = old.eval a := by
    change (delta.eval a ++ (0#1 ++ old.eval a)).extractLsb' 0 128 = _
    rw [BitVec.extractLsb'_append_eq_of_add_le (by decide),BitVec.extractLsb'_append_eq_right]
  have observed := update_eq pair
  simp only [current,charge,lo,hi] at observed
  rw [←observed]
  apply congrArg answer
  simp only [expr,update,BVExpr.eval_append,BVExpr.eval_extract,BVExpr.eval_bin,BVExpr.eval_un,
    BVExpr.eval_const,BVExpr.eval_var,BVExpr.Assignment.get,Lean.RArray.get,BitVec.setWidth_eq,hi,lo]

private def p := Circuit.wordProgram expr
abbrev Width : Nat := 257+p.size
private def caller : Layout 257 Width := Product.left 257 p.size
private def scratch : Layout p.size Width := Product.right 257 p.size
private def resultPins : Layout 129 Width := Layout.slice 0 (by unfold Width; omega)
private def wire (b : BVBit) : Source 257 :=
  if h : b.idx.val < 257 then .pin ⟨b.idx.val,h⟩ else .literal false

/-- Both the current counters and the next charge are live pins.
An unfunded instruction aborts the frame before its successor. -/
def body : Body Width :=
  .seq (p.call caller scratch resultPins wire) (.branch (resultPins.pin 128) .skip .reject)

private def word (f : Frame n) : BitVec n :=
  (BitVec.ofBoolListLE (List.ofFn f)).cast List.length_ofFn

private theorem word_bit (f : Frame n) (i : Fin n) : (word f).getLsbD i.val = f i := by
  simp only [word,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,
    List.getElem?_ofFn,i.isLt,dite_true,Option.getD_some]

def state (f : Frame Width) := current (word (caller.get f))
def delta (f : Frame Width) := charge (word (caller.get f))

theorem body_eq (f : Frame Width) : (run body f).map state = applyDelta (state f) (delta f) := by
  let v := word (caller.get f)
  have hv (atom : BVBit) : (wire atom).read (caller.get f) = (BVExpr.Assignment.toAIGAssignment (.leaf ⟨v⟩)) atom := by
    change _ = v.getLsbD atom.idx.val
    by_cases inside : atom.idx.val < 257
    · simpa only [wire,inside,dite_true,Source.read] using (word_bit (caller.get f) ⟨_,inside⟩).symm
    · simp [wire,inside,Source.read,BitVec.getLsbD_of_ge _ _ (Nat.le_of_not_lt inside)]
  have apart (i : Fin 257) : scratch.localPin (caller.pin i) = none := by simp [scratch,caller,Product.right,Product.left,Layout.slice,i.isLt]
  have off (i : Fin p.size) : resultPins.localPin (scratch.pin i) = none := by simp [resultPins,scratch,Product.right,Layout.slice]; omega
  obtain ⟨g,finish,val,_⟩ := Circuit.call_eq expr caller scratch resultPins wire f (.leaf ⟨v⟩) apart off hv
  have actual : state g = unpack ((expr.eval (.leaf ⟨v⟩)).extractLsb' 0 128) := by
    apply congrArg unpack
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_extractLsb',hi,decide_true,Bool.true_and,Nat.zero_add]
    rw [word_bit _ (⟨i,by omega⟩ : Fin 257)]
    change g ⟨0+i,_⟩ = _
    exact val ⟨i,by omega⟩
  change run (p.call caller scratch resultPins wire) f = some g at finish
  change _ = applyDelta (current v) (charge v)
  rw [← update_eq,body,run,finish,Option.bind_some]
  have flag := val 128
  change g (resultPins.pin 128) = (expr.eval (.leaf ⟨v⟩)).getLsbD 128 at flag
  cases test : (expr.eval (.leaf ⟨v⟩)).getLsbD 128 <;>
    simp only [run,flag,test,answer,Bool.false_eq_true,if_false,if_true,Option.map_none,Option.map_some,actual]

def initial (a b : Counters) : Frame Width :=
  let v : BitVec 257 := encode b ++ (0#1 ++ encode a)
  Product.pack (fun i => v.getLsbD i.val) (fun _ => false)

theorem fields (a b : Counters) : state (initial a b) = a ∧ delta (initial a b) = b := by
  let v : BitVec 257 := encode b ++ (0#1 ++ encode a)
  have raw : word (caller.get (initial a b)) = v := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [word_bit _ (⟨i,hi⟩ : Fin 257)]
    exact Product.pack_left (fun k : Fin 257 => v.getLsbD k.val) (fun _ : Fin p.size => false) ⟨i,hi⟩
  simp only [state,delta,raw,current,charge,v]
  have lo : ((encode b ++ (0#1 ++ encode a)).extractLsb' 0 128) = encode a := by bv_normalize
  simp only [lo,BitVec.extractLsb'_append_eq_left,unpack_encode,and_self]


def counter : Layout 128 Width := Layout.slice 0 (by unfold Width; omega)

theorem initial_counter (a b d : Counters) :
    counter.put (initial a d) (fun i => (encode b).getLsbD i.val) = initial b d := by
  funext i
  by_cases lo : i.val<128
  · have inArg : i.val<257 := by omega
    simp [counter,Layout.put,Layout.slice,lo,initial,Product.pack,inArg]
    change (encode b).getLsbD i.val=(encode d ++ (0#1 ++ encode b)).getLsbD i.val
    simp only [BitVec.getLsbD_append,lo,show i.val<1+128 by omega,if_true]
  · by_cases inArg : i.val<257
    · simp [counter,Layout.put,Layout.slice,lo,initial,Product.pack,inArg]
      change (encode d ++ (0#1 ++ encode a)).getLsbD i.val=(encode d ++ (0#1 ++ encode b)).getLsbD i.val
      simp only [BitVec.getLsbD_append,lo,if_false]
    · simp [counter,Layout.put,Layout.slice,lo,initial,Product.pack,inArg]

theorem encoded_state (f : Frame Width) (i : Fin 128) :
    (encode (state f)).getLsbD i.val=counter.get f i := by
  have inv (x : BitVec 128) : encode (unpack x)=x := by
    simp only [encode,unpack]; bv_normalize
  rw [state,current,inv,BitVec.getLsbD_extractLsb']
  simp only [i.isLt,decide_true,Bool.true_and,Nat.zero_add]
  exact word_bit (caller.get f) ⟨i.val,by have := i.isLt; omega⟩

def evaluate (a b : Counters) : Option Counters :=
  (runVector body (Vector.ofFn (initial a b))).map (state ∘ readVector)

theorem evaluate_eq (a b : Counters) : evaluate a b = applyDelta a b := by
  have h := body_eq (initial a b)
  have same : readVector (Vector.ofFn (initial a b)) = initial a b := by funext i; simp [readVector]
  rw [← same,← runVector_eq,Option.map_map,same,(fields a b).1,(fields a b).2] at h
  exact h

@[csimp] private theorem evaluate_packed : evaluate = applyDelta := by funext a b; apply evaluate_eq

/-- The incoming public budget is bounded. Dispatch and hash totals
are observed modulo 2^32 when publishing the receipt. -/
theorem state_step (s : ReleaseMachine.State) (n dispatches calls blocks : Nat)
    (budget : s.remaining < 2^32) (cost : n < 2^32) :
    evaluate (ofState s) ⟨n.toUInt32,dispatches.toUInt32,calls.toUInt32,blocks.toUInt32⟩ =
      ((ReleaseMachine.debit n s).map fun (_,t) => ofState {t with
        dispatched := t.dispatched+dispatches
        hashCalls := t.hashCalls+calls
        hashBlocks := t.hashBlocks+blocks}) := by
  have rn := UInt32.toNat_ofNat_of_lt' budget
  have dn := UInt32.toNat_ofNat_of_lt' cost
  have ok : n.toUInt32 ≤ s.remaining.toUInt32 ↔ n ≤ s.remaining := by simp [UInt32.le_iff_toNat_le,rn,dn]
  rw [evaluate_eq,applyDelta,ReleaseMachine.debit]
  by_cases h : n ≤ s.remaining
  · have left : s.remaining.toUInt32-n.toUInt32 = (s.remaining-n).toUInt32 := by
      apply UInt32.toNat_inj.mp
      rw [UInt32.toNat_sub_of_le _ _ (ok.mpr h),rn,dn,UInt32.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt (Nat.sub_le ..) budget)]
    simp [ofState,ok,h,left,UInt32.ofNat_add]
  · simp [ofState,ok,h]

end RegScript.NanoBase.ExecMeter

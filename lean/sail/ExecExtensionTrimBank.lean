import ExecExtensionTrimInit
import ExecExtensionPool

namespace RegScript.RV64.SailProof.ExtensionOp.Trim

noncomputable section

open Verifier

set_option maxRecDepth 1024
set_option maxHeartbeats 360000

variable {domain : Nat → Prop} {v w t u : Registers} {m a z : RAM} {s : Cpu}
  {text : List Nat} {pc p len fuel start byte source word size : Nat}
  {sel : UInt8} {bs xs : Bytes} {value : Option Bytes}

variable {rowPtr first cap count front back pool banks id : Nat} {values : UInt8 → Option Bytes}


variable {region last : UInt8}

def bankResult (values : UInt8 → Option Bytes) (region sel last : UInt8)
    (banks first cap count : Nat) :=
  if (region &&& 63).toNat < banks then answer values region sel last first cap count else none

def selected (w : Registers) (pool banks id : Nat) :=
  put (put (put w 18 pool) 14 banks) 13 id

theorem selected.fields (op : Alu) (w : Registers) (pool banks id : Nat) :
    let t := selected w pool banks id
    t 10 = w 10 ∧ t 11 = w 11 ∧ t 12 = w 12 ∧
      row op t 18 = op.plus pool (op.minus (op.left id 5) (op.left id 3)) :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem Code.atBank (code : Code (loadLinked text 0) start word)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+7) w a)
    (h : State domain v w pc p len m a (suffix region sel last bs))
    (info : Pool domain (v 10) pool banks a)
    (idRow : rowPtr = pool + 24 * (region &&& 63).toNat)
    (bank : (region &&& 63).toNat < banks →
      Bank domain v rowPtr first cap count m ∧ (rowPtr+24 ≤ p ∨ p+len ≤ rowPtr))
    (words : ReadyWords text domain word byte source v m values) (input : Reader domain v p len)
    (reg : w 12 = region.toNat) (machine : w 10 = v 10) (reader : w 11 = v 11) :
    Result text domain s v pc p len rowPtr m bs (bankResult values region sel last banks first cap count) := by
  obtain ⟨field,size,mapped,small⟩ := info.read
  obtain ⟨_,mask,bound,_⟩ := regionBits region
  let id := (region &&& 63).toNat
  let t := selected w pool banks id
  have next : Link.AtPC text domain s (fuel+4)
      (if id ≥ banks then start+39 else start+11) t a := by
    apply hit.then_segment image (by decide)
    rw [code.bank,machine,field]
    refine Link.Reaches.load info.field info.address ?_
    rw [size]
    refine Link.Reaches.load mapped info.size ?_
    dsimp only
    rw [reg,mask,small]
    change Link.Reaches _ (if id ≥ banks then _ else _) _ _
    split <;> exact Link.Reaches.tail _ _ _ _
  have frame : Nested.Frame domain v t 48 pc a := by
    unfold t selected
    iterate 3 refine Nested.Frame.put ?_ _ _ (by decide)
    exact h.toFrame
  have live : State domain v t pc p len m a (suffix region sel last bs) :=
    ⟨frame,h.data,h.same,h.header⟩
  unfold bankResult
  by_cases valid : id < banks
  · rw [if_neg (Nat.not_le_of_lt valid)] at next
    rw [if_pos valid]
    obtain ⟨mac,rd,tag,loc⟩ := selected.fields rv w pool banks id
    have rowEq : row rv t 18 = rowPtr := loc.trans ((offset bound info.room).trans idRow.symm)
    exact code.initRow (region := region) (sel := sel) (last := last) (bs := bs) image next live (bank valid).1 (bank valid).2 words input
      rowEq (tag.trans reg) (mac.trans machine) (rd.trans reader)
  rw [if_pos (Nat.le_of_not_lt valid)] at next
  rw [if_neg valid]
  exact code.rejecting image next live

def effect (values : UInt8 → Option Bytes) (region sel last : UInt8)
    (banks first cap count : Nat) :=
  if region &&& 64 = 0 then bankResult values region sel last banks first cap count else none

theorem Code.run (code : Code (loadLinked text 0) start word)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel start v m)
    (stack : Nested.Stack domain v 48 pc) (reg : v 12 = region.toNat)
    (data : OperandReader (v 11) p len m (suffix region sel last bs))
    (info : Pool domain (v 10) pool banks m) (machineHigh : v 2 ≤ v 10) (poolHigh : v 2 ≤ pool)
    (idRow : rowPtr = pool + 24 * (region &&& 63).toNat)
    (bank : (region &&& 63).toNat < banks →
      Bank domain v rowPtr first cap count m ∧ (rowPtr+24 ≤ p ∨ p+len ≤ rowPtr))
    (words : ReadyWords text domain word byte source v m values) (input : Reader domain v p len) :
    Result text domain s v pc p len rowPtr m bs (effect values region sel last banks first cap count) := by
  have check := code.check rv v
  dsimp only at check
  rw [reg,(regionBits region).1] at check
  rw [show put v 13 (region &&& 64).toNat 13 = (region &&& 64).toNat from rfl] at check
  unfold effect
  by_cases valid : region &&& 64 = 0
  · rw [if_pos valid]
    rw [valid,if_neg (by decide)] at check
    let w := put v 13 0
    let t := put w 2 (Nested.base w 48)
    let a := Nested.saved w 48 m
    have next : Link.AtPC text domain s (fuel+2) (start+2) w m := hit.then_tail image (by decide) check
    have sw : Nested.Stack domain w 48 pc := ⟨stack.link,stack.room,stack.sizeOK,stack.mapped⟩
    obtain ⟨entered,frame⟩ := Nested.enter sw image next code.push
    have fixed : Nested.Frame domain v t 48 pc a := by
      refine ⟨stack,frame.sp,?_,?_⟩
      · intro i quiet sp free
        exact (frame.fixed i quiet sp free).trans (Preserved.put_reg v 13 0 rfl i quiet)
      intro x hx
      have not13 : ∀ x ∈ Nested.slots 48, x.1 ≠ 13 := by decide
      exact (frame.stored x hx).trans (if_neg (not13 x hx))
    have := stack.top
    have := stack.room
    have keep (k : Nat) (away : k < v 2-96 ∨ v 2 ≤ k) : a k = m k := by
      apply Nested.saved.keep (by decide) (show 48 ≤ v 2 by omega)
      change k < Nested.base v 48 + (48-32) ∨ v 2 ≤ k
      omega
    have live : State domain v t pc p len m a (suffix region sel last bs) :=
      ⟨fixed,input.keep data keep,fun k away _ => keep k away,input.above⟩
    have poolData : Pool domain (v 10) pool banks a :=
      {info with
        address := (read_same _ _ (fun k lo hi => keep k (by omega))).trans info.address
        size := (read_same _ _ (fun k lo hi => keep k (by omega))).trans info.size}
    exact code.atBank (v := v) (w := t) (region := region) (sel := sel) (last := last) (bs := bs) image entered live poolData idRow bank words input reg rfl rfl
  rw [if_neg valid]
  have bad : (region &&& 64).toNat ≠ 0 := fun eq => valid (UInt8.toNat_inj.mp eq)
  rw [if_pos bad] at check
  let w := put v 13 (region &&& 64).toNat
  have invalid := code.invalid w
  have fits : address pc < 2^64 := stack.link ▸ hit.fits 1 (by decide)
  have link : w 1 = address pc := stack.link
  rw [link,target_aligned fits (by unfold address origin; omega),dispatch_zero] at invalid
  exact ⟨_,_,m,(Preserved.put_reg v 13 (region &&& 64).toNat rfl).trans (.put_reg w 10 0 rfl),rfl,
    (hit.then_tail image (by decide) check).then_tail image (by decide) invalid,Unchanged.refl⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ExtensionOp.Trim

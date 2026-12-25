import ExecPolicyScriptDecodeMath

/-! Select the sign mask for the final input byte. A ninth sign
  byte is outside the loop, which ends after eight magnitude bytes. -/
namespace RegScript.RV64.SailProof.PolicyOp.ScriptDecode

noncomputable section

set_option maxRecDepth 1536
set_option maxHeartbeats 1200000

open VM.CPolicyWord

variable {domain : Nat → Prop} {s : Cpu} {v w t : Registers} {m : RAM} {text : List Nat}
  {site pc fuel p dst i j acc : Nat} {neg : Bool} {x : UInt64} {b top : UInt8} {xs : Bytes}

variable {count left : Nat}

structure Loop (v w : Registers) (dst p count left i acc : Nat) (neg : Bool) : Prop where
  regs : Preserved v w
  ptr : w 10 = p
  last : w 11 = left
  output : w 12 = dst
  value : w 13 = acc
  sign : w 14 = neg.toNat
  shift : w 15 = 8 * i
  stop : w 16 = p+count
  small : acc < 256 ^ i

def maskAt (left : Nat) : Nat := if left = 0 then 127 else 255

def low (left : Nat) (b : UInt8) : UInt8 := if left = 0 then b%128 else b

private theorem Loop.setMask (loop : Loop v w dst p count left i acc neg) :
    Loop v (put w 17 (maskAt left)) dst p count left i acc neg :=
  ⟨loop.regs.trans (.put_reg _ _ _ rfl), loop.ptr, loop.last, loop.output, loop.value,
    loop.sign, loop.shift, loop.stop, loop.small⟩

private theorem Code.pick (code : Code (loadLinked text 0) site) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (site+33) w m)
    (last : w 11 = left) :
    ∃ n, Link.AtPC text domain s n (site+25) (put w 17 (maskAt left)) m := by
  have test := code.test w
  rw [last] at test
  by_cases high : left = 0
  · rw [if_neg (show ¬left ≠ 0 from fun h => h high)] at test
    rw [maskAt, if_pos high]
    exact ⟨_, (hit.then_tail image (by decide) test).then_tail image (by decide) (code.top rv w)⟩
  rw [if_pos high] at test
  rw [maskAt, if_neg high]
  exact ⟨_, (hit.then_tail image (by decide) test).then_tail image (by decide) (code.full rv w)⟩

private theorem keep (op : Alu) (n : Nat) : Preserved w (digit op w n) := by
  unfold digit
  iterate 6 refine Preserved.trans ?_ (.put_reg _ _ _ rfl)
  exact .put_reg _ _ _ rfl

private theorem fields (op : Alu) (w : Registers) (b : Nat) :
    let t := digit op w b
    t 10 = op.plus (w 10) 1 ∧ t 11 = op.plus (w 11) (2^64-1) ∧
    t 13 = op.join (op.left (op.mask (w 17) b) (w 15%64)) (w 13) ∧ t 15 = op.plus (w 15) 8 :=
  ⟨rfl, rfl, rfl, rfl⟩

private theorem Loop.read (loop : Loop v w dst p count left i acc neg)
    (mask : w 17 = maskAt left) (code : Code (loadLinked text 0) site)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (site+25) w m)
    (input : SourceOp.Borrow domain m p (b::xs)) (tail : xs.length = left)
    (limit : i < 8) :
    let sum := acc + 256 ^ i*(low left b).toNat
    let u := digit rv w b.toNat
    Link.AtPC text domain s (fuel+8) (if count = 1 then site+37 else site+33) u m ∧
      u 10 = p+1 ∧ (left ≠ 0 → u 11 = left-1) ∧
      u 13 = sum ∧ sum < 256^(i+1) ∧ u 15 = 8*(i+1) := by
  have bound := input.room
  rw [List.length_cons] at bound
  have inc : rv.plus (w 10) 1 = p+1 := by
    rw [loop.ptr]
    exact Nat.mod_eq_of_lt (by omega)
  obtain ⟨addr, len, value, shift⟩ := fields rv w b.toNat
  rw [inc] at addr
  have clip : rv.mask (w 17) b.toNat = (low left b).toNat := by
    rw [mask, maskAt, low]
    split
    · exact (digit.mask b).1
    exact (digit.mask b).2.1
  rw [clip, loop.shift, loop.value, (digit.append _ loop.small limit).1] at value
  refine ⟨?_, addr, ?_, value, (digit.append _ loop.small limit).2, ?_⟩
  · apply hit.then_segment image (by decide)
    rw [code.next, loop.ptr, show rv.plus p 0 = p from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun k lo hi => input.mapped k lo
      (by rw [List.length_cons]; omega)) (input.bytes 0 b rfl) ?_
    dsimp only
    rw [addr, loop.stop]
    by_cases last : count = 1
    · rw [if_pos last, if_pos (by omega)]
      exact Link.Reaches.tail _ _ _ _
    rw [if_neg last, if_neg (by omega)]
    exact Link.Reaches.tail _ _ _ _
  · intro more
    rw [len, loop.last]
    simp only [rv, add]
    omega
  rw [shift, loop.shift]
  exact (Nat.mod_eq_of_lt (by omega : 8 * i+8 < 2^64)).trans (by omega)

theorem Code.step (code : Code (loadLinked text 0) site) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (site+33) w m)
    (loop : Loop v w dst p count xs.length i acc neg)
    (input : SourceOp.Borrow domain m p (b::xs)) (limit : i < 8)
    (range : 1 ≤ count ∧ count ≤ xs.length+1) :
    let sum := acc + 256 ^ i*(low xs.length b).toNat
    ∃ n u, Link.AtPC text domain s n (if count = 1 then site+37 else site+33) u m ∧
      Preserved v u ∧ u 12 = dst ∧ u 13 = sum ∧ u 14 = neg.toNat ∧
      (count ≠ 1 → Loop v u dst (p+1) (count-1) (xs.length-1) (i+1) sum neg) := by
  obtain ⟨_, first⟩ := code.pick image hit loop.last
  have active := loop.setMask
  obtain ⟨next, addr, len, value, small, shift⟩ :=
    active.read rfl code image first input rfl limit
  have held := active.regs.trans (keep rv b.toNat)
  refine ⟨_, _, next, held, active.output, value, active.sign, fun more =>
    ⟨held, addr, len (by omega), active.output, value, active.sign, shift, ?_, small⟩⟩
  exact active.stop.trans (by omega)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.ScriptDecode

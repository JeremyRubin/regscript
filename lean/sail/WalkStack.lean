import WalkEnd

/-! Locate the last of the 36 saved walk ranges. The compiler
turns a twelve-byte stride into two shifts and a subtraction. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def locate (op : Alu) (w : Registers) :=
  let n := op.plus (w 14) (2^64-1)
  let wide := op.left n 32
  let t := put (put w 14 n) 10 wide
  let t := put (put t 15 (op.right wide 30)) 10 (op.right wide 28)
  let delta := op.minus (op.right wide 28) (op.right wide 30)
  put (put t 10 delta) 10 (op.plus (w 12) delta)

structure Locate (code : List Insn) (start : Nat) : Prop where
  last : ∀ op w, runSegment code op 8 (start+12) w =
    let t := locate op w
    .read 2 (op.plus (t 10) 34) fun n =>
      if n = 0 then .tail (address (start+143)) (put t 17 n)
      else .tail (address (start+20)) (put t 17 n)

structure Stack (domain : Nat → Prop) (v : Registers) : Prop where
  room : v 12+472 ≤ 2^64
  mapped : Mapped domain 472 (v 12)
  apart : v 12+472 ≤ base v ∨ v 2 ≤ v 12

variable {domain : Nat → Prop} {v w : Registers} {pc p len start n visits fuel : Nat}
  {m a : RAM} {s : Cpu} {text : List Nat}

theorem Stack.field {offset k : Nat} (stack : Stack domain v) (inside : offset+k ≤ 472) :
    Mapped domain k (v 12+offset) :=
  fun i lo hi => stack.mapped i (by omega) (by omega)

theorem Stack.read {offset k : Nat} (stack : Stack domain v) (h : Caller domain v pc p len)
    (inside : offset+k ≤ 472) :
    readLE (saved v m) k (v 12+offset) = readLE m k (v 12+offset) := by
  apply read_same
  intro i lo hi
  apply Spill.untouched_byte
  intro x mem
  have := spills x mem
  have := h.top
  have := stack.apart
  omega

theorem stride (small : n < 36) :
    rv.minus (rv.right (rv.left n 32) 28) (rv.right (rv.left n 32) 30) = 12*n := by
  change sub ((slli n 32) >>> 28) ((slli n 32) >>> 30) = _
  unfold sub slli
  rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
  rw [Nat.mod_eq_of_lt (show n * 2^32 < 2^64 by omega),
    show n * 2^32 / 2^28 = 16*n by omega, show n * 2^32 / 2^30 = 4*n by omega,
    show 16*n+2^64-4*n = 12*n+2^64 by omega, Nat.add_mod_right]
  exact Nat.mod_eq_of_lt (by omega)

theorem locate_values (index : w 14 = n+1) (small : n < 36) (room : w 12+472 ≤ 2^64) :
    locate rv w 10 = w 12+12*n ∧ locate rv w 14 = n := by
  have values (op : Alu) :
      let wide := op.left (op.plus (w 14) (2^64-1)) 32
      locate op w 10 = op.plus (w 12) (op.minus (op.right wide 28) (op.right wide 30)) ∧
        locate op w 14 = op.plus (w 14) (2^64-1) := ⟨rfl, rfl⟩
  have dec : rv.plus (w 14) (2^64-1) = n := by
    change (w 14+(2^64-1)) % 2^64 = n
    omega
  have eq := values rv
  dsimp only at eq
  rw [dec, stride small, show rv.plus (w 12) (12*n) = w 12+12*n from Nat.mod_eq_of_lt (by omega)] at eq
  exact eq

def stacked (v : Registers) (len n visits : Nat) :=
  put (locate rv (put (opened v len len) 14 (n+1))) 17 visits

theorem Locate.enter (code : Locate (loadLinked text 0) start) (image : Link.Image text)
    (push : Entry (loadLinked text 0) start) (ended : EndCode (loadLinked text 0) start)
    (entry : Ready s v (ptr start)) (ram : Covers s m domain)
    (h : Caller domain v pc p len) (input : OperandReader (v 12) p len m [])
    (stack : Stack domain v) (small : n < 36)
    (depth : readLE m 4 (v 12+460) = n+1)
    (count : readLE m 2 (v 12+12*n+34) = visits) :
    Link.AtPC text domain s 20 (if visits = 0 then start+143 else start+20)
      (stacked v len n visits) (saved v m) := by
  have hit := push.inspect image entry ram h input
  simp only [List.length_nil, Nat.sub_zero, ne_eq, not_true_eq_false, if_false] at hit
  let w := put (opened v len len) 14 (n+1)
  have := stack.room
  have last : Link.AtPC text domain s 12 (start+12) w (saved v m) := by
    apply hit.then_segment image (k := 2) (by decide)
    rw [ended.depth, show opened v len len 12 = v 12 from rfl,
      show rv.plus (v 12) 460 = v 12+460 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (stack.field (by decide))
      ((stack.read h (by decide)).trans depth) ?_
    dsimp only
    rw [show rv.signed 32 (n+1) = n+1 from if_pos (show n+1 < 2^31 by omega),
      if_neg (Nat.succ_ne_zero _)]
    exact Link.Reaches.tail _ _ _ _
  have addr : locate rv w 10 = v 12+12*n :=
    (locate_values (w := w) rfl small stack.room).1
  apply last.then_segment image (k := 8) (by decide)
  rw [code.last]
  dsimp only
  rw [addr, show rv.plus (v 12+12*n) 34 = v 12+12*n+34 from Nat.mod_eq_of_lt (by omega)]
  rw [Nat.add_assoc] at count
  rw [show v 12+12*n+34 = v 12+(12*n+34) from Nat.add_assoc ..]
  refine Link.Reaches.load (stack.field (by omega)) ((stack.read h (by omega)).trans count) ?_
  split <;> exact Link.Reaches.tail _ _ _ _

theorem stacked_kept (v : Registers) (len n visits : Nat) :
    Restores (opened v len len) (stacked v len n visits) := by
  intro i _ quiet
  have ne : i ≠ 10 ∧ i ≠ 14 ∧ i ≠ 15 ∧ i ≠ 17 := by simp [volatile] at quiet; omega
  simp only [stacked, locate, put, ne, ↓reduceIte]

theorem stacked_values (v : Registers) (len visits : Nat) (small : n < 36)
    (room : v 12+472 ≤ 2^64) :
    stacked v len n visits 10 = v 12+12*n ∧ stacked v len n visits 14 = n := by
  have fields (w : Registers) :
      put w 17 visits 10 = w 10 ∧ put w 17 visits 14 = w 14 := ⟨rfl, rfl⟩
  unfold stacked
  rw [(fields _).1, (fields _).2]
  exact locate_values (w := put (opened v len len) 14 (n+1)) rfl small room

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch

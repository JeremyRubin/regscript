import Lean.Util.CollectAxioms
import RegScript.RV64
import SailSlice

/-! Arithmetic correspondence after decoding. Each equality keeps Sail's
register effects and checks the computed result before narrowing it to a
register. Branches keep Sail's jump and exception handling. -/
namespace RegScript.RV64.SailProof

open LeanRV64D LeanRV64D.Defs LeanRV64D.Functions

noncomputable section

abbrev Word := BitVec 64

def unary (src dst : regidx) (f : Nat → Nat) : SailM ExecutionResult := do
  let x ← rX_bits src
  wX_bits dst (BitVec.ofNat 64 (f x.toNat))
  pure RETIRE_SUCCESS

def binary (a b dst : regidx) (f : Nat → Nat → Nat) : SailM ExecutionResult := do
  let x ← rX_bits a
  let y ← rX_bits b
  wX_bits dst (BitVec.ofNat 64 (f x.toNat y.toNat))
  pure RETIRE_SUCCESS

private theorem viaUnary {op : SailM ExecutionResult} {src dst : regidx} {f : Nat → Nat}
    (g : Word → Word)
    (h : op = (do wX_bits dst (g (← rX_bits src)); pure RETIRE_SUCCESS))
    (eq : ∀ x, (g x).toNat = f x.toNat) : op = unary src dst f := by
  have e : g = fun x => BitVec.ofNat 64 (f x.toNat) := by
    funext x
    rw [← eq, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [h, e]
  rfl

private theorem viaBinary {op : SailM ExecutionResult} {a b dst : regidx} {f : Nat → Nat → Nat}
    (g : Word → Word → Word)
    (h : op = (do wX_bits dst (g (← rX_bits a) (← rX_bits b)); pure RETIRE_SUCCESS))
    (eq : ∀ x y, (g x y).toNat = f x.toNat y.toNat) : op = binary a b dst f := by
  have e : g = fun x y => BitVec.ofNat 64 (f x.toNat y.toNat) := by
    funext x y
    rw [← eq, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [h, e]
  rfl

theorem signExtend {w : Nat} (hw : w ≤ 64) (x : BitVec w) :
    (x.signExtend 64).toNat = rv.signed w x.toNat := by
  change _ = sx w x.toNat
  rw [BitVec.toNat_signExtend, BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt (BitVec.toNat_lt_twoPow_of_le hw), BitVec.msb_eq_decide]
  unfold sx
  simp only [decide_eq_true_eq]
  split <;> split <;> omega

theorem signedKey_eq (x : BitVec 64) :
    (rv.signedKey x.toNat : Int) = x.toInt + 2^63 := by
  change ((x.toNat ^^^ 2^63 : Nat) : Int) = _
  have hx := x.isLt
  have div := Nat.xor_div_two_pow (a := x.toNat) (b := 2^63) (n := 63)
  have rem := Nat.xor_mod_two_pow (a := x.toNat) (b := 2^63) (n := 63)
  rw [Nat.mod_self, Nat.xor_zero] at rem
  rw [Nat.div_self (by decide)] at div
  rw [BitVec.toInt_eq_toNat_cond]
  by_cases h : x.toNat < 2^63
  · rw [show x.toNat / 2^63 = 0 by omega, Nat.zero_xor] at div
    omega
  · rw [show x.toNat / 2^63 = 1 by omega, Nat.xor_self] at div
    omega

/-- Data conversion at the memory interface, independent of the address
translation, access permissions and memory contents. -/
theorem loadValue {w : Nat} (hw : w ≤ 64) (unsigned : Bool) (value : BitVec w) :
    (extend_value unsigned value).toNat =
      if unsigned then value.toNat else rv.signed w value.toNat := by
  cases unsigned
  · exact signExtend hw value
  · change (value.setWidth 64).toNat = value.toNat
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (BitVec.toNat_lt_twoPow_of_le hw)]

theorem loadDouble (value : Word) : (extend_value false value).toNat = value.toNat := by
  change (value.signExtend 64).toNat = value.toNat
  rw [BitVec.toNat_signExtend, BitVec.setWidth_eq, Nat.sub_self, ite_self, Nat.add_zero]

theorem storeValues (x : Word) :
    (Sail.BitVec.extractLsb x 7 0).toNat = rv.byte x.toNat ∧
    (Sail.BitVec.extractLsb x 15 0).toNat = rv.half x.toNat ∧
    (Sail.BitVec.extractLsb x 31 0).toNat = rv.low x.toNat ∧
    (Sail.BitVec.extractLsb x 63 0).toNat = x.toNat := by
  simp only [Sail.BitVec.extractLsb, BitVec.extractLsb, BitVec.extractLsb',
    BitVec.toNat_ofNat, Nat.shiftRight_zero]
  exact ⟨rfl, rfl, rfl, Nat.mod_eq_of_lt x.isLt⟩

variable (a b d : regidx)

theorem add_eq : execute_RTYPE b a d .ADD = binary a b d rv.plus :=
  viaBinary (· + ·) rfl BitVec.toNat_add

theorem sub_eq : execute_RTYPE b a d .SUB = binary a b d rv.minus := by
  apply viaBinary (· - ·) rfl
  intro x y
  rw [BitVec.toNat_sub]
  change _ = (x.toNat + 2^64 - y.toNat) % 2^64
  have := y.isLt
  omega

theorem and_eq : execute_RTYPE b a d .AND = binary a b d rv.mask :=
  viaBinary (· &&& ·) rfl BitVec.toNat_and

theorem or_eq : execute_RTYPE b a d .OR = binary a b d rv.join :=
  viaBinary (· ||| ·) rfl BitVec.toNat_or

theorem xor_eq : execute_RTYPE b a d .XOR = binary a b d rv.xor :=
  viaBinary (· ^^^ ·) rfl BitVec.toNat_xor

private theorem ltU_eq (x y : Word) :
    (zero_extend (m := 64) (bool_to_bit (zopz0zI_u x y))).toNat = rv.ltU x.toNat y.toNat := by
  change (zero_extend (m := 64) (bool_to_bit (decide ((x.toNat : Int) < y.toNat)))).toNat =
    if x.toNat < y.toNat then 1 else 0
  simp only [Int.ofNat_lt]
  split <;> rename_i h <;> simp only [h, decide_true, decide_false] <;> rfl

private theorem ltS_eq (x y : Word) :
    (zero_extend (m := 64) (bool_to_bit (zopz0zI_s x y))).toNat =
      rv.ltU (rv.signedKey x.toNat) (rv.signedKey y.toNat) := by
  change (zero_extend (m := 64) (bool_to_bit (decide (x.toInt < y.toInt)))).toNat =
    if rv.signedKey x.toNat < rv.signedKey y.toNat then 1 else 0
  have hx := signedKey_eq x
  have hy := signedKey_eq y
  split
  · rw [decide_eq_true (by omega : x.toInt < y.toInt)]
    rfl
  · rw [decide_eq_false (by omega : ¬ x.toInt < y.toInt)]
    rfl

theorem slt_eq : execute_RTYPE b a d .SLT =
    binary a b d (fun x y => rv.ltU (rv.signedKey x) (rv.signedKey y)) :=
  viaBinary _ rfl ltS_eq

theorem sltu_eq : execute_RTYPE b a d .SLTU = binary a b d rv.ltU :=
  viaBinary _ rfl ltU_eq

theorem sll_eq :
    execute_RTYPE b a d .SLL = binary a b d (fun x y => rv.left x (y % 64)) := by
  apply viaBinary (fun x y => x <<< y.extractLsb 5 0) rfl
  intro x y
  change (x <<< (y.extractLsb 5 0).toNat).toNat = (x.toNat <<< (y.toNat % 64)) % 2^64
  simp only [BitVec.toNat_shiftLeft, BitVec.extractLsb, BitVec.extractLsb', BitVec.toNat_ofNat,
    Nat.shiftRight_zero]

theorem srl_eq :
    execute_RTYPE b a d .SRL = binary a b d (fun x y => rv.right x (y % 64)) := by
  apply viaBinary (fun x y => x >>> y.extractLsb 5 0) rfl
  intro x y
  change (x >>> (y.extractLsb 5 0).toNat).toNat = x.toNat >>> (y.toNat % 64)
  simp only [BitVec.toNat_ushiftRight, BitVec.extractLsb, BitVec.extractLsb',
    BitVec.toNat_ofNat, Nat.shiftRight_zero]

theorem addw_eq : execute_RTYPEW b a d .ADDW = binary a b d rv.addWord := by
  apply viaBinary (fun x y => (x.extractLsb 31 0 + y.extractLsb 31 0).signExtend 64) rfl
  intro x y
  rw [signExtend (by decide), BitVec.toNat_add]
  change sx 32 _ = sx 32 ((x.toNat + y.toNat) % 2^32)
  congr 1
  simp only [BitVec.extractLsb, BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_zero]
  exact (Nat.add_mod _ _ _).symm

theorem subw_eq : execute_RTYPEW b a d .SUBW = binary a b d rv.subWord := by
  apply viaBinary (fun x y => (x.extractLsb 31 0 - y.extractLsb 31 0).signExtend 64) rfl
  intro x y
  rw [signExtend (by decide), BitVec.toNat_sub]
  change sx 32 _ = sx 32 ((x.toNat + 2^64 - y.toNat) % 2^32)
  congr 1
  simp only [BitVec.extractLsb, BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_zero]
  have := y.isLt
  omega

private theorem leftWord_eq (x : Word) (n : Nat) :
    (((x.extractLsb 31 0) <<< (n % 32)).signExtend 64).toNat =
      rv.leftWord x.toNat n := by
  rw [signExtend (by decide), BitVec.toNat_shiftLeft]
  change sx 32 _ = sx 32 (((x.toNat <<< (n % 32)) % 2^64) % 2^32)
  rw [Nat.mod_mod_of_dvd _ (show 2^32 ∣ 2^64 by decide)]
  simp only [BitVec.extractLsb, BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_zero,
    Nat.shiftLeft_eq, Nat.mod_mul_mod]

private theorem shift_eq (x : Word) (n : Nat) :
    (((x.extractLsb 31 0) >>> (n % 32)).signExtend 64).toNat =
      rv.shift x.toNat n := by
  rw [signExtend (by decide), BitVec.toNat_ushiftRight]
  change sx 32 _ = sx 32 ((x.toNat % 2^32) >>> (n % 32))
  simp only [BitVec.extractLsb, BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_zero]

private theorem shiftAmount (x : Word) :
    ((x.extractLsb 31 0).extractLsb 4 0).toNat = x.toNat % 32 := by
  simp only [BitVec.extractLsb, BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_zero]
  exact Nat.mod_mod_of_dvd _ (show 32 ∣ 2^32 by decide)

theorem sllw_eq : execute_RTYPEW b a d .SLLW = binary a b d rv.leftWord := by
  apply viaBinary (fun x y =>
    (x.extractLsb 31 0 <<< ((y.extractLsb 31 0).extractLsb 4 0).toNat).signExtend 64) rfl
  intro x y
  rw [shiftAmount, leftWord_eq]

theorem srlw_eq : execute_RTYPEW b a d .SRLW = binary a b d rv.shift := by
  apply viaBinary (fun x y =>
    (x.extractLsb 31 0 >>> ((y.extractLsb 31 0).extractLsb 4 0).toNat).signExtend 64) rfl
  intro x y
  rw [shiftAmount, shift_eq]

variable (i : BitVec 12)

theorem addi_eq :
    execute_ITYPE i a d .ADDI = unary a d (fun x => rv.plus x (rv.signed 12 i.toNat)) := by
  apply viaUnary (fun x => x + i.signExtend 64) rfl
  intro x
  rw [BitVec.toNat_add, signExtend (by decide)]
  rfl

theorem andi_eq :
    execute_ITYPE i a d .ANDI = unary a d (fun x => rv.mask x (rv.signed 12 i.toNat)) := by
  apply viaUnary (fun x => x &&& i.signExtend 64) rfl
  intro x
  rw [BitVec.toNat_and, signExtend (by decide)]
  rfl

theorem ori_eq :
    execute_ITYPE i a d .ORI = unary a d (fun x => rv.join x (rv.signed 12 i.toNat)) := by
  apply viaUnary (fun x => x ||| i.signExtend 64) rfl
  intro x
  rw [BitVec.toNat_or, signExtend (by decide)]
  rfl

theorem xori_eq :
    execute_ITYPE i a d .XORI = unary a d (fun x => rv.xor x (rv.signed 12 i.toNat)) := by
  apply viaUnary (fun x => x ^^^ i.signExtend 64) rfl
  intro x
  rw [BitVec.toNat_xor, signExtend (by decide)]
  rfl

theorem slti_eq :
    execute_ITYPE i a d .SLTI = unary a d
      (fun x => rv.ltU (rv.signedKey x) (rv.signedKey (rv.signed 12 i.toNat))) := by
  apply viaUnary (fun x => zero_extend (m := 64) (bool_to_bit (zopz0zI_s x (i.signExtend 64)))) rfl
  intro x
  rw [ltS_eq, signExtend (by decide)]

theorem sltiu_eq :
    execute_ITYPE i a d .SLTIU = unary a d (fun x => rv.ltU x (rv.signed 12 i.toNat)) := by
  apply viaUnary (fun x => zero_extend (m := 64) (bool_to_bit (zopz0zI_u x (i.signExtend 64)))) rfl
  intro x
  rw [ltU_eq, signExtend (by decide)]

theorem addiw_eq :
    execute_ADDIW i a d = unary a d (fun x => rv.addWord x (rv.signed 12 i.toNat)) := by
  apply viaUnary (fun x => ((x + i.signExtend 64).extractLsb 31 0).signExtend 64) rfl
  intro x
  rw [signExtend (by decide)]
  simp only [BitVec.extractLsb, BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_zero,
    BitVec.toNat_add, signExtend (show 12 ≤ 64 by decide)]
  rw [Nat.mod_mod_of_dvd _ (show 2^32 ∣ 2^64 by decide)]
  rfl

theorem slliw_eq (n : BitVec 5) :
    execute_SHIFTIWOP n a d .SLLIW = unary a d (fun x => rv.leftWord x n.toNat) := by
  apply viaUnary (fun x => (x.extractLsb 31 0 <<< n.toNat).signExtend 64) rfl
  intro x
  simpa only [Nat.mod_eq_of_lt n.isLt] using leftWord_eq x n.toNat

theorem srliw_eq (n : BitVec 5) :
    execute_SHIFTIWOP n a d .SRLIW = unary a d (fun x => rv.shift x n.toNat) := by
  apply viaUnary (fun x => (x.extractLsb 31 0 >>> n.toNat).signExtend 64) rfl
  intro x
  simpa only [Nat.mod_eq_of_lt n.isLt] using shift_eq x n.toNat

theorem slli_eq (n : BitVec 6) :
    execute_SHIFTIOP n a d .SLLI = unary a d (fun x => rv.left x n.toNat) := by
  apply viaUnary (fun x => x <<< (n.extractLsb 5 0).toNat) rfl
  intro x
  simp only [BitVec.toNat_shiftLeft, BitVec.extractLsb, BitVec.extractLsb', BitVec.toNat_ofNat,
    Nat.shiftRight_zero, Nat.mod_eq_of_lt n.isLt]
  rfl

theorem srli_eq (n : BitVec 6) :
    execute_SHIFTIOP n a d .SRLI = unary a d (fun x => rv.right x n.toNat) := by
  apply viaUnary (fun x => x >>> (n.extractLsb 5 0).toNat) rfl
  intro x
  simp only [BitVec.toNat_ushiftRight, BitVec.extractLsb, BitVec.extractLsb', BitVec.toNat_ofNat,
    Nat.shiftRight_zero, Nat.mod_eq_of_lt n.isLt]
  rfl

theorem srai_eq (n : BitVec 6) :
    execute_SHIFTIOP n a d .SRAI = unary a d (fun x => srai x n.toNat) := by
  apply viaUnary (fun x => x.sshiftRight (n.extractLsb 5 0).toNat) rfl
  intro x
  simp only [srai, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.extractLsb, BitVec.extractLsb',
    Nat.shiftRight_zero]

theorem lui_eq (u : BitVec 20) :
    execute_UTYPE u d .LUI = (do
      wX_bits d (BitVec.ofNat 64 (rv.signed 32 (u.toNat * 4096)))
      pure RETIRE_SUCCESS) := by
  have h : ((u +++ 0#12).signExtend 64).toNat = rv.signed 32 (u.toNat * 4096) := by
    rw [signExtend (by decide), BitVec.toNat_append, Nat.shiftLeft_eq]
    simp
  rw [← h, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rfl

private theorem addOffset {w : Nat} (hw : w ≤ 64) (pc : Word) (off : BitVec w) :
    pc + off.signExtend 64 =
      BitVec.ofNat 64 (rv.plus pc.toNat (rv.signed w off.toNat)) := by
  have hd : (pc + off.signExtend 64).toNat =
      rv.plus pc.toNat (rv.signed w off.toNat) := by
    rw [BitVec.toNat_add, signExtend hw]
    rfl
  rw [← hd, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem auipc_eq (u : BitVec 20) :
    execute_UTYPE u d .AUIPC = (do
      let pc ← get_arch_pc ()
      wX_bits d (BitVec.ofNat 64 (auipc pc.toNat (sx 32 (u.toNat * 4096))))
      pure RETIRE_SUCCESS) := by
  have h : (u +++ 0#12).toNat = u.toNat * 4096 := by
    rw [BitVec.toNat_append, Nat.shiftLeft_eq]
    simp
  rw [← h]
  change (do
    let pc ← get_arch_pc ()
    wX_bits d (pc + (u +++ 0#12).signExtend 64)
    pure RETIRE_SUCCESS) = _
  simp only [addOffset (show 20+12 ≤ 64 by decide)]
  rfl

private theorem clearBit (x : Word) :
    (Sail.BitVec.update x 0 0#1).toNat = x.toNat &&& (2^64 - 2) := by
  unfold Sail.BitVec.update Sail.BitVec.updateSubrange'
  rw [BitVec.toNat_or, BitVec.toNat_and]
  change ((2^64 - 2) &&& x.toNat) ||| 0 = _
  rw [Nat.or_zero, Nat.and_comm]

private theorem jalrAddr (base : Word) :
    Sail.BitVec.update (base + i.signExtend 64) 0 0#1 =
      BitVec.ofNat 64 (jalrTarget base.toNat (sx 12 i.toNat)) := by
  have h : (Sail.BitVec.update (base + i.signExtend 64) 0 0#1).toNat =
      jalrTarget base.toNat (sx 12 i.toNat) := by
    rw [clearBit, BitVec.toNat_add, signExtend (by decide)]
    rfl
  rw [← h, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- A failed jump returns the Sail exception without writing the link. -/
def jumpAndLink (dst : regidx) (link target : Word) : SailM ExecutionResult := do
  match ← jump_to target with
  | .Retire_Success () =>
    wX_bits dst link
    pure RETIRE_SUCCESS
  | failure => pure failure

theorem jal_eq (off : BitVec 21) :
    execute_JAL off d = (do
      let link ← get_next_pc ()
      let pc ← readReg Register.PC
      jumpAndLink d link (BitVec.ofNat 64 (add pc.toNat (sx 21 off.toNat)))) := by
  change (do
    let link ← get_next_pc ()
    let pc ← readReg Register.PC
    jumpAndLink d link (pc + off.signExtend 64)) = _
  simp only [addOffset (show 21 ≤ 64 by decide)]
  rfl

theorem jalr_eq :
    execute_JALR i a d = (do
      update_elp_state a
      let link ← get_next_pc ()
      let base ← rX_bits a
      jumpAndLink d link (BitVec.ofNat 64 (jalrTarget base.toNat (sx 12 i.toNat)))) := by
  change (do
    update_elp_state a
    let link ← get_next_pc ()
    let base ← rX_bits a
    jumpAndLink d link (Sail.BitVec.update (base + i.signExtend 64) 0 0#1)) = _
  simp only [jalrAddr]

/-- Both successors still belong to Sail. Only the condition, address addition
and sign extension use RegScript's arithmetic. -/
def branch (src t : regidx) (offset : BitVec 13) (take : Nat → Nat → Bool) :
    SailM ExecutionResult := do
  let taken ← (show SailM Bool from do
    pure (take (← rX_bits src).toNat (← rX_bits t).toNat))
  if taken then
    let pc ← readReg LeanRV64D.Defs.Register.PC
    jump_to (BitVec.ofNat 64 (rv.plus pc.toNat (rv.signed 13 offset.toNat)))
  else pure RETIRE_SUCCESS

private theorem viaBranch {op : SailM ExecutionResult} {a b : regidx}
    {offset : BitVec 13} {f : Nat → Nat → Bool} (g : Word → Word → Bool)
    (h : op = (do
      let taken ← (show SailM Bool from do pure (g (← rX_bits a) (← rX_bits b)))
      if taken then
        jump_to ((← readReg LeanRV64D.Defs.Register.PC) + offset.signExtend 64)
      else pure RETIRE_SUCCESS))
    (eq : ∀ x y, g x y = f x.toNat y.toNat) : op = branch a b offset f := by
  have e : g = fun x y => f x.toNat y.toNat := by
    funext x y
    exact eq x y
  rw [h, e]
  simp only [addOffset (show 13 ≤ 64 by decide)]
  rfl

variable (off : BitVec 13)

theorem beq_eq : execute_BTYPE off b a .BEQ = branch a b off (fun x y => decide (x = y)) := by
  apply viaBranch (· == ·) rfl
  intro x y
  apply Bool.eq_iff_iff.mpr
  simp [BitVec.toNat_inj]

theorem bne_eq : execute_BTYPE off b a .BNE = branch a b off (fun x y => decide (x ≠ y)) := by
  apply viaBranch (· != ·) rfl
  intro x y
  apply Bool.eq_iff_iff.mpr
  simp [BitVec.toNat_inj]

theorem bltu_eq : execute_BTYPE off b a .BLTU = branch a b off (fun x y => decide (x < y)) := by
  apply viaBranch (fun x y => decide ((x.toNat : Int) < y.toNat)) rfl
  intro x y
  simp

theorem bgeu_eq : execute_BTYPE off b a .BGEU = branch a b off (fun x y => decide (x ≥ y)) := by
  apply viaBranch (fun x y => decide ((x.toNat : Int) ≥ y.toNat)) rfl
  intro x y
  simp

theorem blt_eq : execute_BTYPE off b a .BLT =
    branch a b off (fun x y => decide (rv.signedKey x < rv.signedKey y)) := by
  apply viaBranch (fun x y => decide (x.toInt < y.toInt)) rfl
  intro x y
  have hx := signedKey_eq x
  have hy := signedKey_eq y
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  omega

theorem bge_eq : execute_BTYPE off b a .BGE =
    branch a b off (fun x y => decide (rv.signedKey x ≥ rv.signedKey y)) := by
  apply viaBranch (fun x y => decide (x.toInt ≥ y.toInt)) rfl
  intro x y
  have hx := signedKey_eq x
  have hy := signedKey_eq y
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  omega

/-- Sail obtains the low product by slicing a widened signed product. -/
private theorem lowProduct (n : Int) :
    (((Sail.get_slice_int 128 n 0).extractLsb 63 0).toNat) = (BitVec.ofInt 64 n).toNat := by
  simp only [Sail.get_slice_int, BitVec.extractLsb, BitVec.extractLsb', BitVec.toNat_ofNat,
    BitVec.toNat_ofInt, Nat.shiftRight_zero]
  omega

theorem mul_eq :
    execute_MUL b a d ⟨.Low, .Signed, .Signed⟩ = binary a b d rv.mul := by
  apply viaBinary (fun x y => (Sail.get_slice_int 128 (x.toInt * y.toInt) 0).extractLsb 63 0) rfl
  intro x y
  rw [lowProduct, BitVec.ofInt_mul, BitVec.ofInt_toInt, BitVec.ofInt_toInt, BitVec.toNat_mul]
  rfl

theorem mulhu_eq :
    execute_MUL b a d ⟨.High, .Unsigned, .Unsigned⟩ = binary a b d rv.mulHigh := by
  apply viaBinary (fun x y =>
    (Sail.get_slice_int 128 ((x.toNat : Int) * y.toNat) 0).extractLsb 127 64) rfl
  intro x y
  have fits : x.toNat * y.toNat < 2^128 := by
    rw [show 128 = 64 + 64 by rfl, Nat.pow_add]
    exact Nat.mul_lt_mul_of_lt_of_lt x.isLt y.isLt
  change _ = x.toNat * y.toNat / 2^64
  simp only [← Int.natCast_mul, Sail.get_slice_int, BitVec.extractLsb, BitVec.extractLsb',
    BitVec.toNat_ofNat, BitVec.ofInt_natCast, Nat.shiftRight_eq_div_pow]
  omega

private theorem quotient (x y : Word) :
    (Sail.get_slice_int 64 (if ((y.toNat : Int) == 0) then -1
      else Int.tdiv x.toNat y.toNat) 0).toNat = rv.divide x.toNat y.toNat := by
  change _ = divu x.toNat y.toNat
  unfold divu
  by_cases hy : y.toNat = 0
  · simp only [hy, Int.natCast_zero, beq_self_eq_true, if_true]
    decide
  · have hl := Nat.lt_of_le_of_lt (Nat.div_le_self x.toNat y.toNat) x.isLt
    have hn : (y.toNat : Int) ≠ 0 := by omega
    simp only [beq_iff_eq, hn, hy, if_false, Int.natCast_tdiv_eq_ediv, ← Int.natCast_ediv,
      Sail.get_slice_int, BitVec.extractLsb', BitVec.toNat_ofNat, BitVec.ofInt_natCast,
      Nat.shiftRight_zero]
    rw [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hl (show 2^64 ≤ 2^(0+64+1) by decide)),
      Nat.mod_eq_of_lt hl]

theorem divu_eq : execute_DIV b a d true = binary a b d rv.divide :=
  viaBinary _ rfl quotient

private theorem quotientWord (x y : BitVec 32) :
    (Sail.get_slice_int 32 (if ((y.toNat : Int) == 0) then -1
      else Int.tdiv x.toNat y.toNat) 0).toNat =
      if y.toNat = 0 then 2^32-1 else x.toNat / y.toNat := by
  by_cases hy : y.toNat = 0
  · simp only [hy, Int.natCast_zero, beq_self_eq_true, if_true]
    decide
  · have hl := Nat.lt_of_le_of_lt (Nat.div_le_self x.toNat y.toNat) x.isLt
    have hn : (y.toNat : Int) ≠ 0 := by omega
    simp only [beq_iff_eq, hn, hy, if_false, Int.natCast_tdiv_eq_ediv, ← Int.natCast_ediv,
      Sail.get_slice_int, BitVec.extractLsb', BitVec.toNat_ofNat, BitVec.ofInt_natCast,
      Nat.shiftRight_zero]
    rw [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hl (show 2^32 ≤ 2^(0+32+1) by decide)),
      Nat.mod_eq_of_lt hl]

theorem divuw_eq : execute_DIVW b a d true = binary a b d rv.divideWord := by
  apply viaBinary (fun x y =>
    let lo := (x.extractLsb 31 0).toNat
    let den := (y.extractLsb 31 0).toNat
    (Sail.get_slice_int 32 (if ((den : Int) == 0) then -1 else Int.tdiv lo den) 0).signExtend 64) rfl
  intro x y
  rw [signExtend (by decide), quotientWord]
  simp only [BitVec.extractLsb, BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_zero]
  rfl

end

/- Sail's jump_to depends on this platform setting. Only jump and branch proofs may
depend on it. Reject placeholders, native evaluation and other axioms. -/
#check (sys_enable_experimental_extensions : Unit → Bool)
open Lean in
run_cmd do
  for (name, decl) in (← getEnv).constants.map₂.toList do
    if decl.isTheorem then
      let isJump := [``jal_eq, ``jalr_eq, ``viaBranch, ``beq_eq, ``bne_eq, ``bltu_eq, ``bgeu_eq, ``blt_eq,
        ``bge_eq].contains name
      for ax in ← collectAxioms name do
        if isJump && ax == ``sys_enable_experimental_extensions then continue
        unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
          throwError "unexpected axiom {ax} in {name}"

end RegScript.RV64.SailProof

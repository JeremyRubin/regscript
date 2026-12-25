import Lean.Util.CollectAxioms
import Execution.Decode
import RegScript.RV64
import RegScript.RVImage
import RegScript.RVLeaves
import RegScript.RVLinkedImages
import RegScript.RV.Load.Image
import RegScript.RV.Reserve.Image

/-! Compare model instructions with Sail decoding and re-encoding.
No raw instruction bits are available to `toSail`. -/
namespace RegScript.RV64.SailProof

noncomputable section

open LeanRV64D.Defs LeanRV64D.Functions Sail.ConcurrencyInterfaceV1

namespace Operand

def field (n x : Nat) : Option (BitVec n) :=
  if x < 2^n then some (BitVec.ofNat n x) else none

def reg (x : Nat) : Option regidx := do
  return .Regidx (← field 5 x)

def imm (n x : Nat) : Option (BitVec n) := do
  let bits := BitVec.ofNat n x
  guard (sx n bits.toNat == x)
  return bits

def upper (x : Nat) : Option (BitVec 20) := do
  let bits := BitVec.ofNat 20 (x >>> 12)
  guard (sx 32 (bits.toNat * 4096) == x)
  return bits

/-- Recover the signed byte displacement from an absolute word index.
Check the reconstructed address to reject truncation and sentinels. -/
def offset (n pc target : Nat) : Option (BitVec n) := do
  let bits := BitVec.ofNat n (sub (4*target) (4*pc))
  guard (add (4*pc) (sx n bits.toNat) == 4*target)
  return bits

end Operand

open Operand in
/-- Operand positions follow `RV64.step`. All registers, signed immediates
and shift counts must fit their instruction fields exactly. -/
def toSail (pc : Nat) (ins : Insn) : Option instruction := do
  let .mk op d a b := ins
  let x ← reg a
  match op with
  | .ret => return .JALR (0#12, ← reg 1, ← reg 0)
  | .tail => return .JALR (0#12, x, ← reg 0)
  | .jump => return .JAL (← offset 21 pc d, ← reg 0)
  | .jal => return .JAL (← offset 21 pc b, ← reg d)
  | .jalr => return .JALR (← imm 12 b, x, ← reg d)
  | .auipc => return .UTYPE (← upper b, ← reg d, .AUIPC)
  | .lui => return .UTYPE (← upper b, ← reg d, .LUI)
  | .beq => return .BTYPE (← offset 13 pc d, ← reg b, x, .BEQ)
  | .bne => return .BTYPE (← offset 13 pc d, ← reg b, x, .BNE)
  | .blt => return .BTYPE (← offset 13 pc d, ← reg b, x, .BLT)
  | .bge => return .BTYPE (← offset 13 pc d, ← reg b, x, .BGE)
  | .bltu => return .BTYPE (← offset 13 pc d, ← reg b, x, .BLTU)
  | .bgeu => return .BTYPE (← offset 13 pc d, ← reg b, x, .BGEU)
  | .sb => return .STORE (← imm 12 b, ← reg d, x, 1)
  | .sh => return .STORE (← imm 12 b, ← reg d, x, 2)
  | .sw => return .STORE (← imm 12 b, ← reg d, x, 4)
  | .sd => return .STORE (← imm 12 b, ← reg d, x, 8)
  | .lb => return .LOAD (← imm 12 b, x, ← reg d, false, 1)
  | .lh => return .LOAD (← imm 12 b, x, ← reg d, false, 2)
  | .lw => return .LOAD (← imm 12 b, x, ← reg d, false, 4)
  | .ld => return .LOAD (← imm 12 b, x, ← reg d, false, 8)
  | .lbu => return .LOAD (← imm 12 b, x, ← reg d, true, 1)
  | .lhu => return .LOAD (← imm 12 b, x, ← reg d, true, 2)
  | .lwu => return .LOAD (← imm 12 b, x, ← reg d, true, 4)
  | .addi => return .ITYPE (← imm 12 b, x, ← reg d, .ADDI)
  | .slti => return .ITYPE (← imm 12 b, x, ← reg d, .SLTI)
  | .sltiu => return .ITYPE (← imm 12 b, x, ← reg d, .SLTIU)
  | .andi => return .ITYPE (← imm 12 b, x, ← reg d, .ANDI)
  | .ori => return .ITYPE (← imm 12 b, x, ← reg d, .ORI)
  | .xori => return .ITYPE (← imm 12 b, x, ← reg d, .XORI)
  | .slli => return .SHIFTIOP (← field 6 b, x, ← reg d, .SLLI)
  | .srli => return .SHIFTIOP (← field 6 b, x, ← reg d, .SRLI)
  | .srai => return .SHIFTIOP (← field 6 b, x, ← reg d, .SRAI)
  | .addiw => return .ADDIW (← imm 12 b, x, ← reg d)
  | .slliw => return .SHIFTIWOP (← field 5 b, x, ← reg d, .SLLIW)
  | .srliw => return .SHIFTIWOP (← field 5 b, x, ← reg d, .SRLIW)
  | .add => return .RTYPE (← reg b, x, ← reg d, .ADD)
  | .sub => return .RTYPE (← reg b, x, ← reg d, .SUB)
  | .sll => return .RTYPE (← reg b, x, ← reg d, .SLL)
  | .srl => return .RTYPE (← reg b, x, ← reg d, .SRL)
  | .slt => return .RTYPE (← reg b, x, ← reg d, .SLT)
  | .sltu => return .RTYPE (← reg b, x, ← reg d, .SLTU)
  | .and => return .RTYPE (← reg b, x, ← reg d, .AND)
  | .or => return .RTYPE (← reg b, x, ← reg d, .OR)
  | .xor => return .RTYPE (← reg b, x, ← reg d, .XOR)
  | .addw => return .RTYPEW (← reg b, x, ← reg d, .ADDW)
  | .subw => return .RTYPEW (← reg b, x, ← reg d, .SUBW)
  | .sllw => return .RTYPEW (← reg b, x, ← reg d, .SLLW)
  | .srlw => return .RTYPEW (← reg b, x, ← reg d, .SRLW)
  | .mul => return .MUL (← reg b, x, ← reg d, ⟨.Low, .Signed, .Signed⟩)
  | .mulhu => return .MUL (← reg b, x, ← reg d, ⟨.High, .Unsigned, .Unsigned⟩)
  | .divuw => return .DIVW (← reg b, x, ← reg d, true)
  | .divu => return .DIV (← reg b, x, ← reg d, true)
  | .illegal => none

/-- The M-extension condition used below has a concrete witness. -/
theorem mEnabled : ∃ s : Cpu, currentlyEnabled .Ext_M s = .ok true s := by
  let s : Cpu := { (default : Cpu) with
    regs := (default : Cpu).regs.insert Register.misa (4096#64 : BitVec 64) }
  have h : s.regs.get? Register.misa = some (4096#64 : BitVec 64) := by
    simp [s]
  have read : LeanRV64D.readReg Register.misa s = .ok (4096#64 : BitVec 64) s := by
    unfold LeanRV64D.readReg PreSail.readReg
    simp only [Bind.bind, EStateM.bind,
      show (MonadState.get : SailM Cpu) s = .ok s s from rfl, h]
    rfl
  refine ⟨s, ?_⟩
  rw [currentlyEnabled]
  simp only [Bind.bind, EStateM.bind, read]
  rw [hartSupports]
  rfl

private theorem zmmul_of_m (s : Cpu) (m : currentlyEnabled .Ext_M s = .ok true s) :
    currentlyEnabled .Ext_Zmmul s = .ok true s := by
  rw [currentlyEnabled]
  simp only [Bind.bind, EStateM.bind, m]
  rw [Bool.or_true]
  rfl

/-- For M instructions the encoder queries the hardware extension settings.
All other cases require equality of the entire Sail computation to `pure`. -/
def Encodes (pc : Nat) (i : Insn) (w : Nat) : Prop :=
  match toSail pc i with
  | some op =>
    match i with
    | .mk .mul .. | .mk .mulhu .. | .mk .divu .. | .mk .divuw .. =>
      ∀ s : Cpu, currentlyEnabled .Ext_M s = .ok true s →
        encdec_forwards op s = .ok (BitVec.ofNat 32 w) s
    | _ => encdec_forwards op = pure (BitVec.ofNat 32 w)
  | none => False

def Agrees (pc : Nat) (i : Insn) (w : Nat) : Prop :=
  Encodes pc i w ∧ match toSail pc i with
    | some op => Decodes w op
    | none => False

private def AllEncoded : Nat → List Insn → List Nat → Prop
  | _, [], [] => True
  | pc, i::is, a::b::c::d::rest =>
    Agrees pc i (a+b*256+c*65536+d*16777216) ∧ AllEncoded (pc+1) is rest
  | _, _, _ => False

def RoundTrips (loader : List Nat → Nat → List Insn) (bytes : List Nat) : Prop :=
  AllEncoded 0 (loader bytes 0) bytes

/-- Select a little-endian word by its zero-based instruction index. -/
def wordAt : List Nat → Nat → Option Nat
  | a::b::c::d::_, 0 => some (a+b*256+c*65536+d*16777216)
  | _::_::_::_::rest, n+1 => wordAt rest n
  | _, _ => none

private theorem AllEncoded.lookup {pc n : Nat} {code : List Insn} {bytes : List Nat}
    {i : Insn} (ok : AllEncoded pc code bytes) (atPC : code[n]? = some i) :
    ∃ w, wordAt bytes n = some w ∧ Agrees (pc+n) i w := by
  induction n generalizing pc code bytes with
  | zero =>
    cases code with
    | nil => simp at atPC
    | cons a rest =>
      obtain rfl := Option.some.inj atPC
      match bytes with
      | _::_::_::_::_ => exact ⟨_, rfl, ok.1⟩
      | [] | [_] | [_,_] | [_,_,_] => exact False.elim ok
  | succ n ih =>
    cases code with
    | nil => simp at atPC
    | cons a rest =>
      match bytes with
      | _::_::_::_::bs =>
        rw [wordAt, show pc + (n+1) = pc+1+n by omega]
        exact ih (pc := pc+1) (code := rest) ok.2 atPC
      | [] | [_] | [_,_] | [_,_,_] => exact False.elim ok

theorem RoundTrips.lookup {loader : List Nat → Nat → List Insn} {bytes : List Nat}
    {pc : Nat} {i : Insn} (ok : RoundTrips loader bytes) (atPC : (loader bytes 0)[pc]? = some i) :
    ∃ w, wordAt bytes pc = some w ∧ Agrees pc i w := by
  simpa only [Nat.zero_add] using AllEncoded.lookup ok atPC

set_option maxHeartbeats 10000000
set_option maxRecDepth 65536

macro "roundTrip" : tactic => `(tactic|
  repeat' first
    | exact True.intro
    | apply And.intro
    | rfl
    | checkDecode
    | (intro s m
       have z := zmmul_of_m s m
       unfold encdec_forwards
       simp only [Bind.bind, EStateM.bind, m, z]
       rfl))

theorem slot_encodes : RoundTrips load slotBytes := by roundTrip
theorem uleb_encodes : RoundTrips load ulebBytes := by roundTrip

theorem rsByte_encodes : RoundTrips load rsByteBytes := by roundTrip
theorem rsTake_encodes : RoundTrips load rsTakeBytes := by roundTrip
theorem rsCompact_encodes : RoundTrips load rsCompactBytes := by roundTrip
theorem units_encodes : RoundTrips load unitsBytes := by roundTrip
theorem debit_encodes : RoundTrips load debitBytes := by roundTrip
theorem chargeRepeat_encodes : RoundTrips load chargeRepeatBytes := by roundTrip
theorem blocks_encodes : RoundTrips load blocksBytes := by roundTrip
theorem vectorWork_encodes : RoundTrips load vectorWorkBytes := by roundTrip
theorem pathBlocks_encodes : RoundTrips load pathBlocksBytes := by roundTrip
theorem pathWork_encodes : RoundTrips load pathWorkBytes := by roundTrip
theorem declaredPathWork_encodes : RoundTrips load declaredPathWorkBytes := by roundTrip
theorem chainWork_encodes : RoundTrips load chainWorkBytes := by roundTrip
theorem declaredChainWork_encodes : RoundTrips load declaredChainWorkBytes := by roundTrip
theorem le16_encodes : RoundTrips load le16Bytes := by roundTrip
theorem le32_encodes : RoundTrips load le32Bytes := by roundTrip
theorem take_encodes : RoundTrips load takeBytes := by roundTrip
theorem smaller_encodes : RoundTrips load smallerBytes := by roundTrip
theorem floorLog2_encodes : RoundTrips load floorLog2Bytes := by roundTrip
theorem startBits_encodes : RoundTrips load startBitsBytes := by roundTrip
theorem zstdField_encodes : RoundTrips load zstdFieldBytes := by roundTrip
theorem advance_encodes : RoundTrips load advanceBytes := by roundTrip
theorem look_encodes : RoundTrips load lookBytes := by roundTrip
theorem readPrefix_encodes : RoundTrips load readPrefixBytes := by roundTrip
theorem destination_encodes : RoundTrips load destinationBytes := by roundTrip
theorem resolveOffset_encodes : RoundTrips load resolveOffsetBytes := by roundTrip

theorem skipLiteral_encodes : RoundTrips loadLinked skipLiteralBytes := by roundTrip
theorem skipVector_encodes : RoundTrips loadLinked skipVectorBytes := by roundTrip
theorem reserve_encodes : RoundTrips loadLinked reserveBytes := by roundTrip
theorem readLiterals_encodes : RoundTrips loadLinked readLiteralsBytes := by roundTrip
theorem copyLiterals_encodes : RoundTrips loadLinked copyLiteralsBytes := by roundTrip
theorem emitLiterals_encodes : RoundTrips loadLinked emitLiteralsBytes := by roundTrip
theorem emitPagedMatch_encodes : RoundTrips loadLinked emitPagedMatchBytes := by roundTrip
theorem z16Size_encodes : RoundTrips loadLinked z16SizeBytes := by roundTrip

end

/- Compare actual theorem types to the images exported by the generators.
New images must also have a proof using the right loader. -/
open Lean in
run_cmd do
  let env ← getEnv
  let proofs := env.constants.map₂.toList.map (·.2)
  let mut count : Nat := 0
  for (mod, loader) in [(`RegScript.RVImage, ``load),
      (`RegScript.RVLeaves, ``load), (`RegScript.RVLinkedImages, ``loadLinked),
      (`RegScript.RV.Load.Image, ``loadLinked), (`RegScript.RV.Reserve.Image, ``loadLinked)] do
    let some idx := env.getModuleIdx? mod | throwError "missing {mod}"
    for defn in env.header.moduleData[idx.toNat]!.constants do
      if defn.name.getPrefix == `RegScript.RV64 && defn.name.toString.endsWith "Bytes" then
        let expected := mkApp2 (mkConst ``RoundTrips) (mkConst loader) (mkConst defn.name)
        unless proofs.any (fun decl => decl.isTheorem && decl.type == expected) do
          throwError "missing round trip for {defn.name}"
        count := count + 1
  logInfo m!"Checked {count} RV64 images against Sail decoding and encoding"

/- The complete encoder imports the same platform flag as Sail's jumps. -/
open Lean in
run_cmd do
  for (name, decl) in (← getEnv).constants.map₂.toList do
    if decl.isTheorem then
      for ax in ← collectAxioms name do
        unless [``propext, ``Classical.choice, ``Quot.sound,
            ``sys_enable_experimental_extensions].contains ax do
          throwError "unexpected axiom {ax} in {name}"

end RegScript.RV64.SailProof

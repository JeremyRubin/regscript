import RegScript.Nano.Symbolic.ChainRounds
import RegScript.Nano.Symbolic.StreamLiteral

namespace RegScript.NanoBase.Symbolic.Frame
open Std.Tactic.BVDecide ShaMessage

theorem index_eq (env : BVExpr.Assignment) (v : Value) (short : v.length ≤ 8) :
    ((number v).eval env).toNat = VM.unsigned (readValue env v) := by
  have bound := VM.unsigned_lt (readValue env v)
  have len : (readValue env v).length ≤ 8 := by simpa [readValue] using short
  have fit : VM.unsigned (readValue env v) < 2^64 :=
    Nat.lt_of_lt_of_le bound (show _ ≤ 256^8 from Nat.pow_le_pow_right (by decide) len)
  change (value64 env (number v)).toNat = _
  rw [number_eq]
  exact Nat.mod_eq_of_lt fit

def chainBody (dst : Nat) (state : Value) (start : BVExpr 64) (stop width size : Nat)
    (parts : List Value) : Handler :=
  let pre := parts.flatten
  ensure (parts.length ≤ 62 ∧ pre.length + width + size ≤ 1024 ∧ state.length = size) <|
    fun args s =>
      let digest := chainRounds pre width size start 0 stop state
      lengths start (fun first =>
        charge (Compute.chain pre.length parts.length width size (stop-first))
          (counted (stop-first) ((stop-first) * VM.blocks (pre.length+width+size))
            (lastStep (write dst digest))) args s) (stop+1)

def chain (os : List Nat) (dst : Nat) : Handler :=
  operand os fun state => operand os fun start =>
  nextByte fun stop => nextByte fun packed =>
  ensure (start.length ≤ 8) <|
  segments os (chainBody dst state (number start) stop.toNat
    (1 + packed.toNat/32) (1 + packed.toNat%32))

theorem chainBody_eq {env : BVExpr.Assignment} {ctx : VM.Context}
    (sha : ctx.sha256 = Hash.sha256) (dst : Nat) (state : Value) (start : BVExpr 64)
    (stop width size : Nat) (parts : List Value) (limit : stop ≤ 255)
    (lo : 1 ≤ width) (hi : width ≤ 8) (small : size ≤ 32) :
    let pre := parts.flatten.length
    let first := (start.eval env).toNat
    let rounds := stop-first
    Correct env ctx (chainBody dst state start stop width size parts) (do
      guard (parts.length ≤ 62 ∧ pre + width + size ≤ 1024 ∧ state.length = size ∧ first ≤ stop)
      ReleaseMachine.debit (Compute.chain pre parts.length width size rounds)
      let digest ← liftM (CSource.ReleaseHashRounds.chain false ctx (parts.map (readValue env))
        width size first stop (readValue env state))
      ReleaseMachine.hashCount rounds (rounds * VM.blocks (pre+width+size))
      ReleaseMachine.write dst digest) := by
  dsimp only [chainBody]
  intro args s t h
  simp only [ensure, guard]
  split
  · rename_i shape
    rw [lengths_eq _ _ _ _ (by omega)]
    change Option.Rel _ (if (start.eval env).toNat < stop+1 then _ else _) _
    by_cases ok : (start.eval env).toNat ≤ stop
    · rw [if_pos (by omega), if_pos ⟨shape.1,shape.2.1,shape.2.2,ok⟩]
      have digest := chainRounds_eq sha env parts.flatten width size start 0 stop state
        shape.2.2 small (by omega)
      simp only [Nat.zero_add, Nat.zero_max] at digest
      have flat : (parts.map (readValue env)).flatten = readValue env parts.flatten := by
        simp only [readValue, List.map_flatten]; rfl
      simp only [CSource.ReleaseHashRounds.chain, guard, lo, hi, ok, limit, and_self,
        ↓reduceIte, Bool.false_eq_true, pure_bind, BaseMode.chain_eq, flat, digest]
      exact (charge_eq _ (counted_eq _ _ (writeLast_eq dst _))) args s t h
    · rw [if_neg (by omega), if_neg (by omega)]
      exact .none
  · rw [if_neg (by omega)]
    exact .none

theorem chain_eq {env : BVExpr.Assignment} (host : ReleaseMachine.Host)
    (os : List Nat) (dst : Nat) (sha : host.context.sha256 = Hash.sha256) :
    Correct env host.context (chain os dst)
      (ReleaseMachine.chain false Compute.chain host os.head? dst) := by
  simp only [chain, ReleaseMachine.chain, ReleaseMachine.withIndex, ReleaseMachine.readValue,
    CSource.ReleaseEffects.operand_eq, CSource.ReleaseEffects.choose_eq,
    CSource.ReleaseEffects.segments_eq, ReleaseMachine.effects, Bool.false_eq_true, ↓reduceIte]
  refine operand_eq os fun state => operand_eq os fun start =>
    nextByte_eq fun stop => nextByte_eq fun packed => ?_
  have len (v : Value) : (readValue env v).length = v.length := List.length_map _
  rw [len start]
  refine ensure_eq _ fun short => segments_eq os fun parts => ?_
  have flatLen : (parts.map (readValue env)).flatten.length = parts.flatten.length := by
    simp only [readValue, List.length_flatten, List.map_map, Function.comp_def, List.length_map]
  rw [flatLen, List.length_map, len state, ← index_eq env start short]
  have bound := packed.toNat_lt
  exact chainBody_eq sha dst state (number start) stop.toNat _ _ parts
    (by have := stop.toNat_lt; omega) (by omega) (by omega) (by omega)

end RegScript.NanoBase.Symbolic.Frame

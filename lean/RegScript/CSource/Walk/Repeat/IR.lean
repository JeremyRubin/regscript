import RegScript.CSource.Walk.Repeat.Memory
import RegScript.CSource.Clang.Verifier
import RegScript.Verifier.Source.Walk

namespace RegScript.CSource.Repeat.IR
open RestrictedC.Verifier (Expr Stmt Program)

private def address : Expr → Option Field
  | .arrow "visits_left" "uint16_t" (.load (.param "f" "Frame *")) => some .visits
  | .arrow "repeat_len" "uint8_t" (.load (.param "f" "Frame *")) => some .length
  | .arrow "resume" "uint32_t" (.load (.param "f" "Frame *")) => some .stop
  | .unary "*" "uint8_t" (.load (.param "ordinal" "uint8_t *")) => some .ordinal
  | .arrow "ordinal" "uint8_t" (.load (.param "m" "Machine *")) => some .machineOrdinal
  | .arrow "pos" "size_t" (.load (.param "r" "Reader *")) => some .cursor
  | _ => none

private def typed : String → Scalar → Bool
  | "uint8_t", .byte _ | "uint16_t", .half _ | "uint32_t", .word _ | "size_t", .size _ => true
  | _, _ => false

/-- Only side-effect-free operands may occur on both sides of a binary
operator. The width of the subtraction is fixed before the size_t cast. -/
private def value (p : Locations) (h : Heap) : Expr → Option Scalar
  | .load x => do
    let v ← h (p.addr (← address x))
    guard (typed x.ty v)
    return v
  | .convert .integral "uint32_t" x => do
    let .byte n ← value p h x | none
    return .word n.toUInt32
  | .convert .integral "size_t" x => do
    let .word n ← value p h x | none
    return .size n.toUInt64
  | .op "-" "uint32_t" x y => do
    let .word a ← value p h x | none
    let .word b ← value p h y | none
    return .word (a - b)
  | _ => none

/-- An update returns the old value for postfix and the stored value
for prefix. Exclude two unsequenced writes to the same scalar. -/
private def update (p : Locations) (h : Heap) (dst : Option Field)
    (post : Bool) (op ty : String) (x : Expr) : Option (Scalar × Heap) := do
  let f ← address x
  guard (dst ≠ some f && ty == x.ty)
  let old ← h (p.addr f)
  let next ← match op,ty,old with
    | "++", "uint8_t", .byte n => some (Scalar.byte (n + 1))
    | "--", "uint16_t", .half n => some (Scalar.half (n - 1))
    | _,_,_ => none
  return (if post then old else next, put p h f next)

private def operand (p : Locations) (h : Heap) (dst : Option Field) : Expr → Option (Scalar × Heap)
  | .unary op ty x => update p h dst false op ty x
  | .post op ty x => update p h dst true op ty x
  | x => do return (← value p h x,h)

private def test (p : Locations) (h : Heap) : Expr → Option (Bool × Heap)
  | .unary "!" "int" x => do
    let (v,t) ← operand p h none x
    return (match v with
      | .byte n => n == 0
      | .half n => n == 0
      | .word n => n == 0
      | .size n => n == 0, t)
  | _ => none

private def result : Expr → Option Bool
  | .convert .truth "_Bool" .yes => some true
  | .convert .truth "_Bool" .no => some false
  | .convert .truth "_Bool" (.num n "int") => some (n != 0)
  | _ => none

private inductive Flow where
  | next (heap : Heap)
  | returned (value : Bool) (heap : Heap)

mutual
  private def execute (p : Locations) (h : Heap) : Stmt → Option Flow
    | .absent => some (.next h)
    | .block xs => sequence p h xs
    | .ret x => do return .returned (← result x) h
    | .branch cond yes no => do
      let (b,t) ← test p h cond
      if b then execute p t yes else execute p t no
    | .eval (.op "=" ty dst rhs) => do
      let f ← address dst
      let (v,t) ← operand p h (some f) rhs
      guard (ty == dst.ty && typed ty v)
      return .next (put p t f v)
    | _ => none

  private def sequence (p : Locations) (h : Heap) : List Stmt → Option Flow
    | [] => some (.next h)
    | x :: xs => do
      match ← execute p h x with
      | .next t => sequence p t xs
      | .returned b t => return .returned b t
end

/-- Interpret the actual typed body. The caller provides the live
subobjects corresponding to the four formal parameters. Falling off
the end of this non-void function cannot supply a result. -/
def run (p : Locations) (h : Heap) : Program → Option (Bool × Heap)
  | ⟨"next_repeat","_Bool","static ",[⟨"f","Frame *",none,none,false⟩,
      ⟨"ordinal","uint8_t *",none,none,false⟩,⟨"m","Machine *",none,none,false⟩,
      ⟨"r","Reader *",none,none,false⟩],.block xs⟩ => do
    let .returned b t ← sequence p h xs | none
    return (b,t)
  | _ => none

open RestrictedC.Verifier (w8 w16 w32 sz b i)
open RestrictedC.Verifier.Walk (nextRepeat)

private theorem get_put (p : Locations) (h : Heap) (w q : Field) (v : Scalar) :
    put p h w v (p.addr q) = if q = w then some v else h (p.addr q) := by
  simp [put, p.disjoint.eq_iff]

set_option maxRecDepth 8192 in
/-- Run the kernel reader on the Clang import and execute its typed
program directly. This also checks the normalization of both returns. -/
theorem round_trip (p : Locations) (h : Heap) :
    (Clang.read RestrictedC.Verifier.Walk.importedNextRepeat).bind (run p h) =
      run p h nextRepeat := by rfl

/-- The last visit reads only the count, even with an uninitialized
ordinal slot and an otherwise unknown heap. -/
theorem last (p : Locations) (h : Heap) (one : h (p.addr .visits) = some (.half 1)) :
    run p h nextRepeat = some (false, put p h .visits (.half 0)) := by
  simp [nextRepeat,run,sequence,execute,operand,update,address,typed,value,result,test,guard,pure,
    w8,w16,w32,sz,b,i,Expr.ty,RestrictedC.Verifier.Binding.named,one]

/-- Rewinding reads just four cells. Neither assignment requires
an initial value at the destination. These are the complete writes
to the caller's heap, including the update to the ordinal slot. -/
theorem revisit (p : Locations) (h : Heap) (visits : UInt16) (ordinal length : UInt8) (stop : UInt32)
    (count : h (p.addr .visits) = some (.half visits)) (more : 1 < visits.toNat)
    (slot : h (p.addr .ordinal) = some (.byte ordinal))
    (len : h (p.addr .length) = some (.byte length))
    (endPos : h (p.addr .stop) = some (.word stop)) :
    let o := Scalar.byte (ordinal + 1)
    let t := put p h .visits (.half (visits - 1))
    run p h nextRepeat = some (true, put p (put p (put p t .ordinal o) .machineOrdinal o)
      .cursor (.size (stop - length.toUInt32).toUInt64)) := by
  have next : visits - 1 ≠ 0 := by
    have le : (1 : UInt16) ≤ visits := UInt16.le_iff_toNat_le.mpr (by simpa using Nat.le_of_lt more)
    intro eq
    have h := UInt16.toNat_sub_of_le _ _ le
    rw [eq] at h
    simp at h
    omega
  simp [nextRepeat,run,sequence,execute,operand,update,address,typed,value,result,test,guard,pure,
    w8,w16,w32,sz,b,i,Expr.ty,RestrictedC.Verifier.Binding.named,count,next,slot,len,endPos,get_put]

end RegScript.CSource.Repeat.IR

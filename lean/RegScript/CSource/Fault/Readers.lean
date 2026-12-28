import RegScript.CSource.Fault.Evaluate
import RegScript.CSource.Fault.Control
import RegScript.CSource.Fault.Memory
import RegScript.CSource.Walk.ProgramReader

namespace RegScript.CSource.Fault.Readers
open RestrictedC.Verifier (Expr Program)
open Clang.Release (programReader)

/-- The typed reader and its fields are live caller objects. The byte
span is a separate array, potentially a slice of a larger allocation. -/
inductive Value where
  | argument | reader | span | data | pos
  | pointer (p : Ptr)
  | size (n : Nat)
  | element (p : Address)
  | byte (b : UInt8)

def data (r : Reader) : Ptr :=
  r.data.map fun base => ⟨⟨0,base⟩,base,base+r.len,0⟩

def backing (bytes : Bytes) : Memory where
  live := (· == 0)
  capacity := fun _ => bytes.length
  base := fun _ => 0
  byte := fun p => bytes[p.offset]?.getD 0
  initialized := fun _ => true
  writable := fun _ => false

private def increment (r : Reader) (sizeMax : Nat) : Reader :=
  {r with pos := (r.pos + 1) % (sizeMax + 1)}

private def apply (m : Memory) (sizeMax : Nat) :
    Op → List Value → Reader → Option (Value × Reader)
  | .atom (.param "r" "Reader *"), [], r => some (.argument,r)
  | .read "Reader *", [.argument], r => some (.reader,r)
  | .field true "bytes" "RsSpan", [.reader], r => some (.span,r)
  | .field false "data" "const uint8_t *", [.span], r => some (.data,r)
  | .read "const uint8_t *", [.data], r => some (.pointer (data r),r)
  | .field true "pos" "size_t", [.reader], r => some (.pos,r)
  | .read "size_t", [.pos], r => some (.size r.pos,r)
  | .post "++" "size_t", [.pos], r => some (.size r.pos,increment r sizeMax)
  | .index "const uint8_t", [.pointer p,.size n], r => return (.element (← m.offset p n),r)
  | .convert false .unqual "uint8_t", [.element p], r => do
    let [b] ← m.load (some p) 1 1 | none
    return (.byte b,r)
  | _, _, _ => none

def steps (m : Memory) (sizeMax : Nat) : Steps Reader Value where
  apply := apply m sizeMax
  truth := fun _ => none
  boolean := fun b => .byte (if b then 1 else 0)

def control (m : Memory) (sizeMax : Nat) : Control Reader Value where
  eval := fun e => (steps m sizeMax).run (compile e)
  truth := fun _ => none
  equal := fun _ _ => none
  declare := fun _ _ _ => none
  enter := some
  leave := some

def program (advance : Bool) : Program :=
  if advance then programReader[1].program else programReader[0].program

def expression (advance : Bool) : Expr :=
  (match (program advance).body with
   | .block [.ret e] => some e
   | _ => none).get (by cases advance <;> rfl)

theorem body (advance : Bool) :
    (program advance).body = .block [.ret (expression advance)] := by cases advance <;> rfl

private def subscript (advance : Bool) : Expr :=
  (match expression advance with
   | .convert .unqual "uint8_t" e => some e
   | _ => none).get (by cases advance <;> rfl)

theorem compiled (m : Memory) (sizeMax : Nat) (advance : Bool) (r : Reader) :
    (steps m sizeMax).run (compile (expression advance)) r =
      (do let p ← m.offset (data r) r.pos
          let [b] ← m.load (some p) 1 1 | none
          return (.byte b,if advance then increment r sizeMax else r)) := by
  have root : expression advance = .convert .unqual "uint8_t" (subscript advance) := by
    cases advance <;> rfl
  have index : (steps m sizeMax).run (compile (subscript advance)) r =
      (do return (.element (← m.offset (data r) r.pos),
        if advance then increment r sizeMax else r)) := by cases advance <;> rfl
  rw [root,compile,Steps.run,Steps.runArgs,index]
  cases m.offset (data r) r.pos <;> rfl

theorem execute (m : Memory) (sizeMax : Nat) (advance : Bool) (r : Reader) (fuel : Nat) :
    (control m sizeMax).run (fuel+2) (program advance).body r =
      ((steps m sizeMax).run (compile (expression advance)) r).map
        (fun (v,t) => (.ret (some v),t)) := by
  rw [body]
  simp only [Control.run,Control.withScope,Control.sequence,Control.read,Control.update,
    control,StateT.bind,bind,Option.map_some,Option.bind_some]
  cases (steps m sizeMax).run (compile (expression advance)) r <;> rfl

/-- No byte access can cross the reader's own bound, even if the same
allocation has more readable bytes after its span. -/
theorem exhausted (m : Memory) (sizeMax : Nat) (advance : Bool) (r : Reader)
    (past : r.len ≤ r.pos) :
    (steps m sizeMax).run (compile (expression advance)) r = none := by
  rw [compiled]
  cases ptr : r.data with
  | none =>
    have invalid : data r = none := by simp [data,ptr]
    rw [invalid]; rfl
  | some base =>
    simp only [data,ptr,Option.map_some]
    cases formed : m.offset (some ⟨⟨0,base⟩,base,base+r.len,0⟩) r.pos with
    | none => rfl
    | some q =>
      obtain ⟨live,_,_,_,hi,pos⟩ := m.offset_valid formed
      simp only [Memory.valid,Bool.and_eq_true,decide_eq_true_eq] at live
      dsimp only at hi pos
      simp only [bind,Option.bind_some,m.end_load q 1 (by omega),Option.bind_none]

theorem exhausted_body (m : Memory) (sizeMax : Nat) (advance : Bool) (r : Reader) (fuel : Nat)
    (past : r.len ≤ r.pos) :
    (control m sizeMax).run (fuel+2) (program advance).body r = none := by
  rw [execute,exhausted _ _ _ _ past]
  rfl

private theorem byte_at {bytes : Bytes} {r : Reader} {sizeMax : Nat}
    (live : r.Live bytes sizeMax) (inside : r.pos < r.len)
    {b : UInt8} (read : Reader.load bytes r 0 = some (true,r.skip 1,b)) (advance : Bool) :
    (steps (backing bytes) sizeMax).run (compile (expression advance)) r =
      some (.byte b,if advance then r.skip 1 else r) := by
  cases ptr : r.data with
  | none => have := live.nullEmpty ptr; omega
  | some base =>
    have bound := live.backing
    simp only [ptr,Option.getD_some] at bound
    have found : bytes[base+r.pos]? = some b := by
      simp [Reader.load_eq,RestrictedC.rsByte,RestrictedC.runByte,Nat.ne_of_lt inside,ptr,
        Option.bind_eq_some_iff] at read
      grind
    let p : Address := ⟨⟨0,base+r.pos⟩,base,base+r.len,0⟩
    have addr : (backing bytes).offset (data r) r.pos = some p := by
      have lo : (base : Int) ≤ base + (r.pos : Int) := by omega
      have pos : ((base : Int) + r.pos).toNat = base + r.pos := by omega
      simp [Memory.offset,data,ptr,Memory.valid,backing,guard,bound,p,Nat.le_of_lt inside,lo,pos]
    have loaded : (backing bytes).load (some p) 1 1 = some [b] := by
      have ok : (backing bytes).readable (some p) 1 1 := by
        simp [Memory.readable_iff,Memory.range_iff,p,backing,Nat.mod_one,bound]
        omega
      simp [Memory.load,guard,ok]
      simp [CellWrite.readBytes,List.range_succ,p,backing,CellWrite.Pointer.add,found]
    have inc : increment r sizeMax = r.skip 1 := by
      have := live.fits
      simp [increment,Reader.skip,Nat.mod_eq_of_lt (show r.pos+1 < sizeMax+1 by omega)]
    rw [compiled,addr]
    simp [loaded,inc]

/-- The whole imported body agrees with the walker's resident helper
at every live byte, including the reader's final cursor position. -/
theorem resident {bytes : Bytes} {r : Reader} {sizeMax : Nat}
    (live : r.Live bytes sizeMax) (inside : r.pos < r.len) (advance : Bool) (fuel : Nat) :
    (control (backing bytes) sizeMax).run (fuel+2) (program advance).body r =
      (if advance then Walk.ProgramReader.next bytes r else Walk.ProgramReader.peek bytes r).map
        (fun (t,b) => (.ret (some (.byte b)),t)) := by
  obtain ⟨b,read,peek,next,_⟩ := Walk.ProgramReader.resident live inside
  rw [execute,byte_at live inside read,peek,next]
  cases advance <;> rfl

theorem covered {bytes : Bytes} {r : Reader} {sizeMax : Nat}
    (live : r.Live bytes sizeMax) (inside : r.pos < r.len) (advance : Bool) :
    ∃ b, Reader.load bytes r 0 = some (true,r.skip 1,b) ∧
      (steps (backing bytes) sizeMax).Covers (compile (expression advance)) r (.byte b)
        (if advance then r.skip 1 else r) := by
  obtain ⟨b,read,_⟩ := Walk.ProgramReader.resident live inside
  exact ⟨b,read,Steps.complete _ _ (byte_at live inside read advance)⟩

/-- A fault from forming or reading the indexed pointer cannot be
lost by discarding the return value. -/
theorem failure (m : Memory) (sizeMax : Nat) (advance : Bool) (r : Reader) (fuel : Nat)
    (fault : (m.offset (data r) r.pos).bind (fun p => m.load (some p) 1 1) = none) :
    let c := control m sizeMax
    c.run (fuel+2) (program advance).body r = none ∧
      c.run fuel (.eval (expression advance)) r = none := by
  have bad : (steps m sizeMax).run (compile (expression advance)) r = none := by
    rw [compiled]
    cases pos : m.offset (data r) r.pos with
    | none => rfl
    | some p =>
      rw [pos,Option.bind_some] at fault
      simp [fault]
  exact ⟨by rw [execute,bad]; rfl,Control.eval_failure _ _ _ _ bad⟩

end RegScript.CSource.Fault.Readers

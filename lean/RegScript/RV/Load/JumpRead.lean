import RegScript.RV.Load.Entry

namespace RegScript.RVReadLiterals
open RV64

set_option maxRecDepth 32768
set_option maxHeartbeats 1800000

/-- Each of the first three streams has an explicit 16-bit size.
The compiler unrolled their loop, changing the register assignments. -/
inductive Jump where
  | first | second | third

namespace Jump

def offset : Jump → Nat
  | first => 0 | second => 2 | third => 4

def field : Jump → Nat
  | first => 16 | second => 32 | third => 48

def entry : Jump → Nat
  | first => 166 | second => 427 | third => 678

def branch : Jump → Nat
  | first => 183 | second => 444 | third => 693

def cost : Jump → Nat
  | first => 17 | second => 17 | third => 15

def checkCost : Jump → Nat
  | first => 7 | second => 6 | third => 6

def record (i : Jump) (s : Registers) :=
  match i with
  | first | second => s 13
  | third => s 12

def available (i : Jump) (a : Alu) (s : Registers) :=
  match i with
  | first => a.plus (s 20) (2^64-6)
  | second => s 17
  | third => s 13

def pointer (i : Jump) (a : Alu) (s : Registers) :=
  match i with
  | first => a.plus (s 14) 6
  | second => a.plus (s 16) (s 12)
  | third => a.plus (s 16) (s 15)

def checked (i : Jump) (a : Alu) (s : Registers) (y x n : Nat) :=
  match i with
  | first =>
    let t := put (put (put s 12 y) 15 x) 20 (i.available a s)
    put (put t 12 (a.left y 8)) 12 n
  | second => put (put (put (put s 15 y) 5 x) 15 (a.left y 8)) 15 n
  | third => put (put (put (put s 17 y) 14 x) 17 (a.left y 8)) 14 n

def probed (i : Jump) (s : Registers) (ptr off addr x : Nat) :=
  match i with
  | first => put (put (put (put s 16 ptr) 15 off) 17 addr) 5 x
  | second => put (put (put (put s 16 ptr) 6 off) 5 addr) 12 x
  | third => put (put (put (put s 15 ptr) 16 off) 17 addr) 5 x

def ready (i : Jump) (a : Alu) (s : Registers) (x left bits : Nat) :=
  match i with
  | first => put (put (put (put s 5 x) 17 left) 6 (a.plus 0 2)) 15 bits
  | second => put (put (put (put (put s 12 (a.plus (s 13) 0)) 5 x) 13 left) 7 (a.plus 0 2)) 17 bits
  | third => put (put (put s 17 x) 5 (a.plus 0 2)) 16 bits

def afterProbe : Jump → Nat
  | first => 5 | second => 6 | third => 4

theorem read_step (i : Jump) (a : Alu) (s : Registers) (k : Nat) :
    execute a code (k+i.cost) i.entry s =
      .read 1 (a.plus (s 14) (i.offset+1)) fun y =>
      .read 1 (a.plus (s 14) i.offset) fun x =>
        let n := a.join (a.left y 8) x
        let left := i.available a s
        let t := i.checked a s y x n
        if left < n then execute a code (k+(i.cost-i.checkCost)+1) 127 t else
        if n = 0 then execute a code (k+(i.cost-i.checkCost)) 127 t else
        let ptr := i.pointer a s
        let off := a.plus n (2^64-1)
        let addr := a.plus ptr off
        .read 1 (a.plus addr 0) fun z =>
          if z = 0 then execute a code (k+i.afterProbe) 127 (i.probed t ptr off addr z) else
          .write 8 (a.plus (i.record s) i.field) ptr <|
          .read 1 (a.plus addr 0) fun w =>
            let u := i.probed t ptr off addr z
            execute a code k i.branch (i.ready a u w (a.minus left n) (a.left off 3)) := by
  cases i <;> rfl

end Jump
end RegScript.RVReadLiterals

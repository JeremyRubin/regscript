import RegScript.Nano.Program.Tokens
import RegScript.Nano.Batch
import RegScript.Nano.Values.ValueTest

namespace RegScript.NanoBase.TokenWalk
open ProgramTokens ReleaseControl

private def atom (e : Effects σ) (call : Invoke σ) (ords : List Nat) (ifs off : Nat) (s : σ) : Atom → Option σ
  | .ordinary h args => e.ordinary ords off h args s
  | .bank dst kind id age => e.bank ords dst kind id age s
  | .call id => call ords ifs id s
  | .batch b => Batch.execute {
      debit := e.debit, peek := e.peek, write := e.write, dispatch := e.dispatch,
      call := fun id ord => call (ord::ords) ifs id } b s

theorem atom_eq (e : Effects σ) (call : Invoke σ) (ords : List Nat) (ifs off : Nat) (s : σ) (a : Atom) :
    atom e call ords ifs off s a = runAtom e call ords ifs off s a := by
  cases a <;> first | rfl | exact Batch.execute_eq ..

/-- Execute validated byte intervals. Only the taken IF arm executes.
The lexical scanner depth and inherited runtime ordinals are distinct
when running a routine from inside a caller's conditional or repeat. -/
def execute (rd : Reader) (e : Effects σ) (call : Invoke σ) :
    Nat → Nat → Nat → Depth → List Nat → Nat → σ → Option σ
  | _,_,0,_,_,_,s => some s
  | 0,_,_+1,_,_,_,_ => none
  | fuel+1,pc,len+1,d,ords,ifs,s => do
    let s := e.dispatch (← e.debit 1 s)
    match rd pc (len+1) d.loops with
    | .invalid | .marker => none
    | .atom w a =>
      let s ← atom e call ords ifs pc s a
      execute rd e call fuel (pc+w) (len+1-w) d ords ifs s
    | .loop last w =>
      guard (d.loops<RoutineDepth.repeatLimit ∧ 0<w)
      let s ← e.debit ((w+7)/8) s
      let s ← (List.range (last.toNat+1)).foldlM (fun t i =>
        execute rd e call fuel (pc+3) w {d with loops:=d.loops+1} (i::ords) ifs t) s
      execute rd e call fuel (pc+3+w) (len+1-3-w) d ords ifs s
    | .branch cond h y no =>
      guard (d.branches<RoutineDepth.conditionalLimit)
      let (v,s) ← e.source ords cond s
      let inner := {d with branches:=d.branches+1}
      let yes ← ValueTest.choose v
      let s ← if yes then execute rd e call fuel (pc+h) y inner ords (ifs+1) s
        else execute rd e call fuel (pc+h+y) no inner ords (ifs+1) s
      execute rd e call fuel (pc+h+y+no) (len+1-h-y-no) d ords ifs s

private theorem append (e : Effects σ) (call : Invoke σ) (ords : List Nat) (ifs : Nat) (s : σ) (a b : List Instr) :
    execList e call ords ifs s (a++b) =
      (execList e call ords ifs s a).bind (fun t => execList e call ords ifs t b) := by
  induction a generalizing s with
  | nil => rfl
  | cons i is ih => simp [execList,List.cons_append,ih,Option.bind_assoc]

private theorem add (e : Effects σ) (call : Invoke σ) (ords : List Nat) (ifs : Nat) (s : σ) (i : Instr) (rev : List Instr) :
    execList e call ords ifs s (i::rev).reverse =
      (execList e call ords ifs s rev.reverse).bind (fun t => execInstr e call ords ifs t i) := by
  rw [List.reverse_cons,append]
  congr 1; funext t
  simp [execList]

private theorem trace (rd : Reader) (mode : Bool) (e : Effects σ) (call : Invoke σ)
    (fuel pc len : Nat) (d : Depth) (rev code : List Instr) (scan : ProgramTokens.range rd mode fuel pc len d rev=.code code)
    (ords : List Nat) (ifs : Nat) (s : σ) :
    execList e call ords ifs s code =
      (execList e call ords ifs s rev.reverse).bind (execute rd e call fuel pc len d ords ifs) := by
  induction fuel generalizing pc len d rev code ords ifs s with
  | zero =>
    cases len with
    | zero => cases scan; simp [execute]
    | succ len => contradiction
  | succ fuel ih =>
    cases len with
    | zero => cases scan; simp [execute]
    | succ len =>
      simp only [ProgramTokens.range] at scan
      cases token : rd pc (len+1) d.loops with
      | invalid => simp [token] at scan
      | marker => cases mode <;> simp [token] at scan
      | atom w a =>
        simp only [token] at scan
        rw [ih _ _ _ _ _ scan,add,Option.bind_assoc]
        simp [execute,token,execInstr,atom_eq,Option.bind_assoc]
      | loop last w =>
        simp only [token] at scan
        split at scan
        · contradiction
        rename_i room
        cases inner : ProgramTokens.range rd mode fuel (pc+3) w {d with loops:=d.loops+1} [] with
        | invalid | success => simp [inner] at scan
        | code body =>
          simp only [inner] at scan
          have loop (ord : Nat) (t : σ) := ih _ _ _ [] _ inner (ord::ords) ifs t
          simp only [List.reverse_nil,execList,Option.bind_some] at loop
          rw [ih _ _ _ _ _ scan,add,Option.bind_assoc]
          by_cases pos : 0<w <;> simp [execute,token,execInstr,loop,guard,pos,show d.loops<RoutineDepth.repeatLimit by omega,Option.bind_assoc]
      | branch cond h y no =>
        simp only [token] at scan
        split at scan
        · contradiction
        rename_i room
        let inner := {d with branches:=d.branches+1}
        cases yes : ProgramTokens.range rd mode fuel (pc+h) y inner [] with
        | invalid | success => simp [inner] at yes; simp [yes] at scan
        | code ys =>
          cases neg : ProgramTokens.range rd mode fuel (pc+h+y) no inner [] with
          | invalid | success => simp [inner] at yes neg; simp [yes,neg] at scan
          | code ns =>
            change (match ProgramTokens.range rd mode fuel (pc+h) y inner [] with
              | .code left => match ProgramTokens.range rd mode fuel (pc+h+y) no inner [] with
                | .code right => ProgramTokens.range rd mode fuel (pc+h+y+no) (len+1-h-y-no) d
                    (.branch cond left right::rev)
                | other => other
              | other => other) = .code code at scan
            simp only [yes,neg] at scan
            have yp (t : σ) := ih _ _ _ [] _ yes ords (ifs+1) t
            have np (t : σ) := ih _ _ _ [] _ neg ords (ifs+1) t
            simp only [List.reverse_nil,execList,Option.bind_some] at yp np
            rw [ih _ _ _ _ _ scan,add,Option.bind_assoc]
            simp only [execute,token,execInstr,show d.branches<RoutineDepth.conditionalLimit by omega,
              guard,if_true,bind,Option.bind_assoc]
            congr 1
            funext t
            congr 1
            funext charged
            congr 1
            funext pair
            obtain ⟨v,st⟩ := pair
            cases v with
            | nil => simp [np,inner,ValueTest.choose_eq,ValueTest.canonical]
            | cons b bs =>
              cases bs with
              | nil => by_cases one : b=1 <;> simp [one,yp,inner,ValueTest.choose_eq,ValueTest.canonical]
              | cons c cs => simp [ValueTest.choose_eq,ValueTest.canonical]

theorem execute_eq (rd : Reader) (mode : Bool) (e : Effects σ) (call : Invoke σ)
    (fuel pc len : Nat) (d : Depth) (code : List Instr)
    (scan : ProgramTokens.range rd mode fuel pc len d []=.code code) (ords : List Nat) (ifs : Nat) (s : σ) :
    execute rd e call fuel pc len d ords ifs s = execList e call ords ifs s code := by
  exact (trace rd mode e call _ _ _ _ [] code scan ords ifs s).symm

end RegScript.NanoBase.TokenWalk

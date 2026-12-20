import RegScript.CSource.Walk.Code

namespace RegScript.CSource.PolicyScan
open RestrictedC.Verifier (Stmt Expr Program)
open RestrictedC.Verifier.Walk (scanPolicy)
open Clang

set_option maxRecDepth 16384
set_option maxHeartbeats 1800000

private theorem mem : scanPolicy ∈ Release.generators := Walk.generated scanPolicy ⟨4,by decide⟩ rfl

def code := Release.walk[4].program

theorem read_iff (t : Tree) : Clang.read t = Dispatch.lookup "scan_policy" ↔
    t = scanPolicy.tree false Release.layout.val :=
  Dispatch.generator_iff mem t

theorem imported : Clang.read Release.walk[4].source = some code :=
  Release.walk_read _ (List.getElem_mem (l := Release.walk) (n := 4) (by decide))

theorem selected : Dispatch.lookup "scan_policy" = some code := by
  have generated : Release.walk[4].source = scanPolicy.tree false Release.layout.val := rfl
  exact ((read_iff _).mpr generated).symm.trans imported

private def peel : Stmt → List String × Stmt
  | .label (.enumVal name) nested =>
    let (names,stmt) := peel nested
    (name :: names,stmt)
  | stmt => ([],stmt)

/-- A break transfers control to the return after the switch. Every
case must terminate before the next label. Fallthrough is unsupported. -/
private def path (after : Stmt) : List Stmt → Option (List Stmt)
  | .stop :: _ => some [after]
  | .ret e :: _ => some [.ret e]
  | .branch c yesArm noArm :: rest =>
    return .branch c yesArm noArm :: (← path after rest)
  | .eval e :: rest => return .eval e :: (← path after rest)
  | _ => none

private def groups (after : Stmt) : List Stmt → Option (List (List String × List Stmt))
  | [] => none
  | [.fallback last] => return [([],← path after [last])]
  | .fallback _ :: _ => none
  | .label (.enumVal name) nested :: rest => do
    let (names,stmt) := peel nested
    return (name :: names,← path after (stmt :: rest)) :: (← groups after rest)
  | .label _ _ :: _ => none
  | _ :: rest => groups after rest

def split : Program → Option (List (List String × List Stmt))
  | ⟨"scan_policy","Outcome","static ",[⟨"r","Reader *",none,none,false⟩,⟨"kind","unsigned int",none,none,false⟩],
      .block [.declare [⟨"n","uint64_t",none,none,false⟩],
        .declare [⟨"width","uint8_t",none,none,false⟩,⟨"selector","uint8_t",none,none,false⟩],
        .declare [⟨"arity","unsigned int",none,none,false⟩],
        .switch (.load (.param "kind" "unsigned int")) (.block stmts),.ret e]⟩ =>
    groups (.ret e) stmts
  | _ => none

elab "policyScanEnums!" : term => do
  let some arms := split code | throwError "unsupported scan_policy switch"
  let file ← Lean.getFileName
  let names := arms.flatMap Prod.fst
  let values ← names.mapM fun name => do
    return (name,← clangEnum name file "verify.c" #["-D_FORTIFY_SOURCE=0"])
  return Lean.toExpr values

private def constants : List (String × Nat) := policyScanEnums!

structure Switch where
  labels : List (List Nat)
  paths : List (List Stmt)

def decode (p : Program) : Option Switch := do
  let arms ← split p
  let labels ← arms.mapM fun arm => arm.1.mapM fun name => constants.lookup name
  return ⟨labels,arms.map Prod.snd⟩

def table := (decode code).get (by rfl)

theorem decoded : decode code = some table := (Option.some_get _).symm

def index (labels : List (List Nat)) (kind : UInt8) :=
  labels.findIdx fun group => group.isEmpty || group.contains kind.toNat

def select (kind : UInt8) : Option (List Stmt) := do
  let p ← Dispatch.lookup "scan_policy"
  let sw ← decode p
  sw.paths[index sw.labels kind]?

/-- Number the physical paths in order. The default is the last path.
The model's format numbers encode fixed arities directly. -/
def slot (format : Nat) :=
  match format with
  | 6 => 0
  | 4 => 1
  | 7 => 2
  | 8 => 7
  | n => 3 + n

theorem index_eq (kind : UInt8) :
    index table.labels kind = slot (ReleaseFrame.scanPolicyFormat kind).toNat := by
  have all : ∀ k : Fin 256, index table.labels k.val.toUInt8 =
      slot (ReleaseFrame.scanPolicyFormat k.val.toUInt8).toNat := by decide +kernel
  simpa using all ⟨kind.toNat,kind.toNat_lt⟩

theorem select_eq (kind : UInt8) :
    select kind = table.paths[slot (ReleaseFrame.scanPolicyFormat kind).toNat]? := by
  rw [select,selected]
  simp only [bind,Option.bind_some,decoded,index_eq]

end RegScript.CSource.PolicyScan

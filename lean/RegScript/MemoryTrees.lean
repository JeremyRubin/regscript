import RegScript.MemoryPrograms
import RegScript.DequeTrees

namespace RegScript.RestrictedC
open CSource (Tree)
open MemoryTree

private def shortTy := "uint16_t"
private def ws := getField machine "->w" "RsWorkspace *"
private def constRef (name : String) : Tree := .node s!"DeclRefExpr EnumConstantDecl {name}:int" []
private def registers := constRef "RS_REGISTERS"
private def limit := constRef "RS_STACK_LIMIT"
private def valueArg := arg "value" span
private def tooLong := cmp ">" (getField (parm "value" span) ".len" size)
  (asTy size (constRef "RS_VALUE_BYTES"))
private def write (dst : Tree) := ret (call "write_cell" boolean [machineTy,u,span] [machine,dst,valueArg])
private def flag (b : Bool) := truth (lit b.toNat)
private def mainCount := field machine "->main_count" shortTy
private def altCount := field machine "->alt_count" shortTy
private def cellId := var "id" shortTy
private def cellIndex := asTy u (cmp "+" registers (asTy "int" cellId))
private def orderAt (i : Tree) := subscript shortTy
  (.node "ImplicitCastExpr ArrayToPointerDecay:uint16_t *" [field ws "->order" "uint16_t[1000]"]) i

def WriteProgram.pushTree (p : WriteProgram) : Tree :=
  let alt := arg "alt" boolean
  let push := call "deque_push" boolean [dTy,u,span,boolean]
    [deques,asTy u (lit p.bank),valueArg,flag p.overwrite]
  let counter := fun x => asTy "int" (load shortTy x)
  let bump := fun x => asTy "int" (un "postfix ++" shortTy x)
  let pos := Tree.node "ConditionalOperator:int" [asTy "int" alt,
    cmp "-" (cmp "-" limit (lit 1)) (bump altCount), bump mainCount]
  fn "static push" boolean [("m",machineTy),("alt",boolean),("value",span)] [
    test deques (ret (truth (cmp "&&" (neg alt) (asTy "int" push)))),
    test (cmp "||" tooLong (cmp "==" (cmp "+" (counter mainCount) (counter altCount)) limit)) no,
    decl "id" shortTy (call "alloc_cell" shortTy [machineTy] [machine]),
    decl "pos" size (asTy size pos),
    bin "=" shortTy (orderAt (var "pos" size)) cellId,
    write cellIndex]

def WriteProgram.writeTree (p : WriteProgram) : Tree :=
  let dst := arg "dst" u
  fn "rs_write_value" boolean [("m",machineTy),("dst",u),("value",span)] [
    test (cmp "==" dst (asTy u registers)) (ret (call "push" boolean [machineTy,boolean,span]
      [machine,flag p.alt,valueArg])),
    test (cmp "||" (cmp ">=" dst (asTy u registers)) tooLong) no, write dst]

private def unsignedLoop (name : String) (n body : Tree) : Tree :=
  .node "ForStmt" [decl name u (asTy u (lit 0)), .node "Empty" [], cmp "<" (var name u) n,
    un "++" u (refVar name u), body]

private def selector := arg "selector" byte
private def parts := arg "parts" outTy
private def used := un "*" size (arg "used" "size_t *")
private def nextPart := subscript span parts (un "postfix ++" size used)
private def k := var "k" u
private def grouped (p : SegmentProgram) (size32 : Bool) :=
  let ty := if size32 then u else size
  let total := bin "+" ty (load size used) (if size32 then k else asTy size k)
  let full := cmp ">" total (asTy ty (lit p.limit))
  let bank := var "bank" bTy
  let count := field bank "->count" word
  let main := asTy u (load shortTy mainCount)
  let fetch := call "deque_value" span [ro dTy,ro bTy,word]
    [qual dTy deques,qual bTy bank,bin "+" u (load word count) (var "i" u)]
  let read := call "read_cell" boolean [machineTy,u,outTy] [machine,cellIndex,un "&" outTy nextPart]
  Tree.node "CompoundStmt" [
    decl "k" u (asTy u (cmp "+" (cmp "-" (asTy "int" selector) (lit p.groupLo)) (lit 1))),
    test deques (.node "CompoundStmt" [
      test (cmp "||" (neg (getField deques "->count" u)) full) no,
      decl "bank" bTy (un "&" bTy (bankAt deques (lit p.bank))),
      test (cmp ">" k (load word count)) no,
      .node "CompoundAssignOperator -= [unsigned int,unsigned int]:uint32_t" [count,k],
      unsignedLoop "i" k (bin "=" span nextPart fetch), yes]),
    test (cmp "||" (cmp ">" k main) full) no,
    .node "CompoundAssignOperator -= [int,int]:uint16_t" [mainCount,asTy "int" (cCast shortTy k)],
    unsignedLoop "j" k (.node "CompoundStmt" [
      decl "id" shortTy (load shortTy (orderAt (bin "+" u main (var "j" u)))),
      test (neg read) no, call "release_cell" "void" [machineTy,shortTy] [machine,cellId]])]

def SegmentProgram.appendTree (p : SegmentProgram) (size32 : Bool) : Tree :=
  let sel := asTy "int" selector
  let group := cmp "&&" (cmp ">=" sel (lit p.groupLo)) (cmp "<=" sel (lit p.groupHi))
  let src := call "rs_source" boolean [machineTy,byte,outTy] [
    machine,selector,un "&" outTy (subscript span parts (load size used))]
  fn "static append_segment" boolean
    [("m",machineTy),("selector",byte),("parts",outTy),("used","size_t *")] [
    .node "IfStmt" [group,grouped p size32,.node "CompoundStmt" [
      test (cmp "||" (cmp "==" (load size used) (asTy size (lit p.limit))) (neg src)) no,
      un "++" size used]], yes]

def segmentsTree : Tree :=
  let read := call "rs_byte" boolean ["Reader *","uint8_t *"]
    [arg "r" "Reader *", un "&" "uint8_t *" (refVar "n" byte)]
  let loop := call "rs_segment_list" boolean [machineTy,"Reader *",outTy,"size_t *",u]
    [machine,arg "r" "Reader *",parts,arg "count" "size_t *",asTy u (var "n" byte)]
  fn "rs_segments" boolean [("m",machineTy),("r","Reader *"),("parts",outTy),("count","size_t *")] [
    .node "DeclStmt" [.node "VarDecl n:uint8_t" []],
    ret (truth (cmp "&&" (asTy "int" read) (asTy "int" loop)))]

def SegmentProgram.loopTree (p : SegmentProgram) : Tree :=
  let byteRead := fun name => call "rs_byte" boolean ["Reader *","uint8_t *"]
    [arg "r" "Reader *", un "&" "uint8_t *" (refVar name byte)]
  let n := arg "n" u
  let append := call "append_segment" boolean [machineTy,byte,outTy,"size_t *"]
    [machine,var "selector" byte,parts,un "&" "size_t *" (refVar "used" size)]
  fn "rs_segment_list" boolean [("m",machineTy),("r","Reader *"),("parts",outTy),("count","size_t *"),("n",u)] [
    test (cmp "||" (cmp ">" n (asTy u (lit p.limit)))
      (neg (charge (asTy size n) p.unit))) no,
    decl "used" size (asTy size (lit 0)),
    unsignedLoop "i" n (.node "CompoundStmt" [
      .node "DeclStmt" [.node "VarDecl selector:uint8_t" []],
      test (cmp "||" (neg (byteRead "selector")) (neg append)) no]),
    bin "=" size (un "*" size (arg "count" "size_t *")) (var "used" size),
    ret (charge (var "used" size) p.unit)]

end RegScript.RestrictedC

import RegScript.CellPrograms
import RegScript.DequeTrees

namespace RegScript.RestrictedC
open CSource (Tree)
open MemoryTree

private def workspaceTy := "RsWorkspace *"
private def w := var "w" workspaceTy
private def init := decl "w" workspaceTy (getField machine "->w" workspaceTy)
private def slot := arg "slot" u
private def width := getField w "->cell_width" u
private def payload := bin "+" ptr
  (.node "ImplicitCastExpr ArrayToPointerDecay:uint8_t *" [field w "->payload" "uint8_t[]"])
  (bin "*" u slot width)
private def lengthAt := subscript "uint16_t"
  (.node "ImplicitCastExpr ArrayToPointerDecay:uint16_t *" [field w "->length" "uint16_t[1015]"]) slot

private def callback (name args : String) (values : List Tree) : Tree :=
  let external := getField w "->external" "const RsExternalCells *"
  let member := field external ("->" ++ name) s!"_Bool (*const)({args})"
  .node "CallExpr:_Bool" (load s!"_Bool (*)({args})" member :: values)

private def CellLimit.tree (c : CellLimit) (size32 : Bool) (len : Tree) :=
  let op := match c with | .exceeds => ">" | .reaches => ">="
  cmp op len (if size32 then width else asTy size width)

private def maskBit := bin "<<" u (ulit 1) slot
private def scratch (mask : String) (steps : List Tree) :=
  let ty := "RegisterShadow *"
  test (bin "&" u (asTy u (getField deques mask "uint16_t")) maskBit)
    (.node "CompoundStmt" (decl "shadow" ty (getField deques "->shadow" ty) :: steps ++ [yes]))

private def shadow := var "shadow" "RegisterShadow *"
private def shadowData : Tree :=
  .node "ImplicitCastExpr ArrayToPointerDecay:uint8_t *" [
    subscript "uint8_t[520]" (.node "ImplicitCastExpr ArrayToPointerDecay:uint8_t (*)[520]" [
      field shadow "->data" "uint8_t[15][520]"]) slot]
private def shadowLength :=
  subscript "uint16_t" (.node "ImplicitCastExpr ArrayToPointerDecay:uint16_t *" [
    field shadow "->length" "uint16_t[15]"]) slot
private def returnSpan (bytes length : Tree) :=
  bin "=" span (un "*" span out) (load span (.node "CompoundLiteralExpr:RsSpan" [
    .node "InitListExpr:RsSpan" [bytes,length]]))

def readCellTree (limit : CellLimit) (size32 : Bool) : Tree :=
  let data := var "data" cptr
  let len := var "len" size
  let fetch := callback "fetch" "Machine *, const uint8_t *, size_t, RsSpan *" [machine,data,len,out]
  fn "static read_cell" boolean [("m",machineTy),("slot",u),("out",outTy)] [
    scratch "->dirty" [returnSpan (qual ptr shadowData) (asTy size (load "uint16_t" shadowLength))],
    init, decl "data" cptr (qual ptr payload),
    decl "len" size (asTy size (load "uint16_t" lengthAt)),
    test (limit.tree size32 len) (ret fetch),
    returnSpan data len, yes]

private def data := var "data" ptr
private def len := getField (parm "value" span) ".len" size

def CellStep.tree (size32 : Bool) (name : SizeName) : CellStep → Tree
  | .address => decl "data" ptr payload
  | .transfer limit =>
    let store := callback "store" "Machine *, uint8_t *, RsSpan" [machine,data,arg "value" span]
    let copy := moveBytes name data (getField (parm "value" span) ".data" cptr) len
    .node "IfStmt" [limit.tree size32 len, .node "CompoundStmt" [test (neg store) no],
      test len (.node "CompoundStmt" [copy])]
  | .setLength => bin "=" "uint16_t" lengthAt (cCast "uint16_t" len)
  | .ret b => MemoryTree.ret (truth (lit b.toNat))

def writeCellTree (steps : List CellStep) (size32 : Bool) (name : SizeName) : Tree :=
  fn "static write_cell" boolean [("m",machineTy),("slot",u),("value",span)]
    ([scratch "->preserve" [
        test len (moveBytes name shadowData (getField (parm "value" span) ".data" cptr) len),
        bin "=" "uint16_t" shadowLength (cCast "uint16_t" len),
        .node "CompoundAssignOperator |= [unsigned int,unsigned int]:uint16_t" [
          field deques "->dirty" "uint16_t",maskBit]],
      init] ++ steps.map (CellStep.tree size32 name))

end RegScript.RestrictedC

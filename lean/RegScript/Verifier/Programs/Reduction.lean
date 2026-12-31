import RegScript.Verifier.Printer

namespace RegScript.RestrictedC.Verifier.Reduction

private def promote (e : Expr) := Expr.convert .integral i e
private def ptr := "const uint8_t *"

def distance : Program :=
  let a := promote (.load (.param "a" w8))
  let b := promote (.load (.param "b" w8))
  ⟨"byte_distance",w8,"static inline ",[.named "a" w8, .named "b" w8],
    .block [.ret (.convert .integral w8 (.cond i (.op "<" i a b) (.op "-" i b a) (.op "-" i a b)))]⟩

def popcount : Program :=
  let x := Expr.param "x" w8
  let value := promote (.load x)
  let shift := fun n => Expr.group (.op ">>" i value (.num n i))
  let mask := fun a n => Expr.group (.op "&" i a (.hex n i))
  ⟨"byte_popcount",w8,"static inline ",[.named "x" w8],.block [
    .eval (.update "-=" w8 i x (.op "&" i (shift 1) (.hex 0x55 i))),
    .eval (.op "=" w8 x (.convert .integral w8 (.op "+" i (mask value 0x33) (mask (shift 2) 0x33)))),
    .ret (.convert .integral w8 (.op "&" i (.group (.op "+" i value (shift 4))) (.num 15 i)))]⟩

private def params := [Binding.named "x" ptr, .named "y" ptr, .named "n" sz]
private def idx := Expr.var "i" sz
private def n := Expr.param "n" sz
private def x := Expr.param "x" ptr
private def y := Expr.param "y" ptr
private def pivot := Expr.param "pivot" w8
private def byte (p offset : Expr) :=
  Expr.convert .unqual w8 (.index "const uint8_t" (.load p) offset)
private def a := byte x (.load idx)
private def other := byte y (.op "*" sz (.load idx) (.load (.param "step" sz)))
private def delta (right : Expr) :=
  Expr.call w8 (.convert .function "uint8_t (*)(uint8_t, uint8_t)"
    (.fn distance.name "uint8_t (uint8_t, uint8_t)")) [a,right]
private def initZero (name ty : String) :=
  Stmt.declare [.initialized name ty (.convert .integral ty (.num 0 i))]
private def loop (limit : Expr) (body : Stmt) :=
  Stmt.forLoop (initZero "i" sz) (.op "<" i (.load idx) limit) (.unary "++" sz idx) body

def l1 : Program :=
  let repeated := Expr.var "repeated" "uint8_t[16]"
  let buffer := Expr.convert .array "uint8_t *" repeated
  let width := Expr.sizeOfExpr repeated
  let fill := Expr.convert .function "void *(*)(void *, int, unsigned long)"
    (.fn "memset" "void *(void *, int, unsigned long)")
  let right := byte y (.load idx)
  let d := Expr.load (.var "d" i)
  let sum := Expr.var "sum" w32
  let add := fun term => Stmt.eval (.update "+=" w32 w32 sum term)
  ⟨"reduce_l1",w32,"static inline ",params ++ [.named "pivot" w8],.block [
    .comment "Reuse one block for a broadcast so both inputs of the fixed loop are byte arrays.",
    .declare [{name := "repeated", ty := repeated.ty, bound := some "16"}],
    .declare [.initialized "step" "const size_t" (.cond "unsigned long" (.load y) width
      (.convert .integral "unsigned long" (.num 0 i)))],
    .branch (.unary "!" i (.load y)) (.block [
      .eval (.call "void *" fill [.convert .bit "void *" buffer,promote (.load pivot),width]),
      .eval (.op "=" ptr y (.convert .noop ptr buffer))]) .absent,
    initZero "sum" w32,
    .whileLoop (.op ">=" i (.load n) width) (.block [
      loop width (.block [
        .declare [.initialized "d" i (.op "-" i (promote a) (promote right))],
        add (.cast .integral w32 (.group (.cond i (.op "<" i d (.num 0 i)) (.unary "-" i d) d)))]),
      .eval (.update "+=" ptr ptr x width),
      .eval (.update "+=" ptr ptr y (.convert .unqual sz (.var "step" "const size_t"))),
      .eval (.update "-=" sz "unsigned long" n width)]),
    loop (.load n) (add (.convert .integral w32 (delta right))),
    .ret (.load sum)]⟩

private def kernel (name acc ty : String) (body : Stmt) : Program :=
  let value := Expr.load (.var acc ty)
  ⟨name,w32,"static inline ",params ++ [.named "step" sz],.block [
    initZero acc ty,loop (.load n) body,
    .ret (if ty == w32 then value else .convert .integral w32 value)]⟩

def l0 := kernel "reduce_l0" "count" w16
  (.eval (.update "+=" w16 i (.var "count" w16) (.op "!=" i (promote a) (promote other))))

def l2sq :=
  let d := Expr.load (.var "d" w32)
  kernel "reduce_l2sq" "sum" w32 (.block [
    .declare [.initialized "d" w32 (.convert .integral w32 (delta other))],
    .eval (.update "+=" w32 w32 (.var "sum" w32) (.op "*" w32 d d))])

def linf :=
  let d := Expr.load (.var "d" w8)
  let peak := Expr.var "peak" w8
  kernel "reduce_linf" "peak" w8 (.block [
    .declare [.initialized "d" w8 (delta other)],
    .branch (.op ">" i (promote d) (promote (.load peak))) (.eval (.op "=" w8 peak d)) .absent])

def dot := kernel "reduce_dot" "sum" w32 (.eval (.update "+=" w32 w32 (.var "sum" w32)
  (.op "*" w32 (.cast .integral w32 a) (.convert .integral w32 other))))

def hamming :=
  let count := Expr.convert .function "uint8_t (*)(uint8_t)" (.fn popcount.name "uint8_t (uint8_t)")
  let bits := Expr.call w8 count [.convert .integral w8 (.op "^" i (promote a) (promote other))]
  kernel "reduce_hamming" "bits" w16 (.eval (.update "+=" w16 i (.var "bits" w16) (promote bits)))

def reduce : Program :=
  let lhs := Expr.param "lhs" "RsSpan"
  let rhs := Expr.load (.param "rhs" ptr)
  let literal := Expr.convert .noop ptr (.unary "&" "uint8_t *" pivot)
  let call := fun (p : Program) ty right arg =>
    let args := "(const uint8_t *, const uint8_t *, size_t, " ++ ty ++ ")"
    Expr.call w32 (.convert .function ("uint32_t (*)" ++ args) (.fn p.name ("uint32_t " ++ args)))
      [.load (.var "x" ptr),right,.load (.var "n" sz),arg]
  let dispatch := fun tag p => Stmt.label (.num tag i) (.ret (.cond w32 rhs
    (call p sz rhs (.convert .integral sz (.num 1 i)))
    (call p sz literal (.convert .integral sz (.num 0 i)))))
  ⟨"rs_reduce",w32,"static inline ",[.named "mode" u,.named "lhs" "RsSpan",
    .named "rhs" ptr,.named "pivot" w8],.block [
    .comment "The reader checks equal vector lengths and caps both operands at 520 bytes.",
    .comment "A broadcast uses a zero stride. Choose the stride before entering the loop.",
    .declare [.initialized "x" ptr (.load (.dot "data" ptr lhs))],
    .declare [.initialized "n" sz (.load (.dot "len" sz lhs))],
    .switch (.load (.param "mode" u)) (.block [
      .label (.num 0 i) (.ret (call l1 w8 rhs (.load pivot))),
      dispatch 1 l0,dispatch 2 l2sq,dispatch 3 linf,dispatch 4 dot,dispatch 5 hamming,
      .fallback (.ret (.convert .integral w32 (.num 0 i)))])]⟩

def programs := [distance,popcount,l1,l0,l2sq,linf,dot,hamming,reduce]

end RegScript.RestrictedC.Verifier.Reduction

import RegScript.Verifier.Printer

namespace RegScript.RestrictedC.Verifier.Reduction

def distance : Program :=
  let a := Expr.load (.param "a" u)
  let b := Expr.load (.param "b" u)
  ⟨"byte_distance",u,"static inline ",[.named "a" u, .named "b" u],
    .block [.ret (.cond u (.op "<" i a b) (.op "-" u b a) (.op "-" u a b))]⟩

def popcount : Program :=
  let x := Expr.param "x" u
  let shift := fun n => Expr.group (.op ">>" u (.load x) (.num n i))
  let mask := fun a n => Expr.op "&" u a (.convert .integral u (.hex n i))
  ⟨"byte_popcount",u,"static inline ",[.named "x" u],.block [
    .eval (.update "-=" u u x (mask (shift 1) 0x55)),
    .eval (.op "=" u x (.op "+" u (.group (mask (.load x) 0x33)) (.group (mask (shift 2) 0x33)))),
    .ret (.op "&" u (.group (.op "+" u (.load x) (shift 4))) (.convert .integral u (.num 15 i)))]⟩

private def distanceFn := Expr.convert .function "unsigned int (*)(unsigned int, unsigned int)"
  (.fn "byte_distance" "unsigned int (unsigned int, unsigned int)")
private def popcountFn := Expr.convert .function "unsigned int (*)(unsigned int)"
  (.fn "byte_popcount" "unsigned int (unsigned int)")

/-- The scalar loops consume the whole input in the portable build
and only the trailing bytes in the NEON and SSE2 builds. -/
def reduce : Program :=
  let lhs := Expr.param "lhs" "RsSpan"
  let rhs := Expr.param "rhs" "const uint8_t *"
  let x := Expr.var "x" "const uint8_t *"
  let idx := Expr.var "i" sz
  let result := Expr.var "result" w32
  let byte := fun p => Expr.convert .unqual w8 (.index "const uint8_t" (.load p) (.load idx))
  let other := Expr.cond i (.load rhs) (.convert .integral i (byte rhs))
    (.convert .integral i (.load (.param "pivot" w8)))
  let delta := Expr.call u distanceFn [.convert .integral u (byte x),.convert .integral u other]
  let d := Expr.load (.var "d" u)
  let declare := Stmt.declare [.initialized "d" u delta]
  let add := fun term => Stmt.eval (.update "+=" w32 u result term)
  let loop := fun tag body => Stmt.label (.num tag i)
    (.forLoop (.declare [.initialized "i" sz (.convert .integral sz (.num 0 i))])
      (.op "<" i (.load idx) (.load (.dot "len" sz lhs))) (.unary "++" sz idx) body)
  ⟨"rs_reduce",w32,"static inline ",[.named "mode" u,.named "lhs" "RsSpan",
    .named "rhs" "const uint8_t *",.named "pivot" w8],.block [
    .declare [.initialized "result" w32 (.convert .integral w32 (.num 0 i))],
    .declare [.initialized "x" "const uint8_t *" (.load (.dot "data" "const uint8_t *" lhs))],
    .switch (.load (.param "mode" u)) (.block [
      loop 0 (add delta),.stop,
      loop 1 (.eval (.update "+=" w32 w32 result (.convert .integral w32
        (.op "!=" i (.convert .integral i (byte x)) (.group other))))),.stop,
      loop 2 (.block [declare,add (.op "*" u d d)]),.stop,
      loop 3 (.block [declare,.branch (.op ">" i d (.load result))
        (.eval (.op "=" w32 result d)) .absent]),.stop,
      loop 4 (add (.op "*" u (.cast .integral u (byte x)) (.convert .integral u (.group other)))),.stop,
      loop 5 (add (.call u popcountFn [.convert .integral u
        (.op "^" i (.convert .integral i (byte x)) (.group other))])),.stop]),
    .ret (.load result)]⟩

def programs := [distance,popcount,reduce]

/-- The native fast path is checked byte for byte by the generator.
The typed C recovery proof covers the portable implementation. -/
private def vectorLoops := r#"#if defined(__aarch64__) && defined(__ARM_NEON)
    /* Widen each group before accumulation. Two 255^2 products
     * would already overflow a 16-bit lane. */
    if (lhs.len >= 16) {
        uint32x4_t sums = vdupq_n_u32(0);
        uint8x16_t maxima = vdupq_n_u8(0);
        do {
            uint8x16_t a = vld1q_u8(x);
            uint8x16_t b = rhs ? vld1q_u8(rhs) : vdupq_n_u8(pivot);
            uint8x16_t d = vabdq_u8(a, b);
            if (mode == 3) {
                maxima = vmaxq_u8(maxima, d);
            } else if (mode == 2 || mode == 4) {
                if (mode == 2) a = b = d;
                sums = vpadalq_u16(sums, vmull_u8(vget_low_u8(a), vget_low_u8(b)));
                sums = vpadalq_u16(sums, vmull_high_u8(a, b));
            } else {
                if (mode == 1) d = vshrq_n_u8(vmvnq_u8(vceqq_u8(a, b)), 7);
                if (mode == 5) d = vcntq_u8(veorq_u8(a, b));
                sums = vpadalq_u16(sums, vpaddlq_u8(d));
            }
            x += 16;
            if (rhs) rhs += 16;
            lhs.len -= 16;
        } while (lhs.len >= 16);
        result = mode == 3 ? vmaxvq_u8(maxima) : vaddvq_u32(sums);
    }
#elif defined(__SSE2__)
    if (lhs.len >= 16) {
        const __m128i zero = _mm_setzero_si128();
        __m128i acc = zero;
        do {
            __m128i a, b;
            memcpy(&a, x, 16);
            if (rhs) memcpy(&b, rhs, 16);
            else b = _mm_set1_epi8((char)pivot);
            if (mode == 2 || mode == 3) {
                a = b = _mm_sub_epi8(_mm_max_epu8(a, b), _mm_min_epu8(a, b));
            }
            if (mode == 3) {
                acc = _mm_max_epu8(acc, a);
            } else if (mode == 2 || mode == 4) {
                /* Zero-extension keeps both signed factors in [0,255].
                 * PMADDWD sums each pair of products into a 32-bit lane. */
                __m128i lo = _mm_madd_epi16(_mm_unpacklo_epi8(a, zero), _mm_unpacklo_epi8(b, zero));
                __m128i hi = _mm_madd_epi16(_mm_unpackhi_epi8(a, zero), _mm_unpackhi_epi8(b, zero));
                acc = _mm_add_epi32(acc, _mm_add_epi32(lo, hi));
            } else {
                if (mode == 1) {
                    a = _mm_andnot_si128(_mm_cmpeq_epi8(a, b), _mm_set1_epi8(1));
                    b = zero;
                } else if (mode == 5) {
                    /* As in byte_popcount, masks exclude bits shifted
                     * across each byte boundary within the 16-bit lanes. */
                    __m128i v = _mm_xor_si128(a, b);
                    v = _mm_sub_epi8(v, _mm_and_si128(_mm_srli_epi16(v, 1), _mm_set1_epi8(0x55)));
                    v = _mm_add_epi8(_mm_and_si128(v, _mm_set1_epi8(0x33)),
                                     _mm_and_si128(_mm_srli_epi16(v, 2), _mm_set1_epi8(0x33)));
                    a = _mm_and_si128(_mm_add_epi8(v, _mm_srli_epi16(v, 4)), _mm_set1_epi8(15));
                    b = zero;
                }
                acc = _mm_add_epi32(acc, _mm_sad_epu8(a, b));
            }
            x += 16;
            if (rhs) rhs += 16;
            lhs.len -= 16;
        } while (lhs.len >= 16);
        if (mode == 3) {
            acc = _mm_max_epu8(acc, _mm_srli_si128(acc, 8));
            acc = _mm_max_epu8(acc, _mm_srli_si128(acc, 4));
            acc = _mm_max_epu8(acc, _mm_srli_si128(acc, 2));
            acc = _mm_max_epu8(acc, _mm_srli_si128(acc, 1));
            result = _mm_cvtsi128_si32(acc) & 255;
        } else {
            acc = _mm_add_epi32(acc, _mm_srli_si128(acc, 8));
            acc = _mm_add_epi32(acc, _mm_srli_si128(acc, 4));
            result = (uint32_t)_mm_cvtsi128_si32(acc);
        }
    }
#endif"#

def regions :=
  let dispatch := "    switch (mode)"
  Verifier.regions [distance,popcount] ++
    [(reduce.name,reduce.render.replace dispatch (vectorLoops ++ "\n" ++ dispatch))]

end RegScript.RestrictedC.Verifier.Reduction

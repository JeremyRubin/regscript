import RegScript.FourHNativeCopy
import RegScript.FourHQuickPrefix

/-! Interpret the native Code class on fresh, zero-initialized storage. The
width layout, bit reader and reverse table have their own source importers. -/
namespace RegScript.FourHNative

structure CodeFormat where
  maxWidth : Nat
  lookBits : Nat
  symbolLimit : Nat
  tagBits : Nat

private def codeSpelling (tag : Nat) := r#"class Code {
    std::array<uint16_t, 1 << LOOKUP_BITS> quick {};
    std::array<unsigned int, MAX_WIDTH + 1> count {};
    std::array<uint16_t, LITERALS> symbols {};
public:
    bool build(const uint8_t *widths, size_t size) {
        for (size_t i = 0; i < size; ++i) {
            if (widths[i])
                ++this->count[widths[i]];
        }
        std::array<unsigned int, MAX_WIDTH + 1> first{}, offsets{};
        if (!code_layout(this->count, first, offsets))
            return false;
        for (size_t s = 0; s < size; ++s) {
            unsigned int n = widths[s];
            if (n)
                this->symbols[offsets[n]++] = uint16_t(s);
        }
        for (unsigned int n = 1; n <= LOOKUP_BITS; ++n) {
            unsigned int start = offsets[n] - this->count[n];
            for (unsigned int j = 0; j < this->count[n]; ++j) {
                unsigned int code = first[n] + j;
                unsigned int reversed = REVERSED_CODES[code] >> (LOOKUP_BITS - n);
                unsigned int symbol = this->symbols[start + j];
                for (size_t i = reversed; i < this->quick.size(); i += 1U << n)
                    this->quick[i] = uint16_t((symbol << TAG) | n);
            }
        }
        return true;
    }
    unsigned int read(Bits &bits) const {
        const unsigned int entry = this->quick[bits.peek(LOOKUP_BITS)];
        if (entry) {
            bits.skip(entry & MASK);
            return entry >> TAG;
        }
        unsigned int code = 0, first = 0, index = 0;
        for (unsigned int n = 1; n <= MAX_WIDTH; ++n) {
            code = 2 * code + bits.get(1);
            if (code < first + this->count[n])
                return this->symbols[index + code - first];
            first = 2 * (first + this->count[n]);
            index += this->count[n];
        }
        bits.valid = false;
        return 0;
    }
}"# |>.replace "TAG" (toString tag) |>.replace "MASK" (toString (2^tag-1))

private def codeFormat (file : String) : IO CodeFormat := do
  let body ← cppDeclaration "Code" file
  unless body == codeSpelling 4 do throw <| IO.userError "unsupported 4h Code class"
  for (name,n) in [("MAX_WIDTH",15),("LOOKUP_BITS",9),("LITERALS",400)] do
    let value ← cppAst "-ast-dump" name file
    unless value.contains ("value: Int " ++ toString n ++ "\n") do
      throw <| IO.userError s!"unsupported 4h constant {name}"
  return ⟨15,9,400,4⟩

elab "fourHCodeFormat!" : term => do
  let f ← codeFormat (← Lean.getFileName)
  return Lean.mkAppN (Lean.mkConst ``CodeFormat.mk)
    #[Lean.mkNatLit f.maxWidth, Lean.mkNatLit f.lookBits, Lean.mkNatLit f.symbolLimit, Lean.mkNatLit f.tagBits]

def compiledFormat : CodeFormat := fourHCodeFormat!

/-- A nonzero packed uint16 entry round-trips its symbol and consumed width.
The all-zero entry is reserved for a miss and dispatch to the slow path. -/
theorem quick_word {width symbol : Nat} (live : 0 < width) (short : width ≤ compiledFormat.lookBits)
    (bounded : symbol < compiledFormat.symbolLimit) :
    let e := ((symbol <<< compiledFormat.tagBits) ||| width).toUInt16.toNat
    e ≠ 0 ∧ e % (2^compiledFormat.tagBits) = width ∧ e >>> compiledFormat.tagBits = symbol := by
  change width ≤ 9 at short
  change symbol < 400 at bounded
  have small : width < 2^4 := by omega
  have pack : ((symbol <<< 4) ||| width) = 16*symbol+width := by
    rw [← Nat.shiftLeft_add_eq_or_of_lt small, Nat.shiftLeft_eq]
    omega
  change ((symbol <<< 4 ||| width).toUInt16.toNat ≠ 0) ∧
    (symbol <<< 4 ||| width).toUInt16.toNat % 16 = width ∧
    (symbol <<< 4 ||| width).toUInt16.toNat >>> 4 = symbol
  rw [pack]
  simp [UInt16.toNat_ofNat', Nat.mod_eq_of_lt (show 16*symbol+width < 65536 by omega), Nat.shiftRight_eq_div_pow]
  omega

end RegScript.FourHNative

import RegScript.BankPlan

namespace RegScript.ReleaseDirectory

private def layoutBody (variableBytes : Nat) := r#"static _Bool deque_layout(Machine *m, Reader *r, unsigned int *size) {
    Deques *d = m->deques;
    unsigned int count;
    uint32_t contribution;
    if (!read_deque_header(r, &count, &contribution) || !debit(m, count))
        return 0;
    d->count = count;
    *size = 0;
    for (uint32_t i = 0; i < count; ++i) {
        uint32_t code, cap;
        if (!rs_uleb32(r, &code) || !rs_uleb32(r, &cap) || !cap)
            return 0;
        _Bool array = code >= RS_ARRAY_FLAG;
        if (array)
            code -= RS_ARRAY_FLAG;
        if (!code || code > 2 * RS_VALUE_BYTES)
            return 0;
        _Bool variable = code > RS_VALUE_BYTES;
        unsigned int width = variable ? code - RS_VALUE_BYTES : code;
        unsigned int stride = variable ? width + "# ++ toString variableBytes ++ r#" : width;
        if (cap > (RS_DEQUE_BYTES - *size) / stride)
            return 0;
        d->banks[i] = (DequeBank){.offset = *size, .capacity = cap, .width = width, .stride = stride, .count = array ? cap : 0};
        if (array)
            d->has_arrays = 1;
        *size += cap * stride;
    }
    return 1;
}"#

private def defsBody (limit : Nat) := r#"static _Bool deque_definitions(Machine *m, Reader *r, DequeRoutine defs["# ++ toString limit ++ r#"]) {
    uint32_t count;
    if (!rs_uleb32(r, &count) || count > MAX_ROUTINES || !debit(m, count))
        return 0;
    m->deques->routines = defs;
    m->deques->routine_count = count;
    for (uint32_t i = 0; i < count; ++i) {
        uint32_t size;
        if (!rs_uleb32(r, &size) || (i == 0 && !size))
            return 0;
        defs[i].body.len = size;
    }
    for (uint32_t i = 0; i < count; ++i) {
        if (!defs[i].body.len) {
            defs[i] = defs[i - 1];
            continue;
        }
        if (!rs_take(r, defs[i].body.len, &defs[i].body) || !scan_deque_routine(m, &defs[i]))
            return 0;
    }
    return 1;
}"#

private structure CLayout where
  lengthBytes : Nat
  source : cFunction! "deque_layout" = layoutBody lengthBytes
private def cLayout : CLayout := ⟨2, by decide +kernel⟩
private structure CDefinitions where
  limit : Nat
  source : cFunction! "deque_definitions" = defsBody limit
  limit_eq : limit = cEnumValue! "MAX_ROUTINES"
private def cDefs : CDefinitions := ⟨255, by decide +kernel, rfl⟩

private def cMax := cEnumValue! "RS_DEQUE_BYTES"
private def cWidth := cEnumValue! "RS_VALUE_BYTES"

private def nativeBank (used code cap : Nat) (array : Bool) : Option Bank := do
  guard (code ≠ 0 ∧ code ≤ 2*cWidth ∧ cap ≠ 0)
  let isVariable := code > cWidth
  let width := if isVariable then code-cWidth else code
  let stride := if isVariable then width+cLayout.lengthBytes else width
  guard (cap ≤ (cMax-used)/stride)
  return ⟨used, cap, width+(if array then 1024 else 0), stride⟩

private def nativePlace (used code cap : Nat) := nativeBank used
  (if code≥cEnumValue! "RS_ARRAY_FLAG" then code-cEnumValue! "RS_ARRAY_FLAG" else code) cap (code≥cEnumValue! "RS_ARRAY_FLAG")

/-- The C division guard checks the product before multiplying it. An
accepted prefix keeps every intermediate offset and product below 2³². -/
private theorem nativeBank_eq (used code cap : Nat) (array : Bool) (hu : used ≤ 520000) :
    nativeBank used code cap array = placeBank used code cap array := by
  have input : (code ≠ 0 ∧ code ≤ 2*cWidth ∧ cap ≠ 0) ↔
      (0 < code ∧ code ≤ 1040 ∧ 0 < cap) := by change (_ ∧ code ≤ 1040 ∧ _) ↔ _; omega
  unfold nativeBank placeBank
  simp only [input]
  by_cases valid : 0 < code ∧ code ≤ 1040 ∧ 0 < cap
  · by_cases fixed : code ≤ 520
    · have neg : ¬ code > 520 := by omega
      have bound : cap ≤ (520000-used)/code ↔ used + cap*code ≤ 520000 := by
        rw [Nat.le_div_iff_mul_le valid.1]; omega
      simp [guard, valid, cWidth, cMax, fixed, neg, bound]
    · have var : code > 520 := by omega
      have bound : cap ≤ (520000-used)/(code-520+2) ↔ used + cap*(code-520+2) ≤ 520000 := by
        rw [Nat.le_div_iff_mul_le (by omega)]; omega
      simp [guard, valid, cWidth, cMax, cLayout, fixed, var, bound]
  · simp [guard, valid, failure]

theorem place_eq (used code cap : Nat) (hu : used ≤ 520000) :
    nativePlace used code cap = place used code cap :=
  nativeBank_eq _ _ _ _ hu

private theorem bank_step_bound {used code cap : Nat} {b : Bank} (ok : place used code cap = some b) :
    used + cap*b.stride ≤ 520000 := by
  obtain ⟨off,capacity,admitted,_⟩ := place_ok ok
  simpa [Bank.endOffset,off,capacity,Nat.mul_comm] using admitted.2.2.2.2

private def cRead : Read := Header.nativeU32
private theorem cRead_eq : cRead = Header.readU32 := funext Header.read_u32_eq

private def cHeader : Wire → Option (Compute.Header × Wire) := cReleaseHeader!
private theorem cHeader_eq : cHeader = Compute.readHeader := funext Header.read_header_eq

private theorem banks_eq (count used : Nat) (wire : Wire) (hu : used ≤ 520000) :
    bankTable Header.readU32 nativePlace count used wire = bankTable Header.readU32 place count used wire := by
  induction count generalizing used wire with
  | zero => rfl
  | succ count ih =>
    unfold bankTable
    cases code : Header.readU32 wire with
    | none => rfl
    | some pair =>
      obtain ⟨n, rest⟩ := pair
      cases cap : Header.readU32 rest with
      | none => simp [cap]
      | some pair =>
        obtain ⟨c, tail⟩ := pair
        simp only [bind, Option.bind_some, cap, place_eq used n c hu]
        cases shape : place used n c with
        | none => rfl
        | some b =>
          simp only [Option.bind_some]
          rw [ih _ _ (bank_step_bound shape)]

/-- Physical loop for taking a span immediately followed by scanning that
definition. This preserves the caller's exact remaining span at each step. -/
private def scanEntry (scan : Bytes → Option α) (n : Nat) (prev : Option (Bytes × α)) (fresh : Bytes) :=
  if n = 0 then prev else (scan fresh).map (fun a => (fresh,a))

private def scanBodies (scan : Bytes → Option α) (sizes : List Nat) (wire : Wire)
    (previous : Option (Bytes × α) := none) : Option (List Bytes × List α × Bytes) := do
  match sizes with
  | [] => return ([], [], bytes wire)
  | n::ns =>
    guard (n ≤ wire.length)
    let pair ← scanEntry scan n previous (bytes (wire.take n))
    let (defs, summaries, main) ← scanBodies scan ns (wire.drop n) (some pair)
    return (pair.1::defs, pair.2::summaries, main)

private theorem bodies_eq (scan : Bytes → Option α) (sizes : List Nat) (wire : Wire)
    (prev : Option (Bytes × α) := none) (valid : ∀ p ∈ prev, scan p.1 = some p.2 := by simp) :
    scanBodies scan sizes wire prev = (do
      let (routines, main) ← splitBodies sizes wire (prev.map Prod.fst)
      let summaries ← routines.mapM scan
      return (routines, summaries, main)) := by
  induction sizes generalizing wire prev with
  | nil => rfl
  | cons n ns ih =>
    by_cases room : n ≤ wire.length
    · let fresh := bytes (wire.take n)
      let chosen := inheritBody n (prev.map Prod.fst) fresh
      have entry : scanEntry scan n prev fresh = (do
          let b ← chosen
          return (b, ← scan b)) := by
        by_cases zero : n=0
        · cases prev with
          | none => simp [chosen,inheritBody,scanEntry,zero]
          | some p => obtain ⟨b,a⟩ := p; simp [chosen,inheritBody,scanEntry,zero,valid _ rfl]
        · cases h : scan fresh <;> simp [chosen,inheritBody,scanEntry,zero,h]
      simp only [scanBodies, splitBodies, room, guard, if_true, bind]
      change ((scanEntry scan n prev fresh).bind _) = ((chosen.bind _).bind _)
      rw [entry]
      cases c : chosen with
      | none => rfl
      | some b =>
        cases h : scan b with
        | none =>
          cases r : splitBodies ns (wire.drop n) (some b) with
          | none => simp [bind,h,r]
          | some p => obtain ⟨ds,m⟩ := p; simp [bind,h,r,List.mapM_cons]
        | some a =>
          simp only [bind,Option.bind_some,h,pure]
          rw [ih _ (some (b,a)) (by simpa using h)]
          cases r : splitBodies ns (wire.drop n) (some b) with
          | none => simp [r,bind]
          | some p =>
            obtain ⟨ds,m⟩ := p
            cases t : ds.mapM scan <;> simp [bind,r,h,List.mapM_cons,t]
    · simp [scanBodies,splitBodies,room,guard,failure]

/-- Translate the bank and routine loops from the two checked declarations.
Arithmetic uses their checked ranges. A false result discards partial writes;
directory storage, body spans and the workspace are disjoint and backed. -/
def nativeAdmit (scan : Bytes → Option α) (budget : Nat) (program : Bytes) : Option (Scanned α) := do
  let (h, wire) ← cHeader (program.map UInt8.toFin)
  guard (h.banks ≤ budget)
  let (banks, used, wire) ← bankTable cRead nativePlace h.banks 0 wire
  let (n, wire) ← cRead wire
  guard (n ≤ cDefs.limit ∧ n ≤ budget - h.banks)
  let (sizes, wire) ← lengths cRead n wire
  let (routines, summaries, main) ← scanBodies scan sizes wire
  return ⟨⟨h, banks, used, routines, main⟩, summaries, budget - h.banks - n⟩

set_option linter.unusedSimpArgs false in
theorem native_admit_eq (scan : Bytes → Option α) (budget : Nat) (program : Bytes) :
    nativeAdmit scan budget program = admit scan budget program := by
  unfold nativeAdmit admit parse layout
  simp only [cHeader_eq, cRead_eq]
  cases h : Compute.readHeader (program.map UInt8.toFin) with
  | none => rfl
  | some pair =>
    obtain ⟨header, tail⟩ := pair
    simp only [bind, Option.bind_some, banks_eq _ _ _ (by decide : 0 ≤ 520000)]
    cases b : bankTable Header.readU32 place header.banks 0 tail with
    | none => by_cases enough : header.banks ≤ budget <;> simp [guard, enough, failure]
    | some triple =>
      obtain ⟨banks, used, rest⟩ := triple
      cases r : Header.readU32 rest with
      | none => by_cases enough : header.banks ≤ budget <;> simp [guard, enough, failure, r]
      | some pair =>
        obtain ⟨n, wire⟩ := pair
        have limit : cDefs.limit = 255 := rfl
        cases l : lengths Header.readU32 n wire with
        | none =>
          by_cases a : header.banks ≤ budget <;> by_cases w : n ≤ 255 <;>
            by_cases c : n ≤ budget - header.banks <;> simp [guard, *, failure, bind]
        | some pair =>
          obtain ⟨sizes, body⟩ := pair
          cases sp : splitBodies sizes body with
          | none =>
            by_cases a : header.banks ≤ budget <;> by_cases w : n ≤ 255 <;>
              by_cases c : n ≤ budget - header.banks <;>
              simp [guard, *, failure, bind, bodies_eq]
          | some pair =>
            obtain ⟨routines, main⟩ := pair
            cases sm : routines.mapM scan <;>
              by_cases a : header.banks ≤ budget <;> by_cases w : n ≤ 255 <;>
              by_cases c : n ≤ budget - header.banks <;>
              first
              | (have total : header.banks+n ≤ budget := by omega
                 simp [guard, *, failure, bodies_eq, Nat.sub_sub, bind])
              | (have total : ¬ header.banks+n ≤ budget := by omega
                 simp [guard, *, failure, bodies_eq, Nat.sub_sub, bind])

end RegScript.ReleaseDirectory

import RegScript.FourHNativeCode
import RegScript.FourHNativeLoop
import RegScript.FourHNativeSize
import RegScript.FourHNativeTables

/-! End-to-end agreement on the backed, exclusive spans in four_h.h.
A rejection discards all partially initialized output. On success the
result contains the entire forward buffer supplied by the caller. -/
namespace RegScript.FourHNative

private def nativeBody (item : ByteArray) (cap : Nat) (m : Memory) : Option (List UInt8) := do
  let ((lit,dist),cursor) ← tablesFrom buildCode NativeCode.read ⟨item,30⟩
  runLoop lit.read dist.read cap cap ⟨m,0,initialRecent⟩ cursor

private theorem bind_agree {x : Option α} {y : Option β} {r : α → β → Prop}
    (h : Option.Rel r x y) (f : α → Option γ) (g : β → Option γ)
    (equal : ∀ a b, r a b → f a = g b) : x.bind f = y.bind g := by
  cases h with
  | none => rfl
  | some paired => exact equal _ _ paired

private theorem body_eq (item : ByteArray) (cap : Nat) (m : Memory) :
    nativeBody item cap m = do
      let ((lit,dist), cursor) ← FourHWire.tables ⟨item,30⟩
      return (← produce lit dist cap cap ⟨m,0,{}⟩ cursor).1 := by
  unfold nativeBody
  apply bind_agree (tables_rel buildCode NativeCode.read NativeCode.represents buildCode_eq
    (fun _ _ rep => NativeCode.read_eq rep) ⟨item,30⟩)
  rintro ⟨⟨nl,nd⟩,cn⟩ ⟨⟨wl,wd⟩,cw⟩ ⟨lr,dr,e⟩
  change cn = cw at e
  subst cw
  change nl.represents wl at lr
  change nd.represents wd at dr
  simp only [NativeCode.read_eq lr, NativeCode.read_eq dr]
  rw [runLoop_eq wl wd cap cap _ cn (by simp) initial_positive]
  rw [show initialRecent = ({} : FourH.Recent) from rfl]
  cases p : produce wl wd cap cap ⟨m,0,{}⟩ cn <;> rfl

/-- The caller checks a candidate's declared size first and allocates
the resulting capacity. Its initial contents are arbitrary. -/
def nativeDecode (item : ByteArray) (physical : Nat) (m : Memory) : Option (List UInt8) := do
  let cap ← nativeSize item physical
  nativeBody item cap m

theorem nativeDecode_eq (item : ByteArray) (physical : Nat) (m : Memory) :
    nativeDecode item physical m = FourHWire.decode item physical := by
  rw [←bufferedDecode_eq item physical m]
  unfold nativeDecode bufferedDecode
  rw [nativeSize_eq]
  cases size : FourHWire.declaredSize item with
  | none => rfl
  | some cap =>
    by_cases admitted : item.size ≤ physical ∧ physical ≤ 4000000 ∧ cap ≤ min 4000000 (16*physical)
    · simp [admitted, guard, body_eq]
    · simp [admitted, guard, failure, Alternative.failure]

/-- Nullable input and caller-supplied output span at the exported ABI.
A nonempty output requires a backed pointer and exactly the declared size. -/
def decodeABI (input : Option ByteArray) (physical capacity : Nat) (backed : Bool)
    (m : Memory) : Option (List UInt8) := do
  let item ← input
  let size ← nativeSize item physical
  guard (size = capacity ∧ (size = 0 ∨ backed = true))
  nativeBody item size m

theorem decodeABI_eq (input : Option ByteArray) (physical capacity : Nat) (backed : Bool)
    (m : Memory) :
    decodeABI input physical capacity backed m = do
      let item ← input
      let out ← FourHWire.decode item physical
      guard (out.length = capacity ∧ (out.length = 0 ∨ backed = true))
      return out := by
  cases input with
  | none => rfl
  | some item =>
    simp only [decodeABI, bind, Option.bind_some]
    have equal := nativeDecode_eq item physical m
    unfold nativeDecode at equal
    cases size : nativeSize item physical with
    | none => simp [size] at equal; simp [←equal]
    | some n =>
      simp [size] at equal
      cases out : nativeBody item n m with
      | none => simp [out] at equal; simp [←equal, out]
      | some bytes =>
        have wire : FourHWire.decode item physical = some bytes := equal.symm.trans out
        have decl := (FourHWire.decode_bounds wire).1
        have ns := nativeSize_eq item physical
        rw [size, decl] at ns
        simp only [bind, Option.bind_some] at ns
        have len : n = bytes.length := by
          unfold guard at ns
          split at ns <;> simp_all [failure, Alternative.failure]
        subst n
        simp [wire, out]

end RegScript.FourHNative

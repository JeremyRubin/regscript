import RegScript.Nano.Raw.Token
import RegScript.Nano.Batch.Width
import RegScript.Nano.Batch.Record
import RegScript.Nano.Program.Tokens

namespace RegScript.NanoBase.LocalRecord
open ReleaseControl UlebSelect PolicyShape ProgramTokens

/-- All inputs are live scalar pins. A directory implementation can
supply its own bounded routine selector on the enclosing m. -/
structure Ports (n : Nat) extends RawToken.Ports n where
  banks : Fin 32 → Fin n
  free : Fin 32 → Fin n

private def placed (p : Ports raw) (src : Layout raw m) : RawToken.Ports m where
  bytes j i := src.pin (p.bytes j i)
  mode := src.pin p.mode
  zero := src.pin p.zero
  routines i := src.pin (p.routines i)

private def batchPorts (p : Ports raw) : BatchContext.Ports raw := ⟨offset p.bytes 1,p.banks,p.free⟩

def body (p : Ports raw) (src : Layout raw m) (n loops : Nat) (choose : (Nat → Body m) → Body m)
    (scratch : BatchContext.Scratch (n-1) m) (next : Shape → Body m) : Body m :=
  if n=0 then .reject else RawToken.body (placed p src) (n-1) loops
    (BatchWidth.body (batchPorts p) src (n-1) choose scratch) next

def geometry : Token → Option Shape
  | .invalid => none | .marker => some .marker | .atom w _ => some (.atom w)
  | .loop _ s => some (.loop s) | .branch _ h y no => some (.branch h y no)

private theorem shape_eq (d : Directory) (mode : Bool) (full : Bytes) (pc len loops : Nat) (h : UInt8) (bs : Bytes)
    (wire : (full.drop pc).take len = h::bs) :
    ((ReleaseControl.frame d mode loops h bs).map (RawToken.shape bs)) =
      geometry (source d mode full pc len loops) := by
  have fits := source_fits d mode full pc len loops
  simp only [source,wire,CompiledScan.read_eq,Scanner.frame_eq] at fits ⊢
  cases got : ReleaseControl.frame d mode loops h bs with
  | none => rfl
  | some t =>
    cases t with
    | ordinary w => cases w <;> rfl
    | special a r =>
      rw [got] at fits
      change 0<1+bs.length-r.length ∧ _ at fits
      simp only [Option.map_some,RawToken.shape,token,geometry]
      congr 2; omega

theorem body_eq (p : Ports raw) (src : Layout raw m) (program : Bytes) (pc len loops : Nat)
    (d : Directory) (mode : Bool) (f : Frame m) (banks free : Fin (2^32))
    (choose : (Nat → Body m) → Body m) (scratch : BatchContext.Scratch (((program.drop pc).take len).length-1) m)
    (next : Shape → Body m) (wire : Encoded p.bytes (src.get f) ((program.drop pc).take len))
    (modeEq : src.get f p.mode=mode) (zero : src.get f p.zero=false)
    (routines : ∀ i, src.get f (p.routines i)=(min d.routines.length (2^32)).testBit i.val)
    (bankBits : ∀ i, src.get f (p.banks i)=banks.val.testBit i.val) (freeBits : ∀ i, src.get f (p.free i)=free.val.testBit i.val)
    (limits : ∀ bs : Bytes, ReleaseBatch.read d.routines.length banks free bs =
      ReleaseBatch.read d.routines.length d.banks.length (520000-d.bankBytes) bs)
    (select : ∀ g, run (choose g) f = if d.routines.length≤((program.drop pc).take len).length-1 then run (g d.routines.length) f else none)
    (apart : ∀ a s ha hs i, (scratch a s ha hs).localPin (src.pin i) = none)
    (blank : ∀ a s ha hs, (scratch a s ha hs).get f = fun _ => false) :
    run (body p src ((program.drop pc).take len).length loops choose scratch next) f =
      (geometry (source d mode program pc len loops)).bind (fun t => run (next t) f) := by
  generalize viewEq : (program.drop pc).take len=segment at wire select scratch apart blank ⊢
  cases segment with
  | nil => simp [body,source,viewEq,geometry,run]
  | cons h bs =>
    have span : (h::bs).length-1=bs.length := by simp
    let bytes := bs
    have wires := offset_eq p.bytes (src.get f) (h::bs) wire 1
    have enc : Encoded (batchPorts p).bytes (src.get f) bytes := by
      simpa only [batchPorts,bytes,List.drop_succ_cons,List.drop_zero] using wires
    have bEq (next' : Nat → Body m) :
        run (BatchWidth.body (batchPorts p) src ((h::bs).length-1) choose scratch next') f =
          (ReleaseBatch.read d.routines.length d.banks.length (520000-d.bankBytes) bytes).bind
            (fun q => run (next' (1+(bytes.length-q.2.length))) f) := by
      have eqn : (h::bs).length-1=bytes.length := span
      generalize (h::bs).length-1=c at eqn scratch select apart blank ⊢
      subst c
      rw [BatchWidth.body_eq _ _ bytes _ banks free _ _ _ _ enc bankBits freeBits select apart blank,limits]
    rw [body,if_neg (by simp)]
    change run (RawToken.body (placed p src) bs.length loops
      (BatchWidth.body (batchPorts p) src ((h::bs).length-1) choose scratch) next) f = _
    rw [RawToken.body_eq (placed p src) h bs _ _ d mode f (fun j hj b => wire j hj b) modeEq zero routines _ bEq]
    rw [← shape_eq d mode program pc len loops h bs viewEq,Option.bind_map]
    rfl

end RegScript.NanoBase.LocalRecord

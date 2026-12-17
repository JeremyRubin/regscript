import RegScript.NanoSignatureFrame
import RegScript.NanoTransactionSelect
import RegScript.NanoRecordLayout

namespace RegScript.NanoBase.SignatureDispatch
open SignatureTemplate SignatureFrame CandidateProbe TransactionFields OperandFrame

/-- Each accepted mode may reuse the same scratch, sized for the largest
of the finite input/mode circuits. Rejected modes need no workspace. -/
abbrev Scratch (p : Ports s ann n) (m : Nat) := ∀ (i : Fin s.inputs.length) (flag : UInt8) (v : Form s),
  make s i ann flag=some v → Layout (Circuit.wordProgram (expr p v)).size m

def arm (p : Ports s ann n) (src : Layout n m) (scratch : Scratch p m) (out : Layout 256 m)
    (i : Fin s.inputs.length) (t : UInt8) : Body m :=
  match h : make s i ann t with
  | none => .reject
  | some v => SignatureFrame.body p v src (scratch i t v h) out

def body (p : Ports s ann n) (src : Layout n m) (scratch : Scratch p m) (out : Layout 256 m)
    (flag : Fin 8 → Fin n) : Body m :=
  withInput s (src.inside p.raw) fun i =>
    (Route.index 8 flag 256 (fun t => .send t.toUInt8)).body src (arm p src scratch out i)

def observe (out : Layout 256 m) (f : Frame m) := ByteOutput.read 32 (bits (out.get f))

private theorem arm_eq (p : Ports s ann n) (src : Layout n m) (scratch : Scratch p m) (out : Layout 256 m)
    (i : Fin s.inputs.length) (t : UInt8) (f : Frame m)
    (apart : ∀ v h j,(scratch i t v h).localPin (src.pin j)=none)
    (separate : ∀ v h j,out.localPin ((scratch i t v h).pin j)=none) :
    (run (arm p src scratch out i t) f).map (observe out) = (make s i ann t).map
      (fun v => Hash.sha256 (eval (fun k => (part p k).map (octet (src.get f))) v)) := by
  unfold arm
  split
  next made => rw [made]; rfl
  next v made =>
    obtain ⟨g,ran,value,_⟩ := SignatureFrame.body_eq p v src (scratch i t v made) out f
      (apart v made) (separate v made)
    rw [ran,made]; exact congrArg some value

/-- Every mode, including default, ACP and SINGLE, is chosen from the
actual flag byte. Input selection reads the original transaction index. -/
theorem body_eq (tx : Host.Tx) (idx : UInt32) (leaf : Bytes) (ann : Option Bytes) (site : UInt32)
    (p : Ports (shape tx) (ann.map List.length) n) (src : Layout n m) (scratch : Scratch p m)
    (out : Layout 256 m) (flag : Fin 8 → Fin n) (f : Frame m)
    (raw : p.raw.get (src.get f)=encode tx idx)
    (committed : (part p .leaf).map (octet (src.get f))=leaf)
    (annex : (part p .annex).map (octet (src.get f))=ann.getD [])
    (location : (part p .site).map (octet (src.get f))=Host.le 4 site.toNat)
    (apart : ∀ i t v h j,(scratch i t v h).localPin (src.pin j)=none)
    (separate : ∀ i t v h j,out.localPin ((scratch i t v h).pin j)=none) :
    (run (body p src scratch out flag) f).map (observe out) =
      Host.sighash Hash.sha256 tx idx leaf ann site.toNat (octet (src.get f) flag) := by
  let t := octet (src.get f) flag
  have original : (src.inside p.raw).get f=encode tx idx := by rw [Layout.inside_get,raw]
  rw [body,withInput_eq _ _ _ _ _ original]
  by_cases valid : idx.toNat<(shape tx).inputs.length
  · simp only [dif_pos valid,Route.body_eq,Route.eval]
    have read : number (src.get f) flag=t.toNat := rfl
    have inByte : t.toNat<256 := t.toNat_lt
    rw [read,if_pos inByte]
    simp only [Option.bind_some]
    rw [show t.toNat.toUInt8=t from UInt8.toNat_inj.mp (Nat.mod_eq_of_lt t.toNat_lt)]
    have values (k : Part (shape tx)) : (part p k).map (octet (src.get f))=fields tx idx leaf ann site k := by
      cases k with
      | tx k => exact tx_eq tx idx p _ raw k
      | leaf => exact committed
      | annex => exact annex
      | site => exact location
    rw [arm_eq p src scratch out _ t f (apart _ t) (separate _ t),funext values]
    exact make_eq tx idx valid leaf ann site t
  · rw [dif_neg valid]
    have bad : tx.inputs.length≤idx.toNat := by simpa [shape] using valid
    rw [←Auth.sighash_eq]
    change none = Auth.sighash Hash.sha256 tx idx leaf ann site.toNat t
    cases mode : Auth.sigMode t <;>
      simp [Auth.sighash,Auth.sighashWithTag,mode,List.getElem?_eq_none bad,bind,guard,failure]

end RegScript.NanoBase.SignatureDispatch

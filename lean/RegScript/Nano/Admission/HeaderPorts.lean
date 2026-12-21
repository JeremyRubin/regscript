import RegScript.Nano.Admission.HeaderWindow
import RegScript.Nano.Storage.PinnedWord

namespace RegScript.NanoBase.HeaderPorts
open Std.Tactic.BVDecide CompiledMerkle ShaMessage CandidateProbe

/-- Little-endian length and the first six backed byte lanes are enough
to produce the whole header and directory cursor. -/
structure Ports (n : Nat) where
  length : Fin 32 → Fin n
  bytes : Fin 6 → BytePins n

private def source := (BVExpr.var 0 : BVExpr 80)
private def raw := List.ofFn fun i : Fin 6 => BVExpr.extract (8*i.val) 8 source
private def len := BVExpr.extract 48 32 source

def expression : BVExpr 69 :=
  let header := SizedHeader.header raw len
  .append header (SizedHeader.cursor header) rfl

private def pin (p : Ports n) (i : Fin 80) : Fin n :=
  if h : i.val<48 then p.bytes ⟨i.val/8,by omega⟩ ⟨i.val%8,by omega⟩
  else p.length ⟨i.val-48,by have := i.isLt; omega⟩

private def assign (p : Ports n) (f : Frame n) : BVExpr.Assignment :=
  .leaf ⟨bits (fun i => f (pin p i))⟩

def body (p : Ports n) (src : Layout n frame) (scratch : Layout (Circuit.wordProgram expression).size frame)
    (out : Layout 69 frame) : Body frame := PinnedWord.body (pin p) expression src scratch out

private theorem extract_eq (p : Ports n) (f : Frame n) (base k : Nat) (fit : base+k ≤ 80)
    (i : Fin k) :
    (((BVExpr.extract base k source).eval (assign p f)).getLsbD i.val) =
      f (pin p ⟨base+i.val,by have := i.isLt; omega⟩) := by
  change (((bits (fun j => f (pin p j))).extractLsb' base k).getLsbD i.val) = _
  rw [BitVec.getLsbD_extractLsb',bits_at _ ⟨_,by have := i.isLt; omega⟩]
  simp [i.isLt]

private theorem sources (p : Ports n) (f : Frame n) :
    raw.map (byte (assign p f)) = List.ofFn (fun i => octet f (p.bytes i)) ∧
    len.eval (assign p f) = bits (fun i => f (p.length i)) := by
  constructor
  · rw [raw,List.map_ofFn]
    congr 1
    funext i
    apply UInt8.toBitVec_inj.mp
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    have hi := i.isLt
    have v := extract_eq p f (8*i.val) 8 (by omega) ⟨j,hj⟩
    rw [octet_at f _ ⟨j,hj⟩]
    simpa [byte,raw,pin,show 8*i.val+j<48 by omega,show (8*i.val+j)/8=i.val by omega,
      show (8*i.val+j)%8=j by omega] using v
  · apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [bits_at _ ⟨i,hi⟩]
    simpa [len,pin,show ¬48+i<48 by omega] using extract_eq p f 48 32 (by decide) ⟨i,hi⟩

def observe (out : Layout 69 n) (f : Frame n) : Option (Compute.Header × Nat) :=
  let v := bits (out.get f)
  (HeaderFacts.decode (v.extractLsb' 32 37)).map fun hdr => (hdr,(v.extractLsb' 0 32).toNat)

/-- The source buffer may have a dirty suffix beyond the live length. -/
theorem body_eq (p : Ports n) (src : Layout n frame) (scratch : Layout (Circuit.wordProgram expression).size frame)
    (out : Layout 69 frame) (f : Frame frame)
    (apart : ∀ i, scratch.localPin (src.pin i) = none) (offOut : ∀ i, out.localPin (scratch.pin i) = none) :
    let bytes := (List.ofFn fun i => octet (src.get f) (p.bytes i)).map UInt8.toFin
    let wire := bytes.take (bits fun i => src.get f (p.length i)).toNat
    ∃ g, run (body p src scratch out) f = some g ∧
      observe out g = ((Compute.readHeader wire).map Prod.fst).map (fun hdr => (hdr,SizedHeader.consumed hdr)) ∧
      ∀ j, out.localPin j = none → scratch.localPin j = none → g j = f j := by
  let a := assign p (src.get f)
  obtain ⟨g,ran,val,rest⟩ := PinnedWord.body_eq (pin p) expression src scratch out f apart offOut
  refine ⟨g,ran,?_,rest⟩
  change bits (out.get g) = expression.eval a at val
  have stages := SizedHeader.receipt_eq raw len a
  have s := sources p (src.get f)
  have bs : raw.map (fun x => (byte a x).toFin) =
      (List.ofFn fun i => octet (src.get f) (p.bytes i)).map UInt8.toFin := by
    simpa only [List.map_map,Function.comp_def] using congrArg (List.map UInt8.toFin) s.1
  dsimp only at stages
  rw [bs,show len.eval a = _ from s.2] at stages
  simp only [observe,val,expression,BVExpr.eval_append,BitVec.extractLsb'_append_eq_left,
    BitVec.extractLsb'_append_eq_right]
  exact stages

/-- The body uses the checked candidate's first six byte lanes and its
live length. Its result describes the entire selected program. -/
theorem selected (p : Ports n) (src : Layout n frame) (scratch : Layout (Circuit.wordProgram expression).size frame)
    (out : Layout 69 frame) (f : Frame frame) (program : Bytes)
    (apart : ∀ i, scratch.localPin (src.pin i) = none) (offOut : ∀ i, out.localPin (scratch.pin i) = none)
    (length : (bits fun i => src.get f (p.length i)).toNat = program.length)
    (first : ∀ i : Fin 6, ∀ hi : i.val < program.length, octet (src.get f) (p.bytes i) = program[i.val]) :
    ∃ g, run (body p src scratch out) f = some g ∧
      observe out g = ((Compute.readHeader (program.map UInt8.toFin)).map Prod.fst).map
        (fun hdr => (hdr,SizedHeader.consumed hdr)) ∧
      ∀ j, out.localPin j = none → scratch.localPin j = none → g j = f j := by
  obtain ⟨g,ran,ok,rest⟩ := body_eq p src scratch out f apart offOut
  refine ⟨g,ran,?_,rest⟩
  rw [length] at ok
  have slice : ((List.ofFn fun i => octet (src.get f) (p.bytes i)).map UInt8.toFin).take program.length =
      (program.map UInt8.toFin).take 6 := by
    apply List.ext_getElem
    · simp [Nat.min_comm]
    · intro i hl hr
      have hi : i < 6 ∧ i < program.length := by simp at hr; omega
      simp only [List.getElem_take,List.getElem_map,List.getElem_ofFn]
      rw [first ⟨i,hi.1⟩ hi.2]
  rw [slice,SizedHeader.bounded] at ok
  exact ok

end RegScript.NanoBase.HeaderPorts

import RegScript.Nano.Curve.Domain
import RegScript.Nano.Curve.Signature
import RegScript.Nano.Control.GateBranch
import RegScript.Nano.Admission.CandidateProbe
import RegScript.Nano.Curve
import RegScript.Nano.Hashing.Hash
import RegScript.Nano.Control.ControlBranch

namespace RegScript.NanoBase.CurvePorts
open Std.Tactic.BVDecide ShaMessage CandidateProbe

private def slots (w : Nat) (xs : List ByteExpr) (i : Fin 7) : BVExpr (DomainCircuit.width w) :=
  if i.val=6 then match xs with
    | [] => .const 256
    | b::_ => .extract 0 _ b
  else CurveSignature.read _ ((xs.drop (i.val*w)).take w)

private theorem slots_eq (w : Nat) (xs : List ByteExpr) (i : Fin 7) (a : BVExpr.Assignment) :
    ((slots w xs i).eval a)=BitVec.ofNat (DomainCircuit.width w) (DomainCircuit.slots w (xs.map (byte a)) i) := by
  by_cases last : i.val=6
  · cases xs <;> simp only [slots,DomainCircuit.slots,last,if_true,List.map_cons,List.map_nil,List.head?_cons,
        List.head?_nil,Option.elim_some,Option.elim_none,BVExpr.eval_const,BVExpr.eval_extract]
    all_goals rfl
  · simp only [slots,DomainCircuit.slots,last,if_false,CurveSignature.read_eq,List.map_take,List.map_drop];rfl

private def domainExpr (w n : Nat) :=
  DomainCircuit.checkWith w (slots w (fixed n 0 n))

private theorem domain_eq (w : Nat) (p : List (BytePins m)) (f : Frame m) :
    (domainExpr w p.length).eval (assign p f)=curveDomain w (p.map (octet f)) := by
  rw [domainExpr,DomainCircuit.fields_eq (fields:=((fixed p.length 0 p.length).map (byte (assign p f))))
    _ _ _ (fun i => slots_eq _ _ i _),fixed_eq _ _ _ _ (by omega),curveDomain_eq]
  simp

private def predicate (p : List (BytePins m)) (expr : Unit → BVLogicalExpr)
    (test : Frame m → Bool) (correct : ∀ f,(expr ()).eval (assign p f)=test f) (yes no : Body m) : ControlBranch.Checked m where
  body _ := GateBranch.body (expr ()) (CandidateProbe.wire p) yes no
  evaluate f := if test f then run yes f else run no f
  correct f := by rw [GateBranch.body_eq _ _ _ _ _ _ (CandidateProbe.wire_eq _ _),correct]

def domain (w : Nat) (p : List (BytePins m)) (yes no : Body m) : ControlBranch.Checked m :=
  predicate p (fun _ => domainExpr w p.length) (fun f => curveDomain w (p.map (octet f))) (domain_eq w p) yes no

def inShape : (sh : CurveSignature.Shape) → Bytes → VM.Domain
  | .named id,_ => .named id
  | .explicit n,raw => .explicit n raw

private def fieldBytes (sh : CurveSignature.Shape) (raw : List (BytePins m)) := match sh with
  | .named _ => []
  | .explicit _ => raw

private def signedExpr (sh : CurveSignature.Shape) (a b c d : Nat) :=
  let n := a+(b+(c+d))
  CurveSignature.expression sh (fixed n 0 a) (fixed n a b) (fixed n (a+b) c) (fixed n (a+b+c) d)

private theorem signed_eq (sh : CurveSignature.Shape) (raw pk sig msg : List (BytePins m)) (f : Frame m) :
    let fields := fieldBytes sh raw
    (signedExpr sh fields.length pk.length sig.length msg.length).eval (assign (fields++(pk++(sig++msg))) f)=
      schnorr sha256 (inShape sh (raw.map (octet f))) (pk.map (octet f)) (sig.map (octet f)) (msg.map (octet f)) := by
  let fs := fieldBytes sh raw
  let ports := fs++(pk++(sig++msg))
  let a := assign ports f
  let n := fs.length+(pk.length+(sig.length+msg.length))
  have extent : n=ports.length := by simp [n,ports]
  have field (p : List (BytePins m)) (off : Nat) (fit : off+p.length≤ports.length) (span : (ports.drop off).take p.length=p) :
      (fixed n off p.length).map (byte a)=p.map (octet f) := by rw [extent,fixed_eq _ _ _ _ fit,span]
  have zero := field fs 0 (by simp [ports]) (by simp [ports])
  have one := field pk fs.length (by simp [ports]) (by simp [ports])
  have two := field sig (fs.length+pk.length) (by simp [ports];omega) (by rw [←List.drop_drop];simp [ports])
  have three := field msg (fs.length+pk.length+sig.length) (by simp [ports];omega)
    (by rw [←List.drop_drop,←List.drop_drop];simp [ports])
  let dom := inShape sh (raw.map (octet f))
  have kind : CurveSignature.shape dom=sh := by cases sh <;> rfl
  have bytes : CurveSignature.raw dom=fs.map (octet f) := by cases sh <;> rfl
  have sem := CurveSignature.expression_eq dom (fixed n 0 fs.length) (fixed n fs.length pk.length)
    (fixed n (fs.length+pk.length) sig.length) (fixed n (fs.length+pk.length+sig.length) msg.length)
    a (zero.trans bytes.symm)
  rw [kind,one,two,three] at sem
  rw [schnorr_eq,sha256_eq]
  exact sem

def signature (sh : CurveSignature.Shape) (raw pk sig msg : List (BytePins m)) (yes no : Body m) : ControlBranch.Checked m :=
  let fs := fieldBytes sh raw
  predicate (fs++(pk++(sig++msg))) (fun _ => signedExpr sh fs.length pk.length sig.length msg.length)
    (fun f => schnorr sha256 (inShape sh (raw.map (octet f))) (pk.map (octet f)) (sig.map (octet f)) (msg.map (octet f)))
    (signed_eq sh raw pk sig msg) yes no

theorem domain_result (w : Nat) (p : List (BytePins m)) (yes no : Body m) (f : Frame m) :
    (domain w p yes no).evaluate f=if VM.validDomain w (p.map (octet f)) then run yes f else run no f := by
  change (if curveDomain w (p.map (octet f)) then _ else _)=_
  rw [curveDomain_eq]

theorem signature_result (sh : CurveSignature.Shape) (raw pk sig msg : List (BytePins m)) (yes no : Body m) (f : Frame m) :
    (signature sh raw pk sig msg yes no).evaluate f=
      if VM.Schnorr.verify Hash.sha256 (inShape sh (raw.map (octet f))) (pk.map (octet f)) (sig.map (octet f)) (msg.map (octet f))
      then run yes f else run no f := by
  change (if schnorr sha256 _ _ _ _ then _ else _)=_
  rw [schnorr_eq,sha256_eq]

end RegScript.NanoBase.CurvePorts

import RegScript.Nano.Admission.CandidateProbe

namespace RegScript.NanoBase.RootProbe
open Std.Tactic.BVDecide ShaMessage CompiledMerkle CandidateProbe

private def record (siblings script : Nat) :=
  let width := 32+siblings+script
  let digest := fixed width 0 32
  let path := fixed width 32 siblings
  let spent := fixed width (32+siblings) script
  let yes := equal spent (literal 0x52 :: literal 0x20 :: root path digest)
  mux yes (literal 1) (literal 0) :: digest

/-- Accept an already computed TapLeaf and fold only its siblings.
Scratch sizing is independent of the committed program's length. -/
def expr (siblings script : Nat) : BVExpr 264 := .extract 0 264 (ByteOutput.pack (record siblings script))

def body (digest path script : List (BytePins n)) (src : Layout n m)
    (scratch : Layout (Circuit.wordProgram (expr path.length script.length)).size m) (out : Layout 264 m) : Body m :=
  call (expr path.length script.length) (digest++path++script) src scratch out

def result (digest path script : Bytes) : Bytes :=
  (if script==([0x52,0x20]++Host.merkleRoot Hash.sha256 path digest) then 1 else 0)::digest

theorem expr_eq (digest path script : List (BytePins n)) (f : Frame n) (width : digest.length=32) :
    ByteOutput.read 33 ((expr path.length script.length).eval (assign (digest++path++script) f)) =
      result (digest.map (octet f)) (path.map (octet f)) (script.map (octet f)) := by
  let ports := digest++path++script
  let a := assign ports f
  let size := 32+path.length+script.length
  have len : ports.length=size := by simp [ports,size,width,Nat.add_assoc]
  have d : (fixed size 0 32).map (byte a)=digest.map (octet f) := by
    rw [←len,fixed_eq] <;> simp [ports,←width]
  have p : (fixed size 32 path.length).map (byte a)=path.map (octet f) := by
    rw [←len,fixed_eq] <;> simp [ports,←width,List.append_assoc]
  have s : (fixed size (32+path.length) script.length).map (byte a)=script.map (octet f) := by
    rw [←len,fixed_eq]
    · have dropped : ports.drop (32+path.length)=script := by
        change ((digest++path)++script).drop (32+path.length)=script
        rw [←width,←List.length_append,List.drop_left]
      rw [dropped]; simp
    · omega
  dsimp only [size] at d p s
  change ByteOutput.read 33 ((BVExpr.extract 0 (8*33) (ByteOutput.pack (record path.length script.length))).eval a)=_
  rw [packed _ _ _ (by simp [record,fixed])]
  simp only [record,List.map_cons,mux_eq,equal_eq,root_eq,d,p,s]
  rfl

theorem body_eq (digest path script : List (BytePins n)) (src : Layout n m)
    (scratch : Layout (Circuit.wordProgram (expr path.length script.length)).size m) (out : Layout 264 m) (f : Frame m)
    (width : digest.length=32) (apart : ∀ i,scratch.localPin (src.pin i)=none)
    (separate : ∀ i,out.localPin (scratch.pin i)=none) :
    ∃ g,run (body digest path script src scratch out) f=some g ∧ observe out g=
      result (digest.map (octet (src.get f))) (path.map (octet (src.get f))) (script.map (octet (src.get f))) ∧
      ∀ j,out.localPin j=none → scratch.localPin j=none → g j=f j := by
  obtain ⟨g,ran,val,keep⟩ := call_eq _ (digest++path++script) src scratch out f apart separate
  exact ⟨g,ran,val.trans (expr_eq digest path script _ width),keep⟩

end RegScript.NanoBase.RootProbe

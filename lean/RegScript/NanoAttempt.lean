import RegScript.Nano.Circuit.Product

namespace RegScript.NanoBase.Attempt

/-- Speculatively decode a record without letting an invalid byte at an
unvisited address reject the enclosing interval. A failed trial leaves its
scratch private. The flag is sticky until its caller starts a fresh trial. -/
def failedPin (n : Nat) := (Product.right n 1).pin 0

private def guarded (p : Body (n+1)) : Body (n+1) :=
  .branch (failedPin n) .skip p

def body : Body n → Body (n+1)
  | .skip => .skip
  | .reject => (Product.right n 1).link (Product.constant (fun _ => true))
  | .literal i b => (Product.left n 1).link (.literal i b)
  | .nand i j k => (Product.left n 1).link (.nand i j k)
  | .seq a b => .seq (body a) (guarded (body b))
  | .branch i yes no => .branch ((Product.left n 1).pin i) (body yes) (body no)
  | .repeatN count p => .repeatN count (guarded (body p))

def input (f : Frame n) (failed := false) : Frame (n+1) := Product.pack f (fun _ => failed)

def observe (f : Frame (n+1)) : Option (Frame n) :=
  if f (failedPin n) then none else some ((Product.left n 1).get f)

@[simp] private theorem observe_input (f : Frame n) (b : Bool) :
    observe (input f b) = if b then none else some f := by simp [observe,input,failedPin]

private def Result (s : Frame (n+1)) (result : Option (Frame n)) (p : Body (n+1)) :=
  ∃ f : Frame n, ∃ b : Bool, run p s = some (input f b) ∧ observe (input f b) = result

private theorem guard_eq (f : Frame n) (b : Bool) (p : Body (n+1)) :
    run (guarded p) (input f b) = if b then some (input f b) else run p (input f b) := by
  cases b <;> simp [guarded,failedPin,run,input]

private theorem repeat_eq (p : Body n) (k : Nat)
    (step : ∀ f, Result (input f false) (run p f) (body p)) (f : Frame n) (b : Bool) :
    Result (input f b) ((observe (input f b)).bind (run (.repeatN k p))) (.repeatN k (guarded (body p))) := by
  induction k generalizing f b with
  | zero => exact ⟨f,b,rfl,by cases b <;> simp [run] <;> rfl⟩
  | succ k ih =>
    simp only [Result,run,foldM_uniform_succ]
    cases b with
    | true =>
      rw [guard_eq,if_pos rfl,Option.bind_some]
      simpa [Result,run] using ih f true
    | false =>
      rcases step f with ⟨g,flag,ran,obs⟩
      rw [guard_eq,if_neg (by decide),ran,Option.bind_some]
      rcases ih g flag with ⟨out,b,rest,model⟩
      refine ⟨out,b,rest,?_⟩
      rw [model,obs]
      simp [run]

theorem body_result (p : Body n) (f : Frame n) :
    ∃ g : Frame n, ∃ flag : Bool, run (body p) (input f) = some (input g flag) ∧
      observe (input g flag) = run p f := by
  change Result (input f false) (run p f) (body p)
  induction p generalizing f with
  | skip => exact ⟨f,false,rfl,by simp [run]⟩
  | reject => exact ⟨f,true,by simp [body,input,Product.run_right],by simp [run]⟩
  | literal i b => exact ⟨fun k => if k=i then b else f k,false,by simp [body,input,Product.run_left,run],by simp [run]⟩
  | nand i j k => exact ⟨fun q => if q=i then !(f j && f k) else f q,false,by simp [body,input,Product.run_left,run],by simp [run]⟩
  | branch i yes no hy hn =>
    cases h : f i
    · simpa [Result,body,run,input,h] using hn f
    · simpa [Result,body,run,input,h] using hy f
  | seq a b ha hb =>
    rcases ha f with ⟨g,flag,ran,obs⟩
    unfold Result
    simp only [body,run,ran,Option.bind_some,guard_eq]
    cases flag with
    | false =>
      simpa [Result,← obs] using hb g
    | true =>
      exact ⟨g,true,rfl,by simp [← obs]⟩
  | repeatN k p ih => simpa [body] using repeat_eq p k ih f false

theorem run_eq (p : Body n) (f : Frame n) :
    (run (body p) (input f)).bind observe = run p f := by
  rcases body_result p f with ⟨g,b,ran,eq⟩
  simp [ran,eq]

end RegScript.NanoBase.Attempt

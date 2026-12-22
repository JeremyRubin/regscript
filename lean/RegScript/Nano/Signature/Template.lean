import RegScript.Nano.Transaction.Fields
import RegScript.Nano.Program.CompiledSighash

namespace RegScript.NanoBase.SignatureTemplate
open TransactionFields Preimage

/-- Signature-specific inputs are the authenticated leaf and annex and
the selected SIGHASH position. All remaining fields alias the original transaction. -/
inductive Part (s : Shape) where
  | tx (key : Key s)
  | leaf | annex | site

abbrev Form (s : Shape) := Plan (Part s)

def cat (ps : List (Plan α)) := ps.foldr Plan.append (.literal [])
def group (ps : List (Plan α)) := Plan.hash (cat ps)
def raw (k : Key s) : Form s := .field (.tx k)
def varBytes (k : Key s) : Form s := .append (.literal (Host.compact (width s k))) (raw k)
def prevout (i : Fin s.inputs.length) : Form s := cat [raw (.prevHash i),raw (.prevIndex i)]
def spent (i : Fin s.inputs.length) : Form s := cat [raw (.spentAmount i),varBytes (.spentScript i)]
def output (i : Fin s.outputs.length) : Form s := cat [raw (.amount i),varBytes (.script i)]

/-- One BIP341 mode and selected input. Its message geometry depends
only on public shape, including annex presence and byte length. -/
def make (s : Shape) (i : Fin s.inputs.length) (annex : Option Nat) (t : UInt8) : Option (Form s) := do
  let m ← Auth.sigMode t
  let ins := List.finRange s.inputs.length
  let outs := List.finRange s.outputs.length
  let common := if m.anyone then .literal [] else cat [group (ins.map prevout),
    group (ins.map (fun j => raw (.spentAmount j))),group (ins.map (fun j => varBytes (.spentScript j))),
    group (ins.map (fun j => raw (.sequence j)))]
  let allOut := if m.allOutputs then group (outs.map output) else .literal []
  let current := if m.anyone then cat [prevout i,spent i,raw (.sequence i)] else raw .selected
  let ann := (annex.map fun bytes => Plan.hash (.append (.literal (Host.compact bytes)) (.field .annex))).getD (.literal [])
  let single ← if m.single then
    if ok : i.val<s.outputs.length then some (Plan.hash (output ⟨i.val,ok⟩)) else none
    else some (.literal [])
  let tag := Hash.sha256 "TapSighash".toUTF8.data.toList
  return cat [.literal tag,.literal tag,.literal [0],.literal [t],raw .version,raw .lockTime,common,allOut,
    .literal [if annex.isSome then 3 else 2],current,ann,single,.field .leaf,.literal [0],.field .site]

def material (field : α → β) : Plan α → Plan β
  | .field k => .field (field k)
  | .literal cs => .literal cs
  | .append x y => .append (material field x) (material field y)
  | .hash x => .hash (material field x)

def eval (field : α → Bytes) (f : Plan α) := Preimage.denote (material field f)

private theorem eval_lit (F : α → Bytes) (xs : Bytes) : eval F (.literal xs)=xs := rfl
private theorem eval_field (F : α → Bytes) (v : α) : eval F (.field v)=F v := rfl
private theorem eval_hash (F : α → Bytes) (v : Plan α) : eval F (.hash v)=Hash.sha256 (eval F v) := rfl
private theorem eval_append (F : α → Bytes) (x y : Plan α) : eval F (.append x y)=eval F x ++ eval F y := rfl

theorem eval_cat (field : α → Bytes) (parts : List (Plan α)) :
    eval field (cat parts) = parts.flatMap (eval field) := by
  induction parts with
  | nil => rfl
  | cons p ps ih => exact congrArg (eval field p ++ ·) ih

def fields (tx : Host.Tx) (idx : UInt32) (leaf : Bytes) (annex : Option Bytes) (site : UInt32) : Part (shape tx) → Bytes
  | .tx k => data tx idx k
  | .leaf => leaf
  | .annex => annex.getD []
  | .site => Host.le 4 site.toNat

def wires (field : α → List ShaMessage.ByteExpr) : Plan α → List ShaMessage.ByteExpr
  | .field k => field k
  | .literal cs => cs.map ShaMessage.literal
  | .append x y => wires field x ++ wires field y
  | .hash x => ShaMessage.digestExpr (wires field x)

theorem wires_eq (assign : Std.Tactic.BVDecide.BVExpr.Assignment) (rawFields : α → List ShaMessage.ByteExpr)
    (value : α → Bytes) (same : ∀ k, (rawFields k).map (ShaMessage.byte assign)=value k) (f : Plan α) :
    (wires rawFields f).map (ShaMessage.byte assign)=eval value f := by
  induction f with
  | field k => exact same k
  | literal cs => simp [wires,eval,material,Preimage.denote,ShaMessage.literal,ShaMessage.byte,List.map_map,Function.comp_def]
  | append x y hx hy => exact (List.map_append ..).trans (by rw [hx,hy]; rfl)
  | hash x ih => rw [wires,ShaMessage.digestExpr_eq,ih]; rfl

private theorem over (xs : List α) (n : Nat) (shapeEq : n = xs.length) (get : Fin n → β) (value : α → β)
    (agrees : ∀ i, get i = value (xs[i.val]'(shapeEq ▸ i.isLt))) :
    (List.finRange n).map get = xs.map value := by
  apply List.ext_getElem
  · simp [shapeEq]
  · intro j from_ to_
    have h : j<n := by simpa using from_
    simp only [List.getElem_map,List.getElem_finRange]
    exact agrees ⟨j,h⟩

private theorem valueOf (tx : Host.Tx) (idx : UInt32) (leaf : Bytes) (ann : Option Bytes) (site : UInt32)
    (key : Key (shape tx)) :
    eval (fields tx idx leaf ann site) (raw key)=data tx idx key := rfl

private theorem varOf (tx : Host.Tx) (idx : UInt32) (leaf : Bytes) (ann : Option Bytes) (site : UInt32)
    (key : Key (shape tx)) :
    eval (fields tx idx leaf ann site) (varBytes key)=Host.varBytes (data tx idx key) := by
  change Host.compact (width (shape tx) key) ++ _=_
  rw [←field_width tx idx key]; rfl

private theorem prevOf (tx : Host.Tx) (idx : UInt32) (leaf : Bytes) (ann : Option Bytes) (site : UInt32)
    (i : Fin (shape tx).inputs.length) :
    eval (fields tx idx leaf ann site) (prevout i) = (tx.inputs[i.val]'(by simpa [shape] using i.isLt)).prevout := by
  simp only [prevout,eval_cat,List.flatMap_cons,List.flatMap_nil,valueOf,List.append_nil]; rfl

private theorem spentOf (tx : Host.Tx) (idx : UInt32) (leaf : Bytes) (ann : Option Bytes) (site : UInt32)
    (i : Fin (shape tx).inputs.length) :
    eval (fields tx idx leaf ann site) (spent i) = (tx.inputs[i.val]'(by simpa [shape] using i.isLt)).spent.serialize := by
  simp only [spent,eval_cat,List.flatMap_cons,List.flatMap_nil,valueOf,varOf,List.append_nil]; rfl

private theorem outOf (tx : Host.Tx) (idx : UInt32) (leaf : Bytes) (ann : Option Bytes) (site : UInt32)
    (i : Fin (shape tx).outputs.length) :
    eval (fields tx idx leaf ann site) (output i) = (tx.outputs[i.val]'(by simpa [shape] using i.isLt)).serialize := by
  simp only [output,eval_cat,List.flatMap_cons,List.flatMap_nil,valueOf,varOf,List.append_nil]; rfl

theorem make_eq (tx : Host.Tx) (idx : UInt32) (ok : idx.toNat<(shape tx).inputs.length)
    (leaf : Bytes) (ann : Option Bytes) (site : UInt32) (t : UInt8) :
    (make (shape tx) ⟨idx.toNat,ok⟩ (ann.map List.length) t).map (fun p => Hash.sha256 (eval (fields tx idx leaf ann site) p)) =
      Host.sighash Hash.sha256 tx idx leaf ann site.toNat t := by
  let E := eval (fields tx idx leaf ann site)
  let ins := (shape tx).inputs.length
  let outs := (shape tx).outputs.length
  have ni : ins=tx.inputs.length := by simp [ins,shape]
  have no : outs=tx.outputs.length := by simp [outs,shape]
  have byInput (generate : Fin ins → Form (shape tx)) (get : Host.Input → Bytes)
      (each : ∀ i, E (generate i)=get (tx.inputs[i.val]'(ni ▸ i.isLt))) :
      E (group ((List.finRange ins).map generate))=Hash.sha256 (tx.inputs.flatMap get) := by
    change Hash.sha256 (eval _ (cat _))=_
    rw [eval_cat,List.flatMap_map]
    have vals := over tx.inputs ins ni (fun j => E (generate j)) get each
    exact congrArg Hash.sha256 (congrArg List.flatten vals)
  have allOut : E (group ((List.finRange outs).map output))=Hash.sha256 (tx.outputs.flatMap Host.Output.serialize) := by
    change Hash.sha256 (eval _ (cat _))=_
    rw [eval_cat,List.flatMap_map]
    have vals := over tx.outputs outs no (fun j => E (output j)) Host.Output.serialize (outOf tx idx leaf ann site)
    exact congrArg Hash.sha256 (congrArg List.flatten vals)
  have p := byInput prevout Host.Input.prevout (prevOf tx idx leaf ann site)
  have amounts := byInput (fun j => raw (.spentAmount j)) (fun v => Host.le 8 v.spent.amount.toNat) (fun _ => rfl)
  have scripts := byInput (fun j => varBytes (.spentScript j)) (fun v => Host.varBytes v.spent.script)
    (fun j => varOf tx idx leaf ann site (.spentScript j))
  have sequences := byInput (fun j => raw (.sequence j)) (fun v => Host.le 4 v.sequence.toNat) (fun _ => rfl)
  dsimp only [E,ins,outs] at p amounts scripts sequences allOut
  have inputOk : idx.toNat<tx.inputs.length := by simpa [shape] using ok
  rw [←Auth.sighash_eq]
  simp only [Auth.sighash,make,Auth.natLt_eq,show site.toNat<4294967296 from site.toBitVec.isLt,decide_true,
    guard,if_true,bind,Auth.le_eq,Auth.varBytes_eq,Auth.prevout_eq,Auth.output_eq,List.getElem?_eq_getElem inputOk]
  cases flag : Auth.sigMode t with
  | none => rfl
  | some mode =>
    obtain ⟨any,all,single⟩ := mode
    by_cases has : idx.toNat<(shape tx).outputs.length
    · have access := List.getElem?_eq_getElem (l:=tx.outputs) (show idx.toNat<tx.outputs.length from by simpa [shape] using has)
      cases any <;> cases all <;> cases single <;> cases ann <;>
        simp [has,access,eval_cat,p,amounts,scripts,sequences,allOut,eval_lit,eval_field,eval_append,eval_hash,
          prevOf,spentOf,outOf,valueOf,fields,data,Host.tagged,Host.varBytes,List.append_assoc]
    · have absent : tx.outputs.length≤idx.toNat := by simpa [shape] using has
      have missing := List.getElem?_eq_none (l:=tx.outputs) absent
      cases any <;> cases all <;> cases single <;> cases ann <;>
        simp [has,missing,eval_cat,p,amounts,scripts,sequences,allOut,eval_lit,eval_field,eval_append,eval_hash,
          prevOf,spentOf,valueOf,fields,data,Host.tagged,Host.varBytes,List.append_assoc]

end RegScript.NanoBase.SignatureTemplate

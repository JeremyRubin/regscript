import RegScript.NanoPreimage
import RegScript.NanoTx
import RegScript.NanoHash

namespace RegScript.NanoBase.CompiledSighash
open Preimage (Message Plan)
open Auth (sigMode)

private def cat (parts : List Message) := parts.foldr Plan.append (.literal [])

private theorem denote_cat (parts : List Message) :
    Preimage.denote (cat parts) = parts.flatMap Preimage.denote := by
  induction parts with
  | nil => rfl
  | cons x xs ih => simp [cat, Preimage.denote, ← ih]

private def varField (bs : Bytes) : Message := .append (.literal (Host.compact bs.length)) (.field bs)
private def word (width n : Nat) : Message := .field (Host.le width n)
private def prevout (i : Host.Input) : Message :=
  .append (.field i.txid.toArray.toList) (word 4 i.index.toNat)
private def output (o : Host.Output) : Message := .append (word 8 o.amount.toNat) (varField o.script)

private theorem denote_output (o : Host.Output) : Preimage.denote (output o) = o.serialize := rfl
private theorem denote_prevout (i : Host.Input) : Preimage.denote (prevout i) = i.prevout := rfl
private theorem denote_varField (bs : Bytes) : Preimage.denote (varField bs) = Host.varBytes bs := rfl
private theorem denote_word (w n : Nat) : Preimage.denote (word w n) = Host.le w n := rfl

private def hashGroup (f : α → Message) (items : List α) : Message :=
  .hash (cat (items.map f))

private theorem denote_group (f : α → Message) (items : List α) :
    Preimage.denote (hashGroup f items) = Hash.sha256 (items.flatMap fun x => Preimage.denote (f x)) := by
  simp [hashGroup, Preimage.denote, denote_cat, List.flatMap_map]

/-- The public signing mode selects one of the BIP341 field layouts.
Transaction values, annex and leaf enter that layout as raw bytes.
CompactSize and BIP341 domain separation are compiled constants. -/
def planWithTag (domain : String) (tx : Host.Tx) (idx : UInt32) (leaf : Bytes) (annex : Option Bytes)
    (site : Nat) (t : UInt8) : Option Message := do
  let m ← sigMode t
  guard (Auth.natLt site 4294967296)
  let i ← tx.inputs[idx.toNat]?
  let common := if m.anyone then .literal [] else cat [
    hashGroup prevout tx.inputs, hashGroup (fun i => word 8 i.spent.amount.toNat) tx.inputs,
    hashGroup (fun i => varField i.spent.script) tx.inputs,
    hashGroup (fun i => word 4 i.sequence.toNat) tx.inputs]
  let allOut := if m.allOutputs then hashGroup output tx.outputs else .literal []
  let current := if m.anyone then cat [prevout i, output i.spent, word 4 i.sequence.toNat] else word 4 idx.toNat
  let ann := (annex.map (fun a => Plan.hash (varField a))).getD (.literal [])
  let single ← if m.single then tx.outputs[idx.toNat]?.map (fun o => Plan.hash (output o)) else some (.literal [])
  let tag := Hash.sha256 domain.toUTF8.data.toList
  return cat [.literal tag, .literal tag, .literal [0], .field [t], word 4 tx.version.toNat,
    word 4 tx.lockTime.toNat, common, allOut, .literal [if annex.isSome then 3 else 2],
    current, ann, single, .field leaf, .literal [0], word 4 site]

abbrev plan := planWithTag "TapSighash"

/-- The checked flag dispatch rejects reserved values, missing inputs,
invalid sites and SINGLE without a corresponding output. Every digest
in accepted plans belongs to the same scalar word program. -/
def evaluateWithTag (domain : String) (tx : Host.Tx) (idx : UInt32) (leaf : Bytes) (annex : Option Bytes)
    (site : Nat) (t : UInt8) : Option Bytes :=
  (planWithTag domain tx idx leaf annex site t).map Preimage.compute

abbrev evaluate := evaluateWithTag "TapSighash"

theorem evaluateWithTag_eq (domain : String) : evaluateWithTag domain = Host.sighashWithTag domain Hash.sha256 := by
  funext tx idx leaf annex site t
  rw [← Auth.sighashWithTag_eq]
  simp only [evaluateWithTag, planWithTag, Auth.sighashWithTag, Auth.le_eq, Auth.varBytes_eq, Auth.prevout_eq, Auth.output_eq]
  cases h : sigMode t with
  | none => rfl
  | some m =>
    cases Auth.natLt site 4294967296 <;> simp [guard, failure]
    cases atIdx : tx.inputs[idx.toNat]? with
    | none => rfl
    | some i =>
      cases m with
      | mk any all single =>
        cases any <;> cases all <;> cases single <;> cases annex <;> cases tx.outputs[idx.toNat]? <;>
          simp [Preimage.compute_eq, denote_cat, denote_group, denote_word, denote_varField, denote_output,
            denote_prevout, Preimage.denote, Host.tagged, List.append_assoc]

theorem evaluate_eq : evaluate = Host.sighash Hash.sha256 := evaluateWithTag_eq _

/-- Packed execution reuses the proved byte and word evaluator. Direct
Preimage.compute on an accepted plan always runs the scalar gates. -/
def packed (tx : Host.Tx) (idx : UInt32) (leaf : Bytes) (annex : Option Bytes)
    (site : Nat) (t : UInt8) := Auth.sighash sha256 tx idx leaf annex site t

@[csimp] theorem evaluate_packed : evaluate = packed := by
  funext tx idx leaf annex site t
  rw [evaluate_eq, packed, sha256_eq, Auth.sighash_eq]

end RegScript.NanoBase.CompiledSighash

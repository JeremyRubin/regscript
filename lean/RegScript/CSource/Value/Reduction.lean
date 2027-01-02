import RegScript.CSource.Dispatch.Table
import RegScript.CSource.Value.Parser
import RegScript.Verifier.Source.Value
import RegScript.ReleaseReductionOutput

namespace RegScript.CSource.Reduction
open RestrictedC.Verifier Clang

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

theorem imported :
    (Dispatch.lookup "reduce_bytes").map (fun p => p.tree false) = some (Value.reduceBytes.tree false) := by
  let body := Release.value[10]
  have mem : body ∈ Release.value := List.getElem_mem (by decide)
  have all : body ∈ Release.imports :=
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ mem))
  have found : Dispatch.lookup "reduce_bytes" = some body.program := Dispatch.lookup_import all
  rw [found,Option.map_some,← Clang.sound (Release.value_read _ mem)]
  exact congrArg some Value.reduce_bytes_source

structure Fields where
  vector : Nat
  shift : Nat
  mask : Nat
  modes : Nat
  width : Nat
  bias : Nat

private def read (p : Program) : Option Fields := do
  let .block [_,_,_,_,_,
    .branch (.op "&&" _ (.group (.op "&" _ _ (.num vector _))) _) _ _,
    .declare [⟨"mode",_,some (.convert .integral _
      (.op "&" _ (.group (.op ">>" _ _ (.num shift _))) (.num mask _))),_,_⟩],
    .ret (.convert .truth _ (.op "&&" _ (.op "<" _ _ (.convert .integral _ (.num modes _)))
      (.convert .integral _ (.call _ _ [_,_,_,.convert .integral _
        (.op "+" _ (.group (.op "&" _ _ (.num width _))) (.num bias _)),
        .convert .truth "_Bool" .yes]))))] := p.body | none
  return ⟨vector,shift,mask,modes,width,bias⟩

private def recover : Option Fields := do
  let p ← Dispatch.lookup "reduce_bytes"
  guard ((p.tree false).same (Value.reduceBytes.tree false))
  read Value.reduceBytes

def fields := recover.get (by
  have hit := imported
  unfold recover
  cases found : Dispatch.lookup "reduce_bytes" with
  | none => rw [found] at hit; contradiction
  | some p =>
    rw [found,Option.map_some] at hit
    simp only [Option.bind_eq_bind,Option.bind_some,Option.some.inj hit,(Tree.same_iff _ _).mpr rfl]
    rfl)

def vector (flags : UInt8) : Bool := flags.toNat &&& fields.vector != 0
def mode (flags : UInt8) := (flags.toNat >>> fields.shift) &&& fields.mask
def width (flags : UInt8) := (flags.toNat &&& fields.width) + fields.bias

theorem fields_eq (flags : UInt8) :
    vector flags = decide (128 ≤ flags.toNat) ∧ mode flags = flags.toNat / 8 % 16 ∧
    width flags = flags.toNat % 8 + 1 ∧ fields.modes = 6 := by
  have all : ∀ i : Fin 256, (i.val &&& 128 != 0) = decide (128 ≤ i.val) ∧
      (i.val >>> 3) &&& 15 = i.val / 8 % 16 ∧ (i.val &&& 7) + 1 = i.val % 8 + 1 := by decide +kernel
  have h := all flags.toFin
  exact ⟨h.1,h.2.1,h.2.2,rfl⟩

def output (rhs flags : UInt8) (left right : List UInt8) : Option (List UInt8) := do
  guard (mode flags < fields.modes)
  let op ← ReleaseReduction.decode (mode flags)
  let ys := if vector flags then right else List.replicate left.length rhs
  let total ← ReleaseReduction.reduce op left ys
  WordStore.serialize true total.toUInt32.toUInt64 (width flags).toUInt8

theorem output_eq (rhs flags : UInt8) (left right : List UInt8) :
    output rhs flags left right = ReleaseReduction.output rhs flags left right := by
  rw [← ReleaseReduction.writeResult_eq]
  obtain ⟨v,m,w,n⟩ := fields_eq flags
  unfold output ReleaseReduction.writeResult
  simp only [v,m,w,n,decide_eq_true_eq,← Nat.not_lt,ite_not]
  by_cases ok : flags.toNat / 8 % 16 < 6
  · simp [guard,ok]
  · have bad : ReleaseReduction.decode (flags.toNat / 8 % 16) = none := by
      unfold ReleaseReduction.decode
      split <;> first | rfl | omega
    simp [bad,guard,ok,failure]

end RegScript.CSource.Reduction

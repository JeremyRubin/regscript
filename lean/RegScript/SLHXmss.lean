import RegScript.SLHXmssInstructions

namespace RegScript.SLH
open VM Wire SLH128s

/-- The four instructions after WOTS+ recover the independent XMSS root,
consume its authentication path and select the next tree and leaf. -/
theorem xmss_suffix (ctx : Context) (frame : ExecFrame) (i tree leaf : Nat)
    (pad publicRoot sig node : Bytes) (s t : Machine)
    (layerBound : i < 7) (treeBound : tree < 2^54) (leafBound : leaf < 512)
    (padWidth : pad.length = 64) (sigWidth : sig.length = 7856)
    (state : LayerState pad publicRoot sig (183+i*44+35) tree leaf
      (wotsPk pad node sig i tree leaf (183+i*44)) s)
    (run : execCode {ctx with sha256 := Hash.sha256} (frame.enter i) (layerBody.drop 7) s = some t) :
    LayerState pad publicRoot sig (183+(i+1)*44) (tree/512) (tree%512)
      (xmssRoot pad node sig i tree leaf) t := by
  let c := {ctx with sha256 := Hash.sha256}
  let f := frame.enter i
  let next := [Instr.op 187 0x3a [9,55,9,4], .op 192 0x39 [9,0,55,8]]
  have shape : layerBody.drop 7 = .op 174 0x6b [5,2,0x30,9,0x12,0x24] ::
      .op 181 0x7d [11,10,9,0x6f,13] :: next := rfl
  rw [shape, execCode] at run
  obtain ⟨a, joinRun, run⟩ := Option.bind_eq_some_iff.mp run
  rw [execCode] at run
  obtain ⟨b, pathRun, rest⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨aw, ae⟩ := join_xmss c frame i s a pad tree state.pad padWidth state.tree joinRun
  have addr : a.registers 11 = addressPrefix pad i tree 2 0 := by rw [ae]; rfl
  have na : a.registers 13 = wotsPk pad node sig i tree leaf (183+i*44) := by rw [ae]; exact state.node
  have la : a.registers 10 = bigEndian leaf 4 := by rw [ae]; exact state.leaf
  have stream : a.stream = sig.drop (16*(183+i*44+35)) := by rw [ae]; exact state.stream
  have pr : (a.registers 11).length = 78 := by rw [addr]; simp [addressPrefix, padWidth]
  have nw : (a.registers 13).length = 16 := by rw [na]; exact hash16_length _
  have be := xmss_path ctx f a b sig (183+i*44+35) leaf (by omega) pr la leafBound nw stream pathRun
  have treeEq : b.registers 9 = bigEndian tree 8 := by rw [be, ae]; exact state.tree
  obtain ⟨tw, te⟩ := next_address c f b t tree treeEq treeBound rest
  constructor
  · rw [te, be, ae]; exact state.pad
  · rw [te, be, ae]; exact state.root
  · rw [te]; rfl
  · rw [te]; rfl
  · rw [te, be]
    change pathFrom (a.registers 11) 0 leaf (a.registers 13) (authPath sig (183+i*44+35) 9) = _
    rw [addr, na]
    rfl
  · rw [te, be, ae]; exact state.stack
  · rw [te, be, ae]; exact state.alt
  · rw [te, be]
    change sig.drop (16*(183+i*44+35+9)) = sig.drop (16*(183+(i+1)*44))
    congr 1 <;> omega

end RegScript.SLH

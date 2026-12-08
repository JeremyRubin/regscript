import RegScript.SLHDigits
import RegScript.SLHSlice
import RegScript.SLHInstructions
import RegScript.SLHLayerState
import RegScript.Obligations

namespace RegScript.SLH
open VM Wire Proof SLH128s

/-- Fields carried across one WOTS+ public-key computation. -/
private structure WotsFrame (st : Machine) (pad root : Bytes) (tree leaf : Nat) : Prop where
  padReg : st.registers 2 = pad
  rootReg : st.registers 5 = root
  treeReg : st.registers 9 = bigEndian tree 8
  leafReg : st.registers 10 = bigEndian leaf 4
  alt : st.alt = []

private def endpoint (pre node sig : Bytes) (first i : Nat) : Bytes :=
  wotsEndpoint pre sig first i (wotsDigits node)[i]!

private structure Chains (st : Machine) (pad root node sig : Bytes)
    (layer tree leaf first count : Nat) : Prop extends WotsFrame st pad root tree leaf where
  addrReg : st.registers 11 = addressPrefix pad layer tree 0 leaf ++ [0,0,0]
  digitsReg : st.registers 12 = (wotsDigits node).map UInt8.ofNat
  stream : st.stream = sig.drop (16 * (first + count))
  stack : st.stack = ((List.range count).map (endpoint (addressPrefix pad layer tree 0 leaf)
    node sig first)).reverse

private theorem setup (ctx : Context) (frame : ExecFrame) (s t : Machine)
    (pad root node sig : Bytes) (layer tree leaf first : Nat)
    (hs : WotsFrame s pad root tree leaf) (hn : s.registers 13 = node)
    (ss : s.stack = []) (sw : s.stream = sig.drop (16*first)) (hp : pad.length = 64)
    (hnl : node.length = 16)
    (run : execCode ctx (frame.enter layer) (layerBody.take 5) s = some t) :
    Chains t pad root node sig layer tree leaf first 0 := by
  have vc : codeVC ctx (frame.enter layer) False (layerBody.take 5)
      (fun u => t.registers 2 = u.registers 2 ∧ t.registers 5 = u.registers 5 ∧
        t.registers 9 = u.registers 9 ∧ t.registers 10 = u.registers 10 ∧ t.alt = u.alt ∧
        t.registers 11 = u.registers 11 ∧ t.registers 12 = u.registers 12 ∧
        t.stream = u.stream ∧ t.stack = u.stack) s := by
    rw [codeVC_correct, run]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨r2,r5,r9,r10,sa⟩ := hs
  simp (config := {decide := true}) [layerBody, codeVC, instrVC, base, segments, Machine.source,
    Machine.write, observe_bind, observe_debit, observe_guard,
    observe.eq_2, units, r2,r5,r9,r10,sa,ss,sw,hn,hp,hnl,Nat.sub_sub] at vc
  repeat obtain ⟨_, vc⟩ := vc
  refine ⟨⟨by assumption, by assumption, by assumption, by assumption, by assumption⟩, ?_, ?_, ?_, vc⟩
  · simpa [addressPrefix, List.append_assoc] using (by assumption : t.registers 11 = _)
  · rw [← wots_checksum_bytes node hnl]
    assumption
  · simpa using (by assumption : t.stream = _)

private theorem encoded_digit (node : Bytes) (i : Nat) (hi : i < 35) :
    let ds := (wotsDigits node).map UInt8.ofNat
    bigEndian (field (unsigned ds) (8 * ds.length) (i*8) 8) 1 =
      [UInt8.ofNat (wotsDigits node)[i]!] := by
  let ds := (wotsDigits node).map UInt8.ofNat
  have bound : i < (wotsDigits node).length := by rwa [wotsDigits_length]
  have fits : i + 1 ≤ ds.length := by simp [ds, wotsDigits_length]; omega
  have val := bits_slice ds i 1 fits
  have one : (ds.drop i).take 1 = [UInt8.ofNat (wotsDigits node)[i]!] := by
    simp [ds, List.take_one, bound]
  rw [one] at val
  have same : field (unsigned ds) (8 * ds.length) (i*8) 8 =
      unsigned [UInt8.ofNat (wotsDigits node)[i]!] := by
    simpa [field, bits, Nat.mul_comm 8] using val
  change bigEndian (field (unsigned ds) _ _ _) 1 = _
  rw [same]
  exact bigEndian_unsigned [_]

private theorem bigEndian_lane (i : Nat) (hi : i < 256) :
    bigEndian i 4 = [0, 0, 0, UInt8.ofNat i] := by
  change [UInt8.ofNat (i >>> 24), UInt8.ofNat (i >>> 16), UInt8.ofNat (i >>> 8),
    UInt8.ofNat (i >>> 0)] = _
  simp [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (show i < 2^24 by omega),
    Nat.div_eq_of_lt (show i < 2^16 by omega), Nat.div_eq_of_lt hi]

private theorem chain_step (ctx : Context) (frame : ExecFrame) (s t : Machine)
    (pad root node sig : Bytes) (layer tree leaf first i : Nat)
    (hi : i < 35) (hs : Chains s pad root node sig layer tree leaf first i)
    (run : execCode {ctx with sha256 := Hash.sha256} (frame.enter i) wotsBody s = some t) :
    Chains t pad root node sig layer tree leaf first (i+1) := by
  have vc : codeVC {ctx with sha256 := Hash.sha256} (frame.enter i) False wotsBody
      (fun u => t.registers 2 = u.registers 2 ∧ t.registers 5 = u.registers 5 ∧
        t.registers 9 = u.registers 9 ∧ t.registers 10 = u.registers 10 ∧ t.alt = u.alt ∧
        t.registers 11 = u.registers 11 ∧ t.registers 12 = u.registers 12 ∧
        t.stream = u.stream ∧ t.stack = u.stack) s := by
    rw [codeVC_correct, run]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨⟨r2,r5,r9,r10,sa⟩,addr,ds,sw,ss⟩ := hs
  let d := (wotsDigits node)[i]!
  have bound : i < (wotsDigits node).length := by rwa [wotsDigits_length]
  have hd : d < 16 := by
    apply wotsDigits_lt
    change (wotsDigits node)[i]! ∈ wotsDigits node
    rw [getElem!_pos (wotsDigits node) i bound]
    exact List.getElem_mem ..
  have byteVal : unsigned [UInt8.ofNat d] = d := by
    simp [unsigned, UInt8.toNat_ofNat_of_lt' (show d < 256 by omega)]
  simp [d] at byteVal
  have ed := encoded_digit node i hi
  simp only [List.length_map, wotsDigits_length] at ed
  simp (config := {decide := true}) [wotsBody, codeVC, instrVC, base, segments, Machine.source,
    Machine.write, Machine.read, chain, chainRounds_slh, observe_bind, observe_debit,
    observe_guarded, observe_guard, observe.eq_2, units, r2,r5,r9,r10,sa,addr,ds,sw,ss,
    wotsDigits_length, ed, byteVal, Nat.sub_sub] at vc
  repeat obtain ⟨_, vc⟩ := vc
  refine ⟨⟨by assumption, by assumption, by assumption, by assumption, by assumption⟩,
    by assumption, by assumption,?_, ?_⟩
  · rw [show 16*(first+(i+1)) = 16*(first+i)+16 by omega]
    assumption
  · simpa [List.range_succ, endpoint, wotsEndpoint, element, bigEndian_lane i (by omega),
      List.append_assoc] using vc

private theorem chain_loop (ctx : Context) (frame : ExecFrame) (s t : Machine)
    (pad root node sig : Bytes) (layer tree leaf first : Nat)
    (hs : Chains s pad root node sig layer tree leaf first 0)
    (run : execInstr {ctx with sha256 := Hash.sha256} frame (.loop 35 15 wotsBody) s = some t) :
    Chains t pad root node sig layer tree leaf first 35 := by
  simp only [execInstr, bind, Option.bind_eq_some_iff, repeatBody] at run
  obtain ⟨paid, debit, _, _, start, ready, steps⟩ := run
  simp only [Machine.debit] at debit ready
  split at debit <;> cases debit
  split at ready <;> cases ready
  let iter := fun (st : Machine) (i : Nat) =>
    execCode {ctx with sha256 := Hash.sha256} (frame.enter i) wotsBody st
  have fold (n : Nat) (hn : n ≤ 35) (out : Machine)
      (he : (List.range n).foldlM iter {s with work := s.work-1-units 15} = some out) :
      Chains out pad root node sig layer tree leaf first n := by
    induction n generalizing out with
    | zero =>
      cases he
      exact ⟨⟨hs.padReg, hs.rootReg, hs.treeReg, hs.leafReg, hs.alt⟩,
        hs.addrReg, hs.digitsReg, hs.stream, hs.stack⟩
    | succ n ih =>
      simp only [List.range_succ, List.foldlM_append, List.foldlM_cons, List.foldlM_nil, bind,
        Option.bind_eq_some_iff] at he
      obtain ⟨mid, head, last⟩ := he
      exact chain_step ctx frame mid out pad root node sig layer tree leaf first n (by omega) (ih (by omega) _ head)
        (by simpa [iter] using last)
  exact fold 35 (by decide) t steps

/-- Reverse the CHAIN push order to recover the FIPS 205 order for the
35 public-key blocks inside the compression hash. -/
private theorem compress (ctx : Context) (frame : ExecFrame) (s t : Machine)
    (pad root node sig : Bytes) (layer tree leaf first : Nat)
    (hs : Chains s pad root node sig layer tree leaf first 35)
    (run : execCode {ctx with sha256 := Hash.sha256} (frame.enter layer)
      [.op 164 0x1d [16,7,2,0x30,9,0x11,10,0x28,0xa2]] s = some t) :
    LayerState pad root sig (first+35) tree leaf (wotsPk pad node sig layer tree leaf first) t := by
  have vc : codeVC {ctx with sha256 := Hash.sha256} (frame.enter layer) False
      [.op 164 0x1d [16,7,2,0x30,9,0x11,10,0x28,0xa2]]
      (fun u => t.registers 2 = u.registers 2 ∧ t.registers 5 = u.registers 5 ∧
        t.registers 9 = u.registers 9 ∧ t.registers 10 = u.registers 10 ∧
        t.registers 13 = u.registers 13 ∧ t.stack = u.stack ∧ t.alt = u.alt ∧
        t.stream = u.stream) s := by
    rw [codeVC_correct, run]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨⟨r2,r5,r9,r10,sa⟩,_,_,sw,ss⟩ := hs
  have len : s.stack.length = 35 := by simp [ss]
  have take : s.stack.take 35 = s.stack := List.take_of_length_le (by omega)
  have drop : s.stack.drop 35 = [] := List.drop_eq_nil_of_le (by omega)
  simp (config := {decide := true}) [codeVC, instrVC, base, segments, Machine.source,
    Machine.write, observe_bind, observe_debit, observe_guard, observe.eq_2, hashN, units,
    len,take,drop,r2,r5,r9,r10,sa,sw] at vc
  repeat obtain ⟨_, vc⟩ := vc
  rename_i hashed _ _
  constructor <;> first | assumption | skip
  change t.registers 13 = hash16 (addressPrefix pad layer tree 1 leaf ++ List.replicate 8 0 ++
    ((List.range 35).map (endpoint (addressPrefix pad layer tree 0 leaf) node sig first)).flatten)
  simpa [hash16, ss, addressPrefix, List.append_assoc] using hashed

/-- Every completed WOTS+ prefix computes the public key from the
35 signature elements on the stream and the 16-byte message in r13. -/
theorem wots_prefix (ctx : Context) : WotsPrefix ctx := by
  intro frame layer tree leaf pad root sig node s t _ _ _ hp _ hn hs run
  let iter := frame.enter layer
  let ctx' := {ctx with sha256 := Hash.sha256}
  have split : layerBody.take 7 = layerBody.take 5 ++ [.loop 35 15 wotsBody,
      .op 164 0x1d [16,7,2,0x30,9,0x11,10,0x28,0xa2]] := rfl
  rw [split, execCode_append] at run
  simp only [Option.bind_eq_some_iff] at run
  obtain ⟨a, beginRun, run⟩ := run
  change (execInstr ctx' iter (.loop 35 15 wotsBody) a).bind
    (execCode ctx' iter [.op 164 0x1d [16,7,2,0x30,9,0x11,10,0x28,0xa2]]) = some t at run
  obtain ⟨b, loopRun, endRun⟩ := Option.bind_eq_some_iff.mp run
  have start := setup ctx' frame s a pad root node sig layer tree leaf (183+layer*44)
    ⟨hs.pad,hs.root,hs.tree,hs.leaf,hs.alt⟩ hs.node hs.stack hs.stream hp hn beginRun
  have chains := chain_loop ctx iter a b pad root node sig layer tree leaf _ start loopRun
  exact compress ctx frame b t pad root node sig layer tree leaf _ chains endRun

end RegScript.SLH

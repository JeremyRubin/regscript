import RegScript.Nano.Mounted.PathWork
import RegScript.Nano.Path.Choice

set_option maxRecDepth 8192
set_option maxHeartbeats 900000
namespace RegScript.NanoBase.MountedTrace
open OperandFrame CandidateProbe PresentedExecution ControlBranch TapeRefinement WalkHashOps
private abbrev cs := RawSpend.cells

private theorem takeAt (stream : Bytes) (pos n : Nat) (st : ReleaseMachine.State)
    (suffix : st.stream=stream.drop pos) (inside : pos≤stream.length) :
    ReleaseMachine.takeStream n st=if pos+n≤stream.length then
      some ((stream.drop pos).take n,{st with stream:=stream.drop (pos+n)}) else none := by
  simp only [ReleaseMachine.takeStream,Wire.span,suffix,List.length_take,List.length_drop,List.drop_drop]
  by_cases fits : pos+n≤stream.length
  · simp [fits,Nat.min_eq_left (show n≤stream.length-pos by omega)]
  · simp [fits,Nat.min_eq_right (show stream.length-pos≤n by omega),show stream.length-pos≠n by omega]

theorem pathNode_eq (i : Input s extra) (regions : BorrowedRegions i) (refs os) (f : Frame (M s extra))
    (st : ReleaseMachine.State) (old : holds i refs os f st) (host : ReleaseMachine.Host) (sha : host.context.sha256=Hash.sha256)
    (e : ReleaseHost.Envelope) (auth : PresentedFrame.observe s ((PresentedAdmission.authenticated s).get i.admission)=some e)
    (wire : e.stream=i.stream) (limit : i.stream.length<2^64)
    (dst : Nat) (mode packed sel : UInt8) (pre idx : Bytes) (empty : st.code=[])
    (placed : Positioned (ports s extra) o pc len os f)
    (preFit : pre.length≤520) (small : idx.length≤8) (fits : VM.unsigned idx<256^(1+packed.toNat/32))
    (pref : Prefix (hashArea s extra) f pre) (index : valueOf ((data (hashArea s extra)).inside indexRow) f=idx) :
    let p := PresentedExecution.ports s cs extra
    Option.Rel (holds i refs os) (eval (pathNode p (hashArea s extra) (by decide) (hashCharge s extra)
      sel.toNat dst pre.length idx.length (1+packed.toNat/32) (1+packed.toNat%32) (mode.toNat%128) (mode.toNat/128)) f)
      (pathInput host os dst mode packed sel pre idx st) := by
  intro p
  let w := hashArea s extra
  let row := (data w).inside node
  let aw := 1+packed.toNat/32
  let n := 1+packed.toNat%32
  let d := mode.toNat%128
  let leaf := mode.toNat/128
  let pos := streamAt s extra f
  let end_ := fun (v : Bytes) (k : Nat) (t : ReleaseMachine.State) =>
    pathResult host dst pre aw n (VM.unsigned idx) d leaf v ((i.stream.drop k).take (d*n))
      {t with stream:=i.stream.drop (k+d*n)}
  let work := fun k => pathWork s extra dst pre.length idx.length aw n d leaf k
  have size : p.length=i.stream.length := i.streamSize.symm
  have inside : pos≤i.stream.length := old.1.atStream
  have suffix : st.stream=i.stream.drop pos := old.1.stream
  have aw8 : aw≤8 := by dsimp [aw];have := packed.toNat_lt;omega
  have n32 : n≤32 := by dsimp [n];omega
  have d127 : d≤127 := by dsimp [d];omega
  have leaf1 : leaf≤1 := by dsimp [leaf];have := mode.toNat_lt;omega
  have cap : pre.length+2*aw+2*n≤1024 := by omega
  have walk (g : Frame (M s extra)) (t : ReleaseMachine.State) (v : Bytes) (k : Nat) (held : holds i refs os g t)
      (code : t.code=[]) (room : k+d*n≤i.stream.length) (prefix_ : Prefix w g pre)
      (idx_ : valueOf ((data w).inside indexRow) g=idx) (node_ : valueOf row g=v) (length_ : v.length=n) :
      Option.Rel (holds i refs os) (eval (work k) g) (end_ v k t) :=
    pathWalk i regions refs os g t held host sha dst pre idx v aw n d leaf k preFit (by omega) aw8 n32 d127 leaf1
      code limit room (witnessBytes i e auth wire refs os g t held) prefix_ idx_ node_ length_
  rw [pathInput,if_pos ⟨small,fits,cap⟩,pathNode,if_pos cap]
  erw [TapeInvocation.selectWord p.cursor.pin p.length pos _ f rfl (size ▸ inside)]
  by_cases literal : sel=255
  · subst sel
    let v := (i.stream.drop pos).take n
    let k := pos+n
    simp only [UInt8.reduceToNat,if_true]
    rw [takeAt i.stream pos n st suffix inside]
    by_cases enough : k+d*n≤i.stream.length
    · have room : pos+n≤i.stream.length := by omega
      rw [if_pos room,Option.bind_some]
      have length_ : v.length=n := by simp [v,Nat.min_eq_left (show n≤i.stream.length-pos by omega)]
      rw [if_pos length_,takeAt i.stream k (d*n) _ rfl room,if_pos enough,Option.bind_some]
      rw [if_pos (show k+d*n≤p.length from size ▸ enough)]
      let g := row.put f (BankProgram.encodeValue 520 v)
      have sep : before p.source w := hashOutside s extra _ (PresentedWalk.scanned_extension s 64 cs (workspace extra))
      have loaded : run (p.source.load row (LiteralRow.pins p.stream pos n) (List.finRange Width)) f=some g := by
        rw [Layout.load_all p.source row (outside_embedding _ _ _ (outside_embedding w _ _ sep)),
          LiteralRow.pins_eq p.stream (p.source.get f) i.stream (witnessBytes i e auth wire refs os f st old) pos n (by omega) room]
      rw [eval,eval,loaded,Option.bind_some]
      have keep {k} (a : Layout k Data) (apart : before a node) : ((data w).inside a).get g=((data w).inside a).get f :=
        funext fun j => by
          have away : row.localPin (((data w).inside a).pin j)=none := embedding_before (data w) a node apart j
          simp only [g,Layout.get,Layout.put,away]
      have held := hashState i regions refs os f g st old (fun j off => by
        have away : row.localPin j=none := by change ((w.localPin j).bind _).bind _=none;rw [off];rfl
        simp only [g,Layout.put,away])
      have value : valueOf row g=v := by rw [valueOf,Layout.get_put,BankProgram.decode_encode _ _ (by omega) (by omega)]
      exact walk g st v k held empty enough (keepPrefix pref (keep buffer bufferNode))
        ((congrArg (BankProgram.decodeRow 520) (keep indexRow (before_symm _ _ nodeIndex))).trans index) value length_
    · rw [if_neg (show ¬k+d*n≤p.length from size ▸ enough)]
      by_cases room : pos+n≤i.stream.length
      · rw [if_pos room,Option.bind_some,if_pos (show v.length=n by simp [v,Nat.min_eq_left (show n≤i.stream.length-pos by omega)]),
          takeAt i.stream k (d*n) _ rfl room,if_neg enough];exact .none
      · rw [if_neg room];exact .none
  · have numeric : sel.toNat≠255 := fun eq => literal (UInt8.toNat_inj.mp eq)
    simp only [if_neg literal,if_neg numeric,Nat.add_zero]
    let finish_ := fun (v : Bytes) (t : ReleaseMachine.State) =>
      if v.length=n then (ReleaseMachine.takeStream (d*n) t).bind (fun q => pathResult host dst pre aw n (VM.unsigned idx) d leaf v q.1 q.2) else none
    by_cases room : pos+d*n≤i.stream.length
    · rw [if_pos (show pos+d*n≤p.length from size ▸ room)]
      apply selectHash i regions node refs os f st sel old placed _ finish_ (holds i refs os)
      intro g v t got value held _ keep
      have fields := (sourceResult st old.1.fits os.head? sel v t got).2
      have same : t.stream=i.stream.drop pos := (congrArg ReleaseMachine.State.stream fields).trans suffix
      have length_ := (value_length row g).trans (congrArg List.length value)
      dsimp only [finish_]
      erw [cappedWord _ n v.length _ g length_]
      by_cases width : v.length=n
      · rw [if_pos (Nat.le_of_eq width),if_pos width,if_pos width,takeAt i.stream pos (d*n) t same inside,if_pos room,Option.bind_some]
        exact walk g t v pos held ((congrArg ReleaseMachine.State.code fields).trans empty) room (keepPrefix pref (keep buffer bufferNode))
          ((congrArg (BankProgram.decodeRow 520) (keep indexRow (before_symm _ _ nodeIndex))).trans index) value width
      · rw [if_neg width];split <;> first | rw [if_neg width];exact .none | exact .none
    · rw [if_neg (show ¬pos+d*n≤p.length from size ▸ room)]
      cases got : ReleaseMachine.source os.head? sel st with
      | none => exact .none
      | some q =>
        obtain ⟨v,t⟩ := q
        have fields := (sourceResult st old.1.fits os.head? sel v t got).2
        simp only [Option.bind_some]
        split
        · rw [takeAt i.stream pos (d*n) t ((congrArg ReleaseMachine.State.stream fields).trans suffix) inside,if_neg room];exact .none
        · exact .none

end RegScript.NanoBase.MountedTrace

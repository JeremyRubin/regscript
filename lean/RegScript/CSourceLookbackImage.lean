import RegScript.CSourceLookbackAdmission

namespace RegScript.CSource.Lookback

open LZ4Block (Bytes)
open LZ4Block.Incremental

private def RawFrameLengths (width : Nat) : Nat → List FrameRecord → Prop
  | _, [] => True
  | left, frame :: rest =>
    (frame.raw = true → frame.payload.length = min width left) ∧ RawFrameLengths width (left - width) rest

private theorem records_raw_lengths (width length count pos : Nat) (input : Bytes)
    (frames : List FrameRecord) (indexed : records width length count pos input = some frames) :
    RawFrameLengths width length frames := by
  induction count generalizing length pos input frames with
  | zero => cases input <;> simp [records] at indexed <;> simp_all [RawFrameLengths]
  | succ count ih =>
    match input with
    | a :: b :: c :: d :: tail =>
      simp only [records] at indexed
      split at indexed
      · contradiction
      · rename_i good
        simp only [Bind.bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at indexed
        obtain ⟨rest, later, rfl⟩ := indexed
        refine ⟨?_, ih _ _ _ _ later⟩
        intro raw
        simp only [List.length_take]
        have fits := not_or.mp good
        rw [Nat.min_eq_left (Nat.le_of_not_gt (not_or.mp fits.2).1)]
        apply Classical.byContradiction
        intro wrong
        exact (not_or.mp fits.2).2 ⟨raw, wrong⟩
    | [] | [_] | [_, _] | [_, _, _] => simp [records] at indexed

private theorem indexed_raw_lengths (wire : Bytes) (length shift capacity work remaining : Nat)
    (frames : List FrameRecord) (geometry : envelopeGeometry wire = some (length, shift))
    (indexed : index wire capacity work = some (frames, remaining)) :
    RawFrameLengths (2^shift) length frames := by
  match wire with
  | a :: b :: c :: d :: s :: tail =>
    simp only [envelopeGeometry, Option.some.injEq, Prod.mk.injEq] at geometry
    obtain ⟨rfl, rfl⟩ := geometry
    simp only [index] at indexed
    split at indexed
    · contradiction
    · split at indexed
      · contradiction
      · rw [meteredRecords_eq] at indexed
        split at indexed
        · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at indexed
          obtain ⟨seen, parsed, rfl, _⟩ := indexed
          exact records_raw_lengths _ _ _ _ _ _ parsed
        · contradiction
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] => simp [envelopeGeometry] at geometry

/-- Prove a fixed image of the frame at the original budget. Its
certificate determines the resulting bytes and the sequence charge for
any later successful refill. -/
noncomputable def frameCertificate (wire : Bytes) (size budget : Nat) : Option State :=
  Classical.choose (pulls size size (start wire size budget) (start_valid ..))

theorem frame_certificate (wire : Bytes) (size budget : Nat) :
    Pulls size (start wire size budget) (frameCertificate wire size budget) :=
  Classical.choose_spec (pulls size size (start wire size budget) (start_valid ..))

structure FrameImage where
  bytes : Bytes
  tariff : Option FrameTariff

/-- An unavailable frame contributes a region of the declared size to
the abstract address space. Its missing tariff rejects the first load,
so a reader can return bytes only from a certified region. -/
noncomputable def frameImage (f : FrameRecord) (size budget : Nat) : FrameImage :=
  if f.raw then ⟨f.payload, some .raw⟩
  else
    match frameCertificate f.payload size budget with
    | none => ⟨List.replicate size 0, none⟩
    | some final => ⟨final.history.reverse,
      some (.compressed f.payload.length size (budget - final.fuel))⟩

theorem frame_image_length (f : FrameRecord) (size budget : Nat) (nonempty : 0 < size)
    (raw : f.raw = true → f.payload.length = size) : (frameImage f size budget).bytes.length = size := by
  unfold frameImage
  split
  · exact raw ‹_›
  · have cert := frame_certificate f.payload size budget
    cases decoded : frameCertificate f.payload size budget with
    | none => simp
    | some final =>
      rw [decoded] at cert
      have done := cert.full_done nonempty
      obtain ⟨valid, _, _, _⟩ := cert.bounds rfl (start_valid ..) (by simp [start])
      have count := valid.1
      have room : final.room = 0 := by simpa only [done] using valid.2
      simp only [List.length_reverse]
      omega

/-- Once the byte debit succeeds, a physical compressed miss realizes
its image exactly when the remaining allowance covers the sequence
count. It rejects when the original-budget certificate was unavailable. -/
theorem compressed_image_refill (wire : Bytes) (capacity work remaining : Nat)
    (fs : List FrameRecord) (admittedWire : wire.length ≤ 4000000)
    (indexed : index wire capacity work = some (fs, remaining))
    (f : FrameRecord) (member : f ∈ fs) (compressed : f.raw = false) (shift : Nat)
    (lo : 14 ≤ shift) (hi : shift ≤ 16) (size : UInt32)
    (positive : 0 < size.toNat) (bounded : size.toNat ≤ 2^shift)
    (w : Charge.Work) (budget : w.spent.toNat + w.remaining.toNat < 2^32)
    (remainingBound : w.remaining.toNat ≤ work)
    (byteFunded : refillByteWork f.payload.length size.toNat ≤ w.remaining.toNat)
    (memory : LZ4.Ring.Memory) :
    let image := frameImage f size.toNat work
    ∃ byteMeter out,
      Charge.debit (refillByteWork f.payload.length size.toNat) w = some (true, byteMeter) ∧
      LZ4.Calls (2^shift) size.toNat (start f.payload size.toNat byteMeter.remaining.toNat) memory out ∧
      (out.isSome = true ↔ ∃ t, image.tariff = some t ∧ t.work ≤ w.remaining.toNat) ∧
      ∀ result final, out = some (result, final) →
        result.history.reverse = image.bytes ∧ ∃ sequences,
          image.tariff = some (.compressed f.payload.length size.toNat sequences) ∧
          let work := refillByteWork f.payload.length size.toNat + sequences
          Charge.debit sequences byteMeter =
            some (true, ⟨w.spent + work.toUInt32, w.remaining - work.toUInt32⟩) := by
  dsimp only
  have cert := frame_certificate f.payload size.toNat work
  cases decoded : frameCertificate f.payload size.toNat work with
  | none =>
    rw [decoded] at cert
    obtain ⟨bytes, paid, calls⟩ := invalid_refill wire capacity work remaining fs admittedWire indexed
      f member shift lo hi size positive bounded cert w budget remainingBound byteFunded memory
    refine ⟨bytes, none, paid, calls, ?_, ?_⟩
    · simp [frameImage, compressed, decoded]
    · intros; contradiction
  | some finished =>
    rw [decoded] at cert
    obtain ⟨bytes, result, paid, calls, available, checked⟩ :=
      certified_refill wire capacity work remaining fs admittedWire indexed f member shift lo hi size
        positive bounded work finished cert w budget byteFunded memory
    simp only [frameImage, compressed, Bool.false_eq_true, if_false, decoded]
    refine ⟨bytes, result, paid, calls, by simpa using available, ?_⟩
    intro value mem returned
    obtain ⟨same, charge⟩ := checked value mem returned
    exact ⟨congrArg List.reverse same, work - finished.fuel, rfl, charge⟩

noncomputable def images (width budget : Nat) : Nat → List FrameRecord → List FrameImage
  | _, [] => []
  | left, f :: rest => frameImage f (min width left) budget :: images width budget (left - width) rest

inductive ImageShape (width : Nat) : Nat → List FrameImage → Prop where
  | empty : ImageShape width 0 []
  | more {remaining f fs} (nonempty : 0 < remaining) (size : f.bytes.length = min width remaining)
      (rest : ImageShape width (remaining - width) fs) : ImageShape width remaining (f :: fs)

private theorem frameCount_tail (length width : Nat) (positive : 0 < width) (more : 0 < length) :
    frameCount length width = frameCount (length - width) width + 1 := by
  unfold frameCount
  rw [show length + width - 1 = (length - 1) + width by omega, Nat.add_div_right _ positive]
  have relevant : (length - 1) / width = (length - width + width - 1) / width := by
    by_cases full : width ≤ length
    · rw [show length - width + width - 1 = length - 1 by omega]
    · rw [Nat.div_eq_of_lt (show length - 1 < width by omega),
        Nat.div_eq_of_lt (show length - width + width - 1 < width by omega)]
  rw [relevant]

private theorem images_shape (width length budget : Nat) (frames : List FrameRecord)
    (positive : 0 < width) (count : frames.length = frameCount length width)
    (raw : RawFrameLengths width length frames) : ImageShape width length (images width budget length frames) := by
  induction frames generalizing length with
  | nil =>
    have empty : length = 0 := by
      by_cases zl : length = 0
      · exact zl
      · have first := (frameCount_has length width 0 positive).2 (by omega)
        simp at count
        omega
    subst length
    exact .empty
  | cons f rest ih =>
    have first : 0 < frameCount length width := by simp at count; omega
    have nonempty : 0 < length := by
      simpa only [Nat.zero_mul] using (frameCount_has length width 0 positive).1 first
    have later : rest.length = frameCount (length - width) width := by
      simp only [List.length_cons, frameCount_tail length width positive nonempty] at count
      omega
    refine .more nonempty ?_ (ih _ later raw.2)
    exact frame_image_length f _ budget (by omega) raw.1

def imageProgram (frames : List FrameImage) : Bytes := (frames.map FrameImage.bytes).flatten

def imageTariff (frames : List FrameImage) (i : Nat) : Option FrameTariff :=
  frames[i]?.bind (·.tariff)

theorem ImageShape.length {width length : Nat} {frames : List FrameImage}
    (shape : ImageShape width length frames) : (imageProgram frames).length = length := by
  induction shape with
  | empty => rfl
  | @more remaining f fs nonempty size rest ih =>
    simp only [imageProgram, List.map_cons, List.flatten_cons, List.length_append,
      size, show (fs.map FrameImage.bytes).flatten.length = remaining - width from ih]
    omega

theorem ImageShape.view {width length : Nat} {frames : List FrameImage}
    (shape : ImageShape width length frames) (index : Nat) :
    frameView (imageProgram frames) width index = (frames[index]?.map FrameImage.bytes).getD [] := by
  induction shape generalizing index with
  | empty => simp [frameView, imageProgram]
  | @more remaining f fs nonempty size rest ih =>
    have assembled : imageProgram (f :: fs) = f.bytes ++ imageProgram fs := rfl
    rw [assembled]
    by_cases full : width ≤ remaining
    · have firstSize : f.bytes.length = width := by simp [size, full]
      cases index with
      | zero => simp [frameView, ← firstSize]
      | succ index =>
        have beyond : f.bytes.length ≤ width * (index + 1) := by
          rw [firstSize, Nat.mul_succ]
          omega
        simp only [frameView, List.getElem?_cons_succ]
        rw [List.drop_append, List.drop_eq_nil_of_le beyond, List.nil_append,
          firstSize, Nat.mul_succ, Nat.add_sub_cancel]
        exact ih index
    · have lastSize : f.bytes.length = remaining := by simp [size, Nat.min_eq_right (by omega : remaining ≤ width)]
      have noTail : fs = [] := by
        have noneLeft : remaining - width = 0 := by omega
        rw [noneLeft] at rest
        cases rest with
        | empty => rfl
        | more positive => omega
      subst fs
      cases index with
      | zero =>
        simp [frameView, imageProgram, List.take_of_length_le (by omega : f.bytes.length ≤ width)]
      | succ index =>
        simp only [frameView, imageProgram, List.map_nil, List.flatten_nil, List.append_nil,
          List.getElem?_cons_succ, List.getElem?_nil, Option.map_none, Option.getD_none]
        rw [List.drop_eq_nil_of_le]
        · exact List.take_nil
        · rw [Nat.mul_succ]
          omega

/-- Assemble one logical decoded program from the admitted index and
its per-frame certificates. Every view used by the operand reader is
the corresponding image, including a short final frame. -/
theorem indexed_images (wire : Bytes) (capacity work length shift remaining : Nat)
    (frames : List FrameRecord) (geometry : envelopeGeometry wire = some (length, shift))
    (indexed : index wire capacity work = some (frames, remaining)) :
    ImageShape (2^shift) length (images (2^shift) work length frames) := by
  obtain ⟨n, s, recorded, _, lo, hi, _, count⟩ := index_geometry wire capacity work frames remaining indexed
  rw [geometry] at recorded
  obtain ⟨sizeEq, shiftEq⟩ := Prod.mk.inj (Option.some.inj recorded)
  subst n; subst s
  have positive : 0 < 2^shift := Nat.pow_pos (by decide)
  exact images_shape _ _ _ _ positive count (indexed_raw_lengths wire length shift capacity work remaining
    frames geometry indexed)

/-- Preflight starts without a resident. It cannot finish its ordered
sweep if an indexed frame is unavailable, even if scanning could stop
before reading that frame's operands. -/
theorem sweep_missing_frame (tariff : Nat → Option FrameTariff) (frames i budget : Nat)
    (inside : i < frames) (missing : tariff i = none) :
    runMeter tariff (frameEvents 0 frames) ⟨none, budget⟩ = none := by
  have sweep : through (loadFrame tariff) frames 0 ⟨none, budget⟩ =
      runMeter tariff (frameEvents 0 frames) ⟨none, budget⟩ := by rw [through_meter, Nat.sub_zero]
  rw [← sweep, through_append (loadFrame tariff) 0 i frames ⟨none, budget⟩ (Nat.zero_le _) (by omega)]
  cases loaded : through (loadFrame tariff) i 0 ⟨none, budget⟩ with
  | none => rfl
  | some first =>
    have miss : first.resident ≠ some i := by
      by_cases empty : i = 0
      · subst i
        cases loaded
        simp
      · have resident := through_resident (tariff := tariff) (cursor := 0)
          (by intro impossible; cases impossible) (Nat.zero_le _) loaded (Nat.pos_of_ne_zero empty)
        rw [resident]
        intro hit
        have same := Option.some.inj hit
        omega
    have failed : loadFrame tariff i first = none := by
      simp [loadFrame, runMeter, meter, eventCost, miss, missing, Option.bind]
    simp only [Bind.bind, Option.bind_some]
    rw [through_append (loadFrame tariff) i (i + 1) frames first (by omega) (by omega),
      through_meter tariff i (i + 1), Nat.add_sub_cancel_left]
    change (loadFrame tariff i first >>= _) = none
    rw [failed]
    rfl

/-- The framed preflight receipt can use the images derived from the
encoded witness itself. A missing image rejects the sweep and a marker
terminates the validation path after its full scan and debit. -/
theorem indexed_image_receipt (input : IndexedInput) (capacity length shift remaining : Nat)
    (frames : List FrameRecord) (bounded : input.payload.length ≤ 4000000) (cleanup : Bool)
    (geometry : envelopeGeometry input.payload = some (length, shift))
    (indexed : index input.payload capacity input.budget = some (frames, remaining))
    (execute : ReadMeter → Option ReadMeter) :
    let width := 2^shift
    let frames' := images width input.budget length frames
    let program := imageProgram frames'
    let tariff := imageTariff frames'
    ∃ flat scanned,
      FlatScan program width (initialScan program) flat ∧
      FramedScan tariff program width (initialScan program) ⟨none, remaining⟩ scanned ∧
      receiptAfterPreflight input.budget cleanup execute
        (finishScan tariff frames.length scanned) =
      receiptAfterPreflight input.budget cleanup execute (do
        let (tag, _) ← flat
        let paid ← runMeter tariff (.vm frames.length :: frameEvents 0 frames.length) ⟨none, input.budget⟩
        pure (tag, paid)) := by
  have assembled := indexed_images input.payload capacity input.budget length shift remaining
    frames geometry indexed
  exact indexed_scan_receipt input _ shift capacity _ frames remaining bounded cleanup
    (by rw [assembled.length]; exact geometry) indexed execute

/-- An admitted marker path accepts exactly when the full frame bill is
funded and workspace cleanup succeeds. No execution callback affects the
receipt, even when the marker occurs before the last indexed frame. -/
theorem indexed_marker_receipt (input : IndexedInput) (capacity length shift remaining : Nat)
    (frames : List FrameRecord) (bounded : input.payload.length ≤ 4000000) (cleanup : Bool)
    (geometry : envelopeGeometry input.payload = some (length, shift))
    (indexed : index input.payload capacity input.budget = some (frames, remaining))
    (execute : ReadMeter → Option ReadMeter) (position : ScanPosition)
    (marker :
      let program := imageProgram (images (2^shift) input.budget length frames)
      FlatScan program (2^shift) (initialScan program) (some (.marker, position))) :
    let frames' := images (2^shift) input.budget length frames
    let program := imageProgram frames'
    let tariff := imageTariff frames'
    ∃ scanned,
      FramedScan tariff program (2^shift) (initialScan program) ⟨none, remaining⟩ scanned ∧
      receiptAfterPreflight input.budget cleanup execute
        (finishScan tariff frames.length scanned) =
      if cleanup then
        match runMeter tariff (.vm frames.length :: frameEvents 0 frames.length) ⟨none, input.budget⟩ with
        | none => ⟨false, 0, 0⟩
        | some paid => ⟨true, input.budget - paid.work, paid.work⟩
      else ⟨false, 0, 0⟩ := by
  obtain ⟨flat, scanned, parsed, sourceRun, receiptEq⟩ :=
    indexed_image_receipt input capacity length shift remaining frames bounded cleanup geometry indexed execute
  refine ⟨scanned, sourceRun, ?_⟩
  rw [receiptEq, parsed.deterministic marker]
  cases cleanup with
  | false => rfl
  | true =>
    let tariff := imageTariff (images (2^shift) input.budget length frames)
    cases runMeter tariff (.vm frames.length :: frameEvents 0 frames.length) ⟨none, input.budget⟩ <;> rfl

end RegScript.CSource.Lookback

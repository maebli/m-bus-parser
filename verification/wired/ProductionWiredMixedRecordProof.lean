import SignedSampleOnWired
import WiredMarkerIteratorProof
import ProductionWiredRecordIteratorProof

open m_bus_parser Aeneas Aeneas.Std Result WP mbus_data wired_mbus_link_layer
open m_bus_application_layer data_record m_bus_core ProductionWiredRoot ProductionRecordIterator
open ProductionSignedRecord

namespace ProductionWiredMixedRecord

structure Group where
  readings : List SignedReading
  padding : List U8
  valid : ∀ byte ∈ padding, ProductionWiredRecordIterator.skippedCode byte

def Group.bytes (group : Group) : List U8 :=
  wireBytes group.readings ++ group.padding ++ [127#u8]

inductive ReadsGroups : DataRecords → List Group → DataRecords → Prop where
  | done (cursor) : ReadsGroups cursor [] cursor
  | step {cursor before after finalState : DataRecords} {group : Group} {rest : List Group} {record : DataRecord}
      (readings : Reads cursor group.readings before)
      (returned : next before = ok (some (.Ok record), after))
      (header : record.data_record_header = ⟨ProductionMarkerRecord.raw 127#u8, ProductionMarkerRecord.info 127#u8⟩)
      (value : record.data = ⟨none, 0#usize⟩) (raw : record.raw_bytes.val = [127#u8])
      (count : after.offset.val = before.offset.val + group.padding.length + 1)
      (data : after.data = before.data) (order : after.msb_first = before.msb_first)
      (remaining : ReadsGroups after rest finalState) : ReadsGroups cursor (group :: rest) finalState

theorem groups_at_offset (groups : List Group) (tail : List U8) (cursor : DataRecords)
    (inside : cursor.offset.val ≤ cursor.data.val.length)
    (source : cursor.data.val.drop cursor.offset.val = groups.flatMap Group.bytes ++ tail) :
    ∃ finalState, ReadsGroups cursor groups finalState ∧ finalState.data = cursor.data ∧
      finalState.msb_first = cursor.msb_first ∧ finalState.offset.val = cursor.offset.val + (groups.flatMap Group.bytes).length ∧
      finalState.offset.val ≤ finalState.data.val.length ∧ finalState.data.val.drop finalState.offset.val = tail := by
  induction groups generalizing cursor with
  | nil => exact ⟨cursor, .done cursor, rfl, rfl, by simp, inside, by simpa using source⟩
  | cons group rest ih =>
    let suffix := rest.flatMap Group.bytes ++ tail
    have input : cursor.data.val.drop cursor.offset.val =
        wireBytes group.readings ++ (group.padding ++ (127#u8 :: suffix)) := by
      simpa [Group.bytes, suffix, List.append_assoc] using source
    obtain ⟨before, readings, sameData, sameOrder, consumed, remaining⟩ :=
      integer_stream group.readings _ cursor input
    have inBounds : before.offset.val ≤ before.data.val.length := by
      have size := congrArg List.length remaining
      simp only [List.length_drop, List.length_append, List.length_cons] at size
      omega
    obtain ⟨offset, advanced, limit, markerBytes, skip⟩ :=
      skip_prefix group.padding _ before inBounds remaining fun b hb => ProductionWiredRecordIterator.skipped (group.valid b hb)
    let start := { before with offset }
    have marker := ProductionMarkerIterator.at_offset start 127#u8 suffix markerBytes (Or.inr (Or.inr rfl))
    cases ran : next start with
    | div => simp [ran] at marker
    | vis _ _ => simp [ran] at marker
    | ret pair =>
      rw [ran, spec_ok] at marker
      obtain ⟨record, after, rfl, value, header, raw, data, order, count⟩ := marker
      have count' : after.offset.val = offset.val + 1 := by simpa [start] using count
      have bytes : after.data.val.drop after.offset.val = suffix := by
        rw [data, count', ← List.drop_drop]
        change (before.data.val.drop offset.val).drop 1 = suffix
        simp [markerBytes]
      have valid : after.offset.val ≤ after.data.val.length := by
        have size := congrArg List.length markerBytes
        simp only [List.length_drop, List.length_cons] at size
        change after.data = before.data at data
        rw [data, count']
        omega
      obtain ⟨finalState, later, lastData, lastOrder, lastCount, lastValid, lastSuffix⟩ := ih after valid bytes
      refine ⟨finalState, .step readings (skip.trans ran) header (by simpa [ProductionMarkerRecord.field] using value)
        (by simpa using raw) (by omega) data order later, lastData.trans (data.trans sameData),
        lastOrder.trans (order.trans sameOrder), ?_, lastValid, lastSuffix⟩
      simp only [List.flatMap_cons, Group.bytes, List.length_append, List.length_cons, List.length_nil]
      omega

theorem prefix_from_wire (wire : Slice U8) (strict : Bool) (control ci : U8) (function : Function) (address : Address)
    (groups : List Group) (lastReadings : List SignedReading) (tail : List U8)
    (link : ProductionWired.predict wire.val = .payload control function address
      (ci :: (groups.flatMap Group.bytes ++ (wireBytes lastReadings ++ tail))))
    (plain : ci = 0x51#u8 ∨ ci = 0x78#u8) :
    ∃ packet records lastGroup lastReading, parse strict wire = ok (.Ok packet) ∧ packet.data_records = some records ∧
      records.offset = 0#usize ∧ records.msb_first = false ∧ ReadsGroups records groups lastGroup ∧
      Reads lastGroup lastReadings lastReading ∧ lastReading.data.val.drop lastReading.offset.val = tail ∧
      lastReading.offset.val ≤ lastReading.data.val.length := by
  obtain ⟨frame, body, _, _, source, parsed⟩ := ProductionWiredClearRecords.from_wire wire strict control ci
    function address _ link plain
  let records : DataRecords := ⟨0#usize, body.drop 1#usize, false⟩
  obtain ⟨lastGroup, groupsRead, data, _, count, _, suffix⟩ :=
    groups_at_offset groups (wireBytes lastReadings ++ tail) records (by simp [records]) (by simpa [records] using source)
  obtain ⟨lastReading, lastRead, same, _, consumed, remaining⟩ := integer_stream lastReadings tail lastGroup suffix
  have inside : lastReading.offset.val ≤ lastReading.data.val.length := by
    have size := congrArg List.length source
    simp only [List.length_append] at size
    rw [same, data]
    change lastReading.offset.val ≤ (body.drop 1#usize).val.length
    change lastGroup.offset.val = 0 + (groups.flatMap Group.bytes).length at count
    omega
  exact ⟨_, records, lastGroup, lastReading, parsed, rfl, rfl, rfl, groupsRead, lastRead, remaining, inside⟩

theorem from_wire (wire : Slice U8) (strict : Bool) (control ci : U8) (function : Function) (address : Address)
    (groups : List Group) (lastReadings : List SignedReading) (padding : List U8)
    (link : ProductionWired.predict wire.val = .payload control function address
      (ci :: (groups.flatMap Group.bytes ++ (wireBytes lastReadings ++ padding))))
    (plain : ci = 0x51#u8 ∨ ci = 0x78#u8)
    (valid : ∀ byte ∈ padding, ProductionWiredRecordIterator.skippedCode byte) :
    ∃ packet records lastGroup lastReading, parse strict wire = ok (.Ok packet) ∧ packet.data_records = some records ∧
      records.offset = 0#usize ∧ records.msb_first = false ∧ ReadsGroups records groups lastGroup ∧
      Reads lastGroup lastReadings lastReading ∧ lastReading.data.val.drop lastReading.offset.val = padding ∧
      next lastReading = ok (none, { lastReading with offset := lastReading.data.len }) := by
  obtain ⟨packet, records, lastGroup, lastReading, parsed, selected, zero, order, groupsRead, lastRead, remaining, inside⟩ :=
    prefix_from_wire wire strict control ci function address groups lastReadings padding link plain
  refine ⟨packet, records, lastGroup, lastReading, parsed, selected, zero, order, groupsRead, lastRead, remaining,
    skip_to_end _ inside ?_⟩
  rw [remaining]
  exact fun b hb => ProductionWiredRecordIterator.skipped (valid b hb)

theorem manufacturer_from_wire (wire : Slice U8) (strict : Bool) (control ci byte : U8)
    (function : Function) (address : Address) (groups : List Group) (lastReadings : List SignedReading)
    (padding payload : List U8)
    (link : ProductionWired.predict wire.val = .payload control function address
      (ci :: (groups.flatMap Group.bytes ++ (wireBytes lastReadings ++ (padding ++ byte :: payload)))))
    (plain : ci = 0x51#u8 ∨ ci = 0x78#u8) (marker : byte = 15#u8 ∨ byte = 31#u8)
    (valid : ∀ pad ∈ padding, ProductionWiredRecordIterator.skippedCode pad) :
    ∃ packet records lastGroup lastReading record after, ∃ vendor : Slice U8,
      parse strict wire = ok (.Ok packet) ∧ packet.data_records = some records ∧
      records.offset = 0#usize ∧ records.msb_first = false ∧ ReadsGroups records groups lastGroup ∧
      Reads lastGroup lastReadings lastReading ∧ next lastReading = ok (some (.Ok record), after) ∧
      record.data_record_header = ⟨ProductionMarkerRecord.raw byte, ProductionMarkerRecord.info byte⟩ ∧
      record.data = ⟨some (.ManufacturerSpecific vendor), vendor.len⟩ ∧ vendor.val = payload ∧
      record.raw_bytes.val = byte :: payload ∧ after.data = lastReading.data ∧ after.msb_first = lastReading.msb_first ∧
      after.offset = after.data.len ∧ next after = ok (none, after) := by
  obtain ⟨packet, records, lastGroup, lastReading, parsed, selected, zero, order, groupsRead, lastRead, remaining, inside⟩ :=
    prefix_from_wire wire strict control ci function address groups lastReadings _ link plain
  obtain ⟨offset, _, _, source, skip⟩ := skip_prefix padding _ lastReading inside remaining
    fun b hb => ProductionWiredRecordIterator.skipped (valid b hb)
  let input := lastReading.data.drop offset
  have inputBytes : input.val = byte :: payload := by simpa [input, Slice.drop, Slice.from_val] using source
  let start := { lastReading with offset }
  have kind : ProductionMarkerRecord.Marker byte := marker.elim Or.inl (Or.inr ∘ Or.inl)
  have short : byte ≠ 127#u8 := by rcases marker with rfl | rfl <;> decide
  have decoded := ProductionMarkerIterator.at_offset start byte payload source kind
  cases ran : next start with
  | div => simp [ran] at decoded
  | vis _ _ => simp [ran] at decoded
  | ret result =>
    rw [ran, spec_ok] at decoded
    obtain ⟨record, after, rfl, value, header, raw, data, byteOrder, count⟩ := decoded
    have endOffset : after.offset = after.data.len := by
      apply UScalar.eq_of_val_eq
      simpa [data, short] using count
    have noBytes : after.data.val.drop after.offset.val = [] := by simp [endOffset]
    have exhausted := skip_to_end after (by simp [endOffset]) (by simp [noBytes])
    refine ⟨packet, records, lastGroup, lastReading, record, after, input.drop 1#usize, parsed, selected, zero, order,
      groupsRead, lastRead, skip.trans ran, header, by simpa [ProductionMarkerRecord.field, short, start, input] using value,
      ?_, ?_, data, byteOrder, endOffset, by simpa [← endOffset] using exhausted⟩
    · simp [Slice.drop, Slice.from_val, inputBytes]
    · simpa [short, start, ← inputBytes, input] using raw

theorem truncated_from_wire (wire : Slice U8) (strict : Bool) (control ci code : U8)
    (function : Function) (address : Address) (groups : List Group) (lastReadings : List SignedReading)
    (padding : List U8) (width : Width) (field : List U8)
    (link : ProductionWired.predict wire.val = .payload control function address
      (ci :: (groups.flatMap Group.bytes ++ (wireBytes lastReadings ++ (padding ++ width.dif :: code :: field)))))
    (plain : ci = 0x51#u8 ∨ ci = 0x78#u8) (valid : ∀ pad ∈ padding, ProductionWiredRecordIterator.skippedCode pad)
    (eligible : Eligible code) (short : field.length < width.size.val) :
    ∃ packet records lastGroup lastReading after, parse strict wire = ok (.Ok packet) ∧ packet.data_records = some records ∧
      records.offset = 0#usize ∧ records.msb_first = false ∧ ReadsGroups records groups lastGroup ∧
      Reads lastGroup lastReadings lastReading ∧ next lastReading = ok (some (.Err .InsufficientData), after) ∧
      after.data = lastReading.data ∧ after.msb_first = lastReading.msb_first ∧
      after.offset = after.data.len ∧ next after = ok (none, after) := by
  obtain ⟨packet, records, lastGroup, lastReading, parsed, selected, zero, order, groupsRead, lastRead, remaining, inside⟩ :=
    prefix_from_wire wire strict control ci function address groups lastReadings _ link plain
  obtain ⟨offset, _, _, source, skip⟩ := skip_prefix padding _ lastReading inside remaining
    fun b hb => ProductionWiredRecordIterator.skipped (valid b hb)
  let start := { lastReading with offset }
  have decoded := truncated_at_offset start width code field source eligible short
  cases ran : next start with
  | div => simp [ran] at decoded
  | vis _ _ => simp [ran] at decoded
  | ret result =>
    rcases result with ⟨item, after⟩
    rw [ran, spec_ok] at decoded
    obtain ⟨rfl, stopped, data, byteOrder⟩ := decoded
    have exhausted := skip_to_end after (by simp [stopped]) (by simp [stopped])
    exact ⟨packet, records, lastGroup, lastReading, after, parsed, selected, zero, order, groupsRead, lastRead,
      skip.trans ran, data, byteOrder, stopped, by simpa [← stopped] using exhausted⟩

#print axioms truncated_from_wire
#print axioms manufacturer_from_wire
#print axioms from_wire

end ProductionWiredMixedRecord

import SignedSampleOnWireless

open Aeneas Aeneas.Std Result m_bus_parser m_bus_application_layer
open ProductionSignedRecord

namespace ProductionTransportSignedSelection

def streamAgrees (selection : Option DataRecords) (bytes : Slice U8) (order encrypted : Bool)
    (readings : List SignedReading) (tail : List U8) : Prop :=
  if encrypted then selection = none
  else
    let first : DataRecords := ⟨0#usize, bytes, order⟩
    selection = some first ∧
      ∃ after, Reads first readings after ∧ after.data = bytes ∧ after.msb_first = order ∧
        after.offset.val = (wireBytes readings).length ∧ after.data.val.drop after.offset.val = tail ∧
        (tail = [] → ProductionRecordIterator.next after = ok (none, after))

theorem stream (selected : Option DataRecords) (bytes : Slice U8) (order encrypted : Bool)
    (readings : List SignedReading) (tail : List U8)
    (selection : selected = if encrypted then none else some ⟨0#usize, bytes, order⟩)
    (source : encrypted = false → bytes.val = wireBytes readings ++ tail) :
    streamAgrees selected bytes order encrypted readings tail := by
  cases encrypted
  · refine ⟨selection, ?_⟩
    exact integer_stream_from_start readings tail bytes order (source rfl)
  · exact selection

end ProductionTransportSignedSelection

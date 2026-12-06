import CompleteLegacyWiredProof

open m_bus_parser Aeneas Aeneas.Std Result WP wired_mbus_link_layer
open m_bus_parser.m_bus_core ProductionWiredChecksum

namespace ProductionCompleteWired

def rejectsAckPrefix : List U8 → Bool
  | first :: _ :: _ => first = 0xE5#u8
  | _ => false

theorem dispatch (data : Slice U8) :
    mbus_data.parse_complete_wired_frame data =
      if rejectsAckPrefix data.val then ok (.Err .WrongLengthIndication)
      else ProductionWired.parse data := by
  unfold mbus_data.parse_complete_wired_frame
  rcases wire : data.val with _ | ⟨first, _ | ⟨second, rest⟩⟩
  · simp [wire, rejectsAckPrefix, ProductionWired.parse]
  · simp [wire, rejectsAckPrefix, ProductionWired.parse]
  · by_cases ack : first = 0xE5#u8
    · subst first
      simp [wire, rejectsAckPrefix, Slice.index_usize]
      split
      · simp
      · rename_i _ unmatched
        exact (unmatched rfl).elim
    · simp [wire, rejectsAckPrefix, Slice.index_usize, ProductionWired.parse, ack]
      split
      · exact (ack rfl).elim
      · simp

theorem complete_ack (data : Slice U8) (wire : data.val = [0xE5#u8])
    (headByte : m_bus_parser.core.slice.Slice.first data = ok data.val.head?) :
    mbus_data.parse_complete_wired_frame data = ok (.Ok (.SingleCharacter 0xE5#u8)) := by
  rw [dispatch]
  have legacy := ProductionWired.prefix_result data (.Ok (.SingleCharacter 0xE5#u8)) headByte
    (by simp [wire, ProductionWired.prefixResult])
  simpa [wire, rejectsAckPrefix] using legacy

theorem multibyte_ack_rejected (data : Slice U8) (second : U8) (tail : List U8)
    (wire : data.val = 0xE5#u8 :: second :: tail) :
    mbus_data.parse_complete_wired_frame data = ok (.Err .WrongLengthIndication) := by
  simp [dispatch, rejectsAckPrefix, wire]

theorem preserves_legacy (data : Slice U8) (ordinary : rejectsAckPrefix data.val = false) :
    mbus_data.parse_complete_wired_frame data = ProductionWired.parse data := by
  simp [dispatch, ordinary]

def predict (bytes : List U8) : ProductionWired.Prediction :=
  if rejectsAckPrefix bytes then .exact (.Err .WrongLengthIndication) else ProductionWired.predict bytes

theorem parse_correct (fold : SliceFold) (data : Slice U8)
    (headByte : m_bus_parser.core.slice.Slice.first data = ok data.val.head?)
    (lastByte : m_bus_parser.core.slice.Slice.last data = ok data.val.getLast?) :
    mbus_data.parse_complete_wired_frame data ⦃ (predict data.val).agrees ⦄ := by
  rw [dispatch]
  cases rejected : rejectsAckPrefix data.val
  · simpa [predict, rejected] using ProductionWired.parse_correct fold data headByte lastByte
  · simp [predict, rejected, ProductionWired.Prediction.agrees, spec_ok]

#print axioms dispatch
#print axioms parse_correct

end ProductionCompleteWired

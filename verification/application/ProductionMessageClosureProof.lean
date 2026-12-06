import ProductionMessageReturnProof
import ProductionWiredMessageTotalProof
import ProductionWiredClockProof
import ProductionFormatPayloadReturnProof

open m_bus_parser Aeneas Aeneas.Std Result WP m_bus_application_layer application_message

namespace ProductionMessageClosure

theorem message_returns : ProductionWiredMessageReturn.MessageReturns := by
  intro body ci tail control _ _ _ routed
  apply ProductionWiredMessageTotal.worker_returns _ body control routed
  intro protocol data selected
  rcases selected with rfl | rfl | rfl
  · exact ⟨_, ProductionWiredClock.payload_value _ data (Or.inl rfl)⟩
  · exact ⟨_, ProductionWiredClock.payload_value _ data (Or.inr rfl)⟩
  · have checked := ProductionWiredFormat.application_payload data
    cases run : ApplicationMessage.proof_message_payload .Format data using Result.cases <;>
      simp_all [ProductionWiredMessageTotal.Returns]

end ProductionMessageClosure

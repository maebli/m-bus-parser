import ApplicationEntryProof
import OmsCiTableProof
import Mathlib.Tactic.FinCases

open Aeneas Aeneas.Std Result WP m_bus_application_layer m_bus_application_layer.m_bus_core

namespace OmsCiEntry

set_option maxHeartbeats 2000000 in
theorem known_iff_recognized (byte : U8) :
    ApplicationEntry.knownControl byte ↔ OmsCiTable.recognized byte = true := by
  obtain ⟨⟨n⟩⟩ := byte
  change Fin 256 at n
  fin_cases n <;> unfold ApplicationEntry.knownControl <;> decide

theorem unknown_of_missing (profile : OmsCiTable.Profile) (byte : U8)
    (missing : byte.val ∈ OmsCiTable.missing profile) : ¬ ApplicationEntry.knownControl byte := by
  intro known
  exact (OmsCiTable.mem_missing profile byte).1 missing |>.2
    ((OmsCiTable.recognized_by_rust byte).2 ((known_iff_recognized byte).1 known))

theorem compatible_missing (profile : OmsCiTable.Profile) (data : Slice U8) (byte : U8) (tail : List U8)
    (wire : data.val = byte :: tail) (missing : byte.val ∈ OmsCiTable.missing profile) :
    ApplicationEntry.parse data = ok (.Err (.InvalidControlInformation byte)) :=
  ApplicationEntry.invalid_control_correct data byte tail wire (unknown_of_missing profile byte missing)

theorem strict_missing (profile : OmsCiTable.Profile) (data : Slice U8) (byte : U8) (tail : List U8)
    (wire : data.val = byte :: tail) (missing : byte.val ∈ OmsCiTable.missing profile) :
    parse_application_layer_strict_afl data = ok (.Err (.InvalidControlInformation byte)) :=
  ApplicationEntry.invalid_control_mode data byte tail true wire (unknown_of_missing profile byte missing)

#print axioms known_iff_recognized
#print axioms compatible_missing
#print axioms strict_missing

end OmsCiEntry

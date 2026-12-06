import sys
from pathlib import Path


def unique_replace(source, old, new):
    if source.count(old) != 1:
        raise ValueError(f"Expected one source anchor: {old}")
    return source.replace(old, new)


def shared_model(source):
    return unique_replace(source, "import ApplicationEntry", "import ProductionAuthEntry")


def controls_proof(source):
    source = shared_model(source)
    start = source.index("private theorem scalarEq")
    end = source.index("private theorem flag", start)
    equality = source[start:end]
    source = source[:start] + source[end:]
    source = unique_replace(source, "def expected (low", equality + TLS_PROOF + "def expected (low")
    source = unique_replace(
        source, "def expected (low high control : BitVec 8) :",
        "def expected (low high control : BitVec 8) (wire : List U8) :",
    )
    source = unique_replace(
        source,
        "if low ≠ 0 ∨ high.getLsbD 0 ∨ high.getLsbD 6 ∨ high.getLsbD 7 then",
        "if (low ≠ 0 ∨ high.getLsbD 0 ∨ high.getLsbD 6 ∨ high.getLsbD 7) ∧ !tls low high wire then",
    )
    source = unique_replace(
        source,
        "theorem parse_correct (low high control : U8) :\n"
        "    AuthenticationControls.parse low high control ⦃ result =>\n"
        "      result = expected low.bv high.bv control.bv ⦄ := by",
        "theorem parse_correct (low high control : U8) (transport : Slice U8) :\n"
        "    AuthenticationControls.parse low high control transport ⦃ result =>\n"
        "      result = expected low.bv high.bv control.bv transport.val ⦄ := by",
    )
    return unique_replace(source, "simp [expected, scalarEq", "simp [tls_exact, expected, scalarEq")


def header_proof(source):
    source = shared_model(source)
    source = unique_replace(source, "import AflControlsProof", "import ProductionAflControlsProof")
    source = unique_replace(
        source, "match AflControlsProof.expected low.bv high.bv control.bv with",
        "match AflControlsProof.expected low.bv high.bv control.bv transport with",
    ).replace(
        "cases AflControlsProof.expected low.bv high.bv control.bv with",
        "cases AflControlsProof.expected low.bv high.bv control.bv transport.val with",
    )
    source = unique_replace(
        source,
        "private theorem controls (low high control : U8) :\n"
        "    AuthenticationControls.parse low high control =\n"
        "      ok (AflControlsProof.expected low.bv high.bv control.bv) :=\n"
        "  exact_result _ _ (AflControlsProof.parse_correct low high control)",
        "private theorem controls (low high control : U8) (transport : Slice U8) :\n"
        "    AuthenticationControls.parse low high control transport =\n"
        "      ok (AflControlsProof.expected low.bv high.bv control.bv transport.val) :=\n"
        "  exact_result _ _ (AflControlsProof.parse_correct low high control transport)",
    )
    length_proof = source[source.index("private theorem length_option_present"):]
    length_proof = length_proof.replace(
        "(low high control : U8) (flags : AuthenticationControls)",
        "(low high control : U8) (transport : List U8) (flags : AuthenticationControls)",
    ).replace(
        "AflControlsProof.expected low.bv high.bv control.bv = .Ok flags",
        "AflControlsProof.expected low.bv high.bv control.bv transport = .Ok flags",
    ).replace(
        "decoded_length_flag _ _ _ _ flag valid",
        "decoded_length_flag _ _ _ _ _ flag valid",
    )
    source = source[:source.index("def mode7LengthFixture")]
    return source + (
        "#print axioms parse_strict_correct\n"
        "#print axioms parse_correct\n"
        "#print axioms parse_strict_relation\n\n"
    ) + length_proof


TLS_PROOF = """def transportMode (wire : List U8) : Bool :=
  match wire with
  | [] => false
  | ci :: _ => match ci with
    | 95#uscalar | 159#uscalar => (wire[12]?).any fun mode => decide (mode.val % 32 = 13)
    | 158#uscalar => (wire[4]?).any fun mode => decide (mode.val % 32 = 13)
    | _ => false

def tls (low high : BitVec 8) (wire : List U8) : Bool :=
  low == 1 && !(high.getLsbD 0 || high.getLsbD 6 || high.getLsbD 7) && transportMode wire

private theorem mode_exact (transport : Slice U8) (index : Usize) :
    AuthenticationControls.tls_mode_at transport index = ok
      ((transport.val[index.val]?).any fun mode => decide (mode.val % 32 = 13)) := by
  by_cases fit : index.val < transport.val.length
  · simp [AuthenticationControls.tls_mode_at, Slice.index_usize, UScalar.lt_equiv, fit,
      UScalar.eq_equiv, lift]
    simp [Nat.and_two_pow_sub_one_eq_mod (n := 5)]
  · simp [AuthenticationControls.tls_mode_at, UScalar.lt_equiv, fit]

private theorem tls_exact (low high : U8) (transport : Slice U8) :
    AuthenticationControls.complete_tls_handshake low high transport = ok (tls low.bv high.bv transport.val) := by
  unfold AuthenticationControls.complete_tls_handshake tls
  rcases wire : transport.val with _ | ⟨ci, rest⟩
  · simp [core.slice.Slice.is_empty, wire, transportMode, lift]
  · simp [core.slice.Slice.is_empty, wire, transportMode, Slice.index_usize, scalarEq, reservedMask,
      mode_exact, lift]
    split_ifs <;> simp_all
    split <;> first | rfl | (split <;> simp_all)

"""


if __name__ == "__main__":
    controls, header, output = map(Path, sys.argv[1:])
    (output / "ProductionAflControlsProof.lean").write_text(controls_proof(controls.read_text()))
    (output / "ProductionAflHeaderProof.lean").write_text(header_proof(header.read_text()))

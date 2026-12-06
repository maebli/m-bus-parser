import Aeneas

open Aeneas Aeneas.Std

namespace FormatAValidationMath

def chunks18 (bytes : List U8) : List (List U8) :=
  if _empty : bytes = [] then [] else
    bytes.take 18 :: chunks18 (bytes.drop 18)
termination_by bytes.length
decreasing_by
  have positive : 0 < bytes.length := List.length_pos_iff.mpr _empty
  simp
  omega

abbrev Checksum := List U8 → BitVec 16

def crcOctets (crc : BitVec 16) : List Nat := [crc.toNat / 256, crc.toNat % 256]

def matchesCrc (checksum : Checksum) (payload crc : List U8) : Prop :=
  crc.map UScalar.val = crcOctets (checksum payload)

def checkBlock (checksum : Checksum) (block : List U8) : Option Unit :=
  if block.length < 2 then none else
    let cutoff := block.length - 2
    if (block.drop cutoff).map UScalar.val = crcOctets (checksum (block.take cutoff)) then some ()
    else none

def checkBlocks (checksum : Checksum) : List (List U8) → Option Unit
  | [] => some ()
  | block :: rest => do
    checkBlock checksum block
    checkBlocks checksum rest

def validateEligible (checksum : Checksum) (bytes : List U8) : Option Unit := do
  checkBlock checksum (bytes.take 12)
  checkBlocks checksum (chunks18 (bytes.drop 12))

def wireSize (length : Nat) : Nat :=
  length + 2 + 2 * ((length - 10 + 15) / 16)

open scoped Classical in
noncomputable def validateCompatible (checksum : Checksum) (bytes : List U8) : Option Unit :=
  if 12 ≤ bytes.length then
    if matchesCrc checksum (bytes.take 10) ((bytes.drop 10).take 2) then
      let declared := bytes[0]!.val + 1
      if 10 ≤ declared ∧ bytes.length = wireSize declared then
        checkBlocks checksum (chunks18 (bytes.drop 12))
      else some ()
    else none
  else none

end FormatAValidationMath

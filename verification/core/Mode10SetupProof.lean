import Mode10OutputProof

open Aeneas Aeneas.Std Result WP m_bus_core m_bus_core.decryption
open m_bus_core.decryption.mode10

namespace Mode10Setup
set_option maxRecDepth 4096
set_option maxHeartbeats 5000000

def derivation (payload : Mode10Payload) (counter identification : Array U8 4#usize) :
    List U8 :=
  [if payload.from_meter then 0#u8 else 16#u8] ++ counter.val ++ identification.val ++
    List.replicate 7 7#u8

def nonce (payload : Mode10Payload) (manufacturer : U16) (medium : U8)
    (counter identification : Array U8 4#usize) : List U8 :=
  (core.num.U16.to_le_bytes manufacturer).val ++ identification.val ++
    [payload.context.version, medium, 0#u8] ++ counter.val.reverse

def associatedData (payload : Mode10Payload) (prepared : ProofMode10) : List U8 :=
  [payload.control_information, payload.context.access_number, payload.status] ++
    (core.num.U16.to_le_bytes payload.configuration.raw).val ++
    prepared.authenticated_extension.val ++ prepared.cleartext.val

private theorem four (xs : List U8) (width : xs.length = 4) :
    xs = [xs[0]!, xs[1]!, xs[2]!, xs[3]!] := by
  rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, rest⟩⟩⟩⟩⟩ <;> simp_all

private theorem two (xs : List U8) (width : xs.length = 2) :
    xs = [xs[0]!, xs[1]!] := by
  rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩ <;> simp_all

private theorem append_write (prefixBytes data buffer : List U8)
    (bound : data.length ≤ buffer.length) :
    (prefixBytes ++ buffer).setSlice! prefixBytes.length data =
      prefixBytes ++ data ++ buffer.drop data.length := by
  simp [List.setSlice!, Nat.min_eq_left bound, List.drop_append]

theorem set_contiguous (x y z buffer : List U8)
    (bound : x.length + y.length + z.length ≤ buffer.length) :
    (((buffer.setSlice! 0 x).setSlice! x.length y).setSlice! (x.length + y.length) z).take
      (x.length + y.length + z.length) = x ++ y ++ z := by
  have xFits : x.length ≤ buffer.length := by omega
  have yFits : y.length ≤ (buffer.drop x.length).length := by simp; omega
  have zFits : z.length ≤ ((buffer.drop x.length).drop y.length).length := by simp; omega
  rw [show buffer.setSlice! 0 x = x ++ buffer.drop x.length by
    simp [List.setSlice!, Nat.min_eq_left xFits]]
  rw [append_write x y _ yFits]
  rw [show x.length + y.length = (x ++ y).length by simp, append_write (x ++ y) z _ zFits]
  rw [show (x ++ y).length + z.length = (x ++ y ++ z).length by simp [Nat.add_assoc]]
  exact List.take_left
    (l₁ := x ++ y ++ z)
    (l₂ := List.drop z.length (List.drop y.length (List.drop x.length buffer)))

private theorem eight (xs : List U8) (width : xs.length = 8) :
    xs = [xs[0]!, xs[1]!, xs[2]!, xs[3]!, xs[4]!, xs[5]!, xs[6]!, xs[7]!] := by
  rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f, _ |
    ⟨g, _ | ⟨h, _ | ⟨i, rest⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp_all

private theorem getSlice (xs : Slice U8) (i : Usize) (bound : i.val < xs.val.length) :
    xs.index_usize i = ok (xs.val[i.val]!) := by
  simp [Slice.index_usize, Slice.getElem?_Usize_eq, List.getElem?_eq_getElem bound,
    getElem!_pos xs.val i.val bound]

private theorem getArray {n : Usize} (xs : Array U8 n) (i : Usize) (h : i.val < n.val) :
    Array.index_usize xs i = ok (xs.val[i.val]!) := by
  have bound : i.val < xs.val.length := by simpa using h
  simp [Array.index_usize, Array.getElem?_Usize_eq, List.getElem?_eq_getElem bound,
    getElem!_pos xs.val i.val bound]

set_option linter.unusedSimpArgs false in
theorem exact (payload : Mode10Payload) (prepared : ProofMode10)
    (identification : Array U8 4#usize) (key : Slice U8)
    (manufacturer : U16) (medium : U8)
    (manufacturer_eq : ManufacturerCode.to_id payload.context.manufacturer = ok manufacturer)
    (medium_eq : U8.Insts.CoreConvertFromDeviceType.from payload.context.device_type = ok medium)
    (extensionWidth : prepared.authenticated_extension.val.length = prepared.extension_len.val)
    (aadWidth : (associatedData payload prepared).length ≤ 263)
    (cmac_total : ∀ block, ∃ result, proof_cmac key block = ok result) :
    ∃ block : Array U8 16#usize, block.val = derivation payload prepared.counter identification ∧
      (Mode10Payload.proof_setup payload prepared identification key ⦃ result =>
        match result with
        | .Err error =>
          proof_cmac key block = ok (.Err error) ∨
            (error = .InvalidDataLength ∧ prepared.tag.val.length ≠ 8)
        | .Ok config =>
          proof_cmac key block = ok (.Ok config.session_key) ∧
          config.nonce.val = nonce payload manufacturer medium prepared.counter identification ∧
          config.associated_data_len.val = (associatedData payload prepared).length ∧
          config.associated_data.val.take config.associated_data_len.val = associatedData payload prepared ∧
          config.tag.val = prepared.tag.val ⦄) := by
  have aad_length : (associatedData payload prepared).length = 5 + prepared.extension_len.val + prepared.cleartext.val.length := by
    simp [associatedData, ← extensionWidth]; omega
  let block := Array.make 16#usize (derivation payload prepared.counter identification) (by simp [derivation])
  refine ⟨block, by simp [block, derivation], ?_⟩
  unfold Mode10Payload.proof_setup
  split <;> rename_i direction <;>
    simp (disch := decide) only [getArray, bind_ok]
  all_goals
    conv in (proof_cmac key _) =>
      congr
      · skip
      · tactic =>
          change _ = block
          apply Aeneas.Std.Array.ext
          simp only [block, Array.make_val, derivation, direction, ite_true, ite_false]
          conv_rhs =>
            rw [four prepared.counter.val (by simp), four identification.val (by simp)]
          rfl
    obtain ⟨success, macResult⟩ := cmac_total block
    rw [macResult, bind_ok]
    cases success with
    | Err error => simp [spec_ok, macResult]
    | Ok session =>
      simp (disch := decide) only [manufacturer_eq, bind_ok, lift, getArray,
        core.convert.IntoFrom.into, medium_eq, ConfigurationField.impl.raw]
      generalize bufferDef : Array.repeat 263#usize (0#u8) = initial
      simp [core.array.Array.index_mut, core.slice.index.SliceIndexRangeToUsizeSlice.index_mut,
        core.slice.index.Slice.index_mut, core.ops.index.IndexMutSlice, core.slice.Slice.copy_from_slice, List.slice, Slice.len]
      apply spec_bind (Usize.add_spec (x := 5#usize) (y := prepared.extension_len) (by scalar_tac))
      intro header header_eq
      simp at header_eq
      have first_range : (5#usize).val ≤ header.val ∧ header.val ≤ 263 := by
        simp
        omega
      have extFits : (prepared.authenticated_extension.val.length : Nat) ≤ 263 - 5 := by omega
      have extBound : 5 + prepared.authenticated_extension.val.length ≤ 263 := by omega
      simp [core.slice.index.SliceIndexRangeUsizeSlice.index_mut, List.slice,
        first_range, header_eq, ← extensionWidth, extFits, extBound]
      apply spec_bind (Usize.add_spec (x := header) (y := prepared.cleartext.len) (by scalar_tac))
      intro endOffset end_eq
      have second_range : header.val ≤ endOffset.val ∧ endOffset.val ≤ 263 := by
        simp at end_eq
        omega
      have new_len : endOffset.val = (associatedData payload prepared).length := by
        simp at end_eq
        omega
      have finalFits : prepared.cleartext.val.length ≤ 263 - (5 + prepared.authenticated_extension.val.length) := by omega
      have second_guard : 5 + prepared.authenticated_extension.val.length ≤ endOffset.val ∧ endOffset.val ≤ 263 := by omega
      have finalWidth : endOffset.val - (5 + prepared.authenticated_extension.val.length) = prepared.cleartext.val.length := by
        simp at end_eq
        omega
      simp [second_guard, finalWidth, finalFits, Slice.len]
      split <;> rename_i tag_eq
      · simp (disch := (simp [tag_eq])) only [getSlice, bind_ok, spec_ok, Array.make_val]
        refine ⟨True.intro, ?_, new_len, ?_, ?_⟩
        · unfold nonce
          conv_rhs =>
            rw [two (core.num.U16.to_le_bytes manufacturer).val (by simp),
              four identification.val (by simp), four prepared.counter.val (by simp)]
          simp
        · simp (disch := simp) only [Array.from_slice_val, Slice.from_val, List.length_setSlice!]
          let wire := (core.num.U16.to_le_bytes payload.configuration.raw).val
          let prefixBytes := [payload.control_information, payload.context.access_number,
            payload.status, wire[0]'(by simp [wire]), wire[1]'(by simp [wire])]
          have pref : prefixBytes ++ prepared.authenticated_extension.val ++ prepared.cleartext.val =
              associatedData payload prepared := by
            unfold associatedData
            conv_rhs =>
              rw [two (core.num.U16.to_le_bytes payload.configuration.raw).val (by simp)]
            simp [prefixBytes, wire, getElem!_pos wire 0 (by simp [wire]), getElem!_pos wire 1 (by simp [wire])]
          have fits : prefixBytes.length + prepared.authenticated_extension.val.length +
              prepared.cleartext.val.length ≤ initial.val.length := by
            simp [prefixBytes]
            omega
          rw [← pref] at new_len
          rw [new_len, ← pref]
          simp only [List.length_append]
          exact set_contiguous prefixBytes prepared.authenticated_extension.val
            prepared.cleartext.val initial.val fits
        · simpa using (eight prepared.tag.val tag_eq).symm
      · simp [spec_ok, tag_eq]
theorem open_exact (setup : ProofMode10Cipher) (target : Slice U8)
    (bound : setup.associated_data_len.val ≤ 263) :
    proof_ccm_open setup target =
      proof_aes_ccm_open setup.session_key setup.nonce
        (Slice.from (setup.associated_data.val.take setup.associated_data_len.val) (by have h := setup.associated_data.to_slice.length_ineq; simp at h; simp [h]))
        target setup.tag := by
  simp [proof_ccm_open, core.array.Array.index, core.ops.index.IndexSlice, core.slice.index.SliceIndexRangeToUsizeSlice.index,
    core.slice.index.Slice.index, List.slice, bound]

noncomputable def openExpected (setup : ProofMode10Cipher) (target : Slice U8) :
    Result (Bool × Slice U8) :=
  if setup.associated_data_len.val ≤ 263 then
    proof_aes_ccm_open setup.session_key setup.nonce
      (Slice.from (setup.associated_data.val.take setup.associated_data_len.val) (by
        have h := setup.associated_data.to_slice.length_ineq
        simp at h
        simp [h]))
      target setup.tag
  else fail .panic

theorem opener : proof_ccm_open = openExpected := by
  funext setup target
  by_cases bound : setup.associated_data_len.val ≤ 263
  · rw [open_exact setup target bound]
    simp [openExpected, bound]
  · simp [openExpected, bound, proof_ccm_open, core.array.Array.index,
      core.ops.index.IndexSlice, core.slice.index.SliceIndexRangeToUsizeSlice.index,
      core.slice.index.Slice.index]

theorem public_exact {K : Type} (keys : KeyProvider K) (payload : Mode10Payload)
    (provider : K) (output : Slice U8) :
    payload.decrypt_into keys provider output =
      Mode10Worker.expected keys (Mode10Output.expected Mode10Payload.proof_setup openExpected)
        payload provider output :=
  Mode10Output.public_exact keys _ _ rfl opener payload provider output

#print axioms exact
#print axioms open_exact
#print axioms public_exact

theorem setup_ready (payload : Mode10Payload) (prepared : ProofMode10)
    (identification : Array U8 4#usize) (key : Slice U8)
    (manufacturer : U16) (medium : U8)
    (manufacturer_eq : ManufacturerCode.to_id payload.context.manufacturer = ok manufacturer)
    (medium_eq : U8.Insts.CoreConvertFromDeviceType.from payload.context.device_type = ok medium)
    (accepted : Mode10Preflight.expected payload = ok (.Ok prepared))
    (cmac_total : ∀ block, ∃ result, proof_cmac key block = ok result) :
    ∃ block : Array U8 16#usize, block.val = derivation payload prepared.counter identification ∧
      (Mode10Payload.proof_setup payload prepared identification key ⦃ result =>
        match result with
        | .Err error => proof_cmac key block = ok (.Err error)
        | .Ok cipher =>
          proof_cmac key block = ok (.Ok cipher.session_key) ∧
          cipher.nonce.val = nonce payload manufacturer medium prepared.counter identification ∧
          cipher.associated_data_len.val = (associatedData payload prepared).length ∧
          cipher.associated_data.val.take cipher.associated_data_len.val = associatedData payload prepared ∧
          cipher.tag.val = prepared.tag.val ⦄) := by
  obtain ⟨ext_eq, ext_bound, clear_bound, tag_eq⟩ := Mode10Preflight.setup_bounds payload prepared accepted
  have width : (associatedData payload prepared).length ≤ 263 := by
    simp [associatedData, ext_eq]
    omega
  obtain ⟨block, bytes, setup⟩ :=
    exact payload prepared identification key manufacturer medium manufacturer_eq medium_eq ext_eq width cmac_total
  refine ⟨block, bytes, spec_mono setup ?_⟩
  intro result result_ok
  cases result <;> simpa [tag_eq] using result_ok

theorem public_primitive_call {K : Type} (keys : KeyProvider K) (payload : Mode10Payload)
    (provider : K) (output key : Slice U8) (prepared : ProofMode10)
    (identification : Array U8 4#usize) (manufacturer : U16) (medium : U8)
    (accepted : Mode10Preflight.expected payload = ok (.Ok prepared))
    (packed : decimal_to_bcd payload.context.identification_number = ok identification)
    (lookup : keys.get_key provider payload.context = ok (.Ok key))
    (manufacturer_eq : ManufacturerCode.to_id payload.context.manufacturer = ok manufacturer)
    (medium_eq : U8.Insts.CoreConvertFromDeviceType.from payload.context.device_type = ok medium)
    (cmac_total : ∀ block, ∃ result, proof_cmac key block = ok result) :
    ∃ block : Array U8 16#usize, block.val = derivation payload prepared.counter identification ∧
      ∃ setup,
      Mode10Payload.proof_setup payload prepared identification key = ok setup ∧
      payload.decrypt_into keys provider output =
        Mode10Output.expected (fun _ _ _ _ => ok setup) openExpected payload prepared identification key output ∧
      match setup with
      | .Err error => proof_cmac key block = ok (.Err error)
      | .Ok cipher =>
        proof_cmac key block = ok (.Ok cipher.session_key) ∧
        cipher.nonce.val = nonce payload manufacturer medium prepared.counter identification ∧
        cipher.tag.val = prepared.tag.val ∧
        ∃ aad : Slice U8, aad.val = associatedData payload prepared ∧
          ∀ target, openExpected cipher target =
            proof_aes_ccm_open cipher.session_key cipher.nonce aad target cipher.tag := by
  obtain ⟨block, bytes, ready⟩ :=
    setup_ready payload prepared identification key manufacturer medium manufacturer_eq medium_eq accepted cmac_total
  refine ⟨block, bytes, ?_⟩
  cases result_eq : payload.proof_setup prepared identification key using Result.cases
  · rename_i result
    refine ⟨result, rfl, ?_, ?_⟩
    · rw [public_exact keys payload provider output]
      simp [Mode10Worker.expected, accepted, packed, lookup, Mode10Output.expected, result_eq, bind_ok]
    · rw [result_eq, spec_ok] at ready
      cases result with
      | Err error => exact ready
      | Ok cipher =>
        obtain ⟨derived, nonce_eq, size_eq, aad_eq, tag_eq⟩ := ready
        obtain ⟨ext_eq, ext_bound, clear_bound, _⟩ := Mode10Preflight.setup_bounds payload prepared accepted
        have width : cipher.associated_data_len.val ≤ 263 := by
          rw [size_eq]
          simp [associatedData, ext_eq]
          omega
        let aad := Slice.from (cipher.associated_data.val.take cipher.associated_data_len.val) (by
          have h := cipher.associated_data.to_slice.length_ineq
          simp at h
          simp [h])
        exact ⟨derived, nonce_eq, tag_eq, aad, (by simpa [aad] using aad_eq), fun target => by simp [openExpected, width, aad]⟩
  · simp [result_eq] at ready
  · simp [result_eq] at ready

#print axioms setup_ready
#print axioms public_primitive_call
end Mode10Setup

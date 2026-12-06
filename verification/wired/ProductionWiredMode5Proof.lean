import WiredProductionTplDecryptProof
import WiredShortTplDispatcherProof
import WiredShortTplMode5Proof
import WiredGenericDecryptProof
import WiredAesCbcWorkerProof
import ProductionWiredTransportPayloadProof
import WiredAflModeProof
import WiredRootRecordSelectionConfiguration

open m_bus_parser Aeneas Aeneas.Std Result WP m_bus_application_layer m_bus_core
open m_bus_core.decryption mbus_data wired_mbus_link_layer ProductionWiredRoot

namespace ProductionWiredMode5

abbrev Outcome := ShortTplMode5.Outcome

def hasCiphertext (header : ShortTplHeader) : Bool :=
  decide (header.configuration_field.raw.val % 256 / 16 ≠ 0)

private theorem encrypted (header : ShortTplHeader)
    (mode : header.configuration_field.raw.val / 256 % 32 = 5) :
    header.configuration_field.is_encrypted = ok (hasCiphertext header) := by
  rw [RootRecordSelection.configuration_exact]
  simp [RootRecordSelection.encrypted, hasCiphertext, mode]

private theorem configured (header : ShortTplHeader)
    (mode : header.configuration_field.raw.val / 256 % 32 = 5) :
    header.configuration_field.security_mode = ok .AesCbc128IvNonZero := by
  have spec := Oms501.configurationMode header.configuration_field
  cases actual : header.configuration_field.security_mode with
  | div => simp [actual] at spec
  | vis event resume => simp [actual] at spec
  | ret value =>
    rw [actual, spec_ok] at spec
    exact congrArg ok (spec.2.2.1 mode)

noncomputable def finish {K : Type} (keys : KeyProvider K) (data output : Slice U8)
    (context : KeyContext) (provider : K) (width : Usize) : Result Outcome := do
  if width.val % 16 ≠ 0 ∨ width.val > data.val.length ∨ data.val.length > output.val.length then
    ok (.Err .InvalidDataLength, output)
  else
    let target := ShortTplMode5.slicePrefix output data.val.length
    let input := EncryptedPayload.mk (ShortTplMode5.slicePrefix data width.val) context
    let returned ← ProductionDecrypt.expected keys provider EncryptedPayload._derive_iv
      (AesCbcWorker.expected proof_aes_cbc_blocks) input (ShortTplMode5.slicePrefix target width.val)
    ok (ShortTplMode5.callbackResult data target width returned output)

noncomputable def expected {K : Type} (keys : KeyProvider K) (header : ShortTplHeader)
    (data : Slice U8) (context : KeyContext) (provider : K) (output : Slice U8) : Result Outcome := do
  let lower ← header.configuration_field.mode_specific_lower
  let blocks ← lower >>> 4#i32
  let width ← if blocks = 15#u8 then ok data.len
    else core.convert.num.FromUsizeU8.from blocks * 16#usize
  finish keys data output context provider width

theorem worker {K : Type} (keys : KeyProvider K) (header : ShortTplHeader)
    (data : Slice U8) (context : KeyContext) (provider : K) (output : Slice U8)
    (mode : context.security_mode = .AesCbc128IvNonZero) :
    header.decrypt_payload keys data context none provider output = expected keys header data context provider output := by
  rw [ShortTplDispatcher.exact keys _ _ rfl rfl]
  simp only [ShortTplDispatcher.expected, mode, ShortTplMode5.exact]
  unfold ShortTplMode5.expected expected finish
  congr 1
  funext lower
  congr 1
  funext blocks
  congr 1
  funext width
  have widthResult : (width % 16#usize : Result Usize) =
      ok (Usize.ofNatCore (width.val % 16) (by scalar_tac)) := by
    rfl
  rw [widthResult, bind_ok]
  have zero : Usize.ofNatCore (width.val % 16) (by scalar_tac) = 0#usize ↔ width.val % 16 = 0 := by
    exact UScalar.eq_equiv _ _
  simp only [ne_eq, zero]
  rw [ProductionDecrypt.public_exact keys provider _ _ rfl (AesCbcWorker.exact _ rfl)]

theorem short {K : Type} (keys : KeyProvider K) (header : ShortTplHeader) (data : Slice U8)
    (mode : header.configuration_field.raw.val / 256 % 32 = 5)
    (provider : K) (manufacturer : ManufacturerCode) (identification : U32) (version : U8)
    (device : DeviceType) (output : Slice U8) :
    UserDataBlock.decrypt_variable_data_with_context keys
        (.VariableDataStructureWithShortTplHeader none none header data)
        provider manufacturer identification version device output =
      if hasCiphertext header then
        expected keys header data ⟨manufacturer, identification, version, device,
          .AesCbc128IvNonZero, header.access_number⟩ provider output
      else ok (.Err .NotEncrypted, output) := by
  rw [ProductionTplDecrypt.contextual_exact keys _ _ rfl rfl]
  simp [ProductionTplDecrypt.withContext, ProductionTplDecrypt.route, encrypted header mode,
    configured header mode, ProductionTplDecrypt.decodeAuthentication, bind_ok, worker]

theorem long {K : Type} (keys : KeyProvider K) (header : LongTplHeader) (data : Slice U8)
    (mode : header.short_tpl_header.configuration_field.raw.val / 256 % 32 = 5)
    (provider : K) (output : Slice U8) :
    UserDataBlock.decrypt_variable_data keys
        (.VariableDataStructureWithLongTplHeader none none header data) provider output =
      if hasCiphertext header.short_tpl_header then
        match header.manufacturer with
        | .Err _ => ok (.Err .DecryptionFailed, output)
        | .Ok manufacturer =>
          expected keys header.short_tpl_header data
            ⟨manufacturer, header.identification_number.number, header.version, header.device_type,
              .AesCbc128IvNonZero, header.short_tpl_header.access_number⟩ provider output
      else ok (.Err .NotEncrypted, output) := by
  rw [ProductionTplDecrypt.bare_exact keys _ _ rfl rfl]
  simp [ProductionTplDecrypt.bare, ProductionTplDecrypt.route, ProductionTplDecrypt.fromLong,
    encrypted header.short_tpl_header mode, configured header.short_tpl_header mode,
    ProductionTplDecrypt.decodeAuthentication, bind_ok]
  split
  · simp [worker]
    rfl
  · rfl

theorem width {K : Type} (keys : KeyProvider K) (header : ShortTplHeader)
    (data : Slice U8) (context : KeyContext) (provider : K) (output : Slice U8) :
    ∃ width : Usize, width.val = ShortTplMode5.encryptedBytes header data.val ∧
      expected keys header data context provider output = finish keys data output context provider width := by
  have spec := ShortTplMode5.width_exact header data
  cases evaluated : ShortTplMode5.encryptedWidth header data using Result.cases with
  | div => simp [evaluated] at spec
  | vis event resume => simp [evaluated] at spec
  | ret width =>
    rw [evaluated, spec_ok] at spec
    refine ⟨width, spec, ?_⟩
    calc
      expected keys header data context provider output =
          (do
            let width ← ShortTplMode5.encryptedWidth header data
            finish keys data output context provider width) := by
        unfold expected ShortTplMode5.encryptedWidth
        simp only [Std.bind_assoc]
      _ = _ := by simp [evaluated, bind_ok]

theorem invalid_length {K : Type} (keys : KeyProvider K) (data output : Slice U8)
    (context : KeyContext) (provider : K) (width : Usize)
    (bad : width.val % 16 ≠ 0 ∨ width.val > data.val.length ∨ data.val.length > output.val.length) :
    finish keys data output context provider width = ok (.Err .InvalidDataLength, output) := by
  simp [finish, bad]

theorem key_rejection {K : Type} (keys : KeyProvider K) (data output : Slice U8)
    (context : KeyContext) (provider : K) (width : Usize) (error : DecryptionError)
    (alignment : width.val % 16 = 0) (inputFits : width.val ≤ data.val.length)
    (outputFits : data.val.length ≤ output.val.length)
    (rejected : keys.get_key provider context = ok (.Err error)) :
    finish keys data output context provider width = ok (.Err error, output) := by
  simp [finish, alignment, Nat.not_lt_of_ge inputFits, Nat.not_lt_of_ge outputFits,
    ProductionDecrypt.expected, rejected, bind_ok, ShortTplMode5.callbackResult, ShortTplMode5.slicePrefix,
    List.length_take, Nat.min_eq_left outputFits]
  apply Slice.ext
  simp [List.setSlice!, Nat.min_eq_left outputFits, List.take_take]

theorem callback_bytes (data output changed : Slice U8) (width : Usize)
    (result : core.result.Result Usize DecryptionError)
    (inputFits : width.val ≤ data.val.length) (outputFits : data.val.length ≤ output.val.length)
    (written : changed.val.length = width.val) :
    let target := ShortTplMode5.slicePrefix output data.val.length
    let outcome := ShortTplMode5.callbackResult data target width (result, changed) output
    match result with
    | .Ok _ => outcome.1 = .Ok data.len ∧
        outcome.2.val = changed.val ++ data.val.drop width.val ++ output.val.drop data.val.length
    | .Err error => outcome.1 = .Err error ∧
        outcome.2.val = changed.val ++ output.val.drop width.val := by
  have successWidth : (changed.val ++ data.val.drop width.val).length = data.val.length := by
    simp [written]; omega
  have failureWidth : (changed.val ++ (output.val.take data.val.length).drop width.val).length =
      data.val.length := by
    simp [written, Nat.min_eq_left outputFits]
    omega
  cases result with
  | Ok count =>
    simp [ShortTplMode5.callbackResult, written, List.setSlice!, successWidth, Nat.min_eq_left outputFits]
    rw [List.take_of_length_le (Nat.le_of_eq successWidth), List.append_assoc]
  | Err error =>
    simp [ShortTplMode5.callbackResult, ShortTplMode5.slicePrefix, written, List.setSlice!,
      failureWidth, Nat.min_eq_left outputFits]
    rw [List.take_of_length_le (Nat.le_of_eq failureWidth), List.append_assoc]
    congr 1
    rw [List.drop_take]
    have suffix : (output.val.drop width.val).drop (data.val.length - width.val) =
        output.val.drop data.val.length := by
      rw [List.drop_drop]
      congr 1
      omega
    rw [← suffix]
    exact List.take_append_drop _ _

private theorem wire_mode (field : ConfigurationField) (low high : U8)
    (raw : field.raw.val = low.val + 256 * high.val) (mode : high.val % 32 = 5) :
    field.raw.val / 256 % 32 = 5 := by
  have bound : low.val < 256 := by scalar_tac
  have highByte : field.raw.val / 256 = high.val := by omega
  simpa only [highByte] using mode

theorem short_from_wire {K : Type} (keys : KeyProvider K) (wire : Slice U8) (strict : Bool) (control ci : U8)
    (function : m_bus_core.Function) (address : Address)
    (access status low high : U8) (tail payload : List U8)
    (link : ProductionWired.predict wire.val = .payload control function address (ci :: tail))
    (supported : ProductionShortApplication.ShortCI ci)
    (headerBytes : (ci :: tail).drop (ProductionShortApplication.headerStart ci).val =
      access :: status :: low :: high :: payload)
    (mode : high.val % 32 = 5) :
    ∃ frame packet header bytes, ProductionWired.carries control function address (ci :: tail) (.Ok frame) ∧
      parse strict wire = ok (.Ok packet) ∧ packet.frame = frame ∧
      packet.user_data = some (.VariableDataStructureWithShortTplHeader none none header bytes) ∧
      header.configuration_field.raw.val = low.val + 256 * high.val ∧
      bytes.val = payload ∧
      ∀ (provider : K) (manufacturer : ManufacturerCode) (identification : U32) (version : U8)
          (device : DeviceType) (output : Slice U8),
        UserDataBlock.decrypt_variable_data_with_context keys
            (.VariableDataStructureWithShortTplHeader none none header bytes)
            provider manufacturer identification version device output =
          if hasCiphertext header then
            expected keys header bytes ⟨manufacturer, identification, version, device,
              .AesCbc128IvNonZero, header.access_number⟩ provider output
          else ok (.Err .NotEncrypted, output) := by
  obtain ⟨frame, packet, header, bytes, physical, parsed, sameFrame, block, raw, content, _⟩ :=
    ProductionWiredTransportPayload.short_with_configuration wire strict control ci function address access status low high tail payload link supported headerBytes
  exact ⟨frame, packet, header, bytes, physical, parsed, sameFrame, block, raw, content,
    short keys header bytes (wire_mode header.configuration_field low high raw mode)⟩

theorem long_from_wire {K : Type} (keys : KeyProvider K) (wire : Slice U8) (strict : Bool) (control ci : U8) (function : m_bus_core.Function)
    (address : Address) (route : ControlInformation) (order : Bool)
    (a b c d m0 m1 version device access status low high : U8) (payload : List U8)
    (link : ProductionWired.predict wire.val = .payload control function address
      (ci :: a :: b :: c :: d :: m0 :: m1 :: version :: device :: access :: status :: low :: high :: payload))
    (supported : ProductionLongApplication.Route ci route order)
    (identity : MeterIdentification.decimalValue 0 (ProductionLongApplication.idBytes a b c d order).val.reverse =
      .ok identification)
    (mode : high.val % 32 = 5) :
    ∃ frame packet header bytes,
      ProductionWired.carries control function address
        (ci :: a :: b :: c :: d :: m0 :: m1 :: version :: device :: access :: status :: low :: high :: payload)
        (.Ok frame) ∧
      parse strict wire = ok (.Ok packet) ∧ packet.frame = frame ∧
      packet.user_data = some (.VariableDataStructureWithLongTplHeader none none header bytes) ∧
      ProductionManufacturerCode.agrees (WireManufacturerOrder.word m0 m1 order) header.manufacturer ∧
      header.short_tpl_header.configuration_field.raw.val = low.val + 256 * high.val ∧
      bytes.val = payload ∧
      ∀ (provider : K) (output : Slice U8),
        UserDataBlock.decrypt_variable_data keys
            (.VariableDataStructureWithLongTplHeader none none header bytes) provider output =
          if hasCiphertext header.short_tpl_header then
            match header.manufacturer with
            | .Err _ => ok (.Err .DecryptionFailed, output)
            | .Ok manufacturer =>
              expected keys header.short_tpl_header bytes
                ⟨manufacturer, header.identification_number.number, header.version, header.device_type,
                  .AesCbc128IvNonZero, header.short_tpl_header.access_number⟩ provider output
          else ok (.Err .NotEncrypted, output) := by
  obtain ⟨frame, packet, header, bytes, physical, parsed, sameFrame, block, manufacturer, raw, content, _⟩ :=
    ProductionWiredTransportPayload.long_with_configuration wire strict control ci function address route order a b c d m0 m1 version device access status low high payload link supported identity
  exact ⟨frame, packet, header, bytes, physical, parsed, sameFrame, block, manufacturer, raw, content,
    long keys header bytes (wire_mode header.short_tpl_header.configuration_field low high raw mode)⟩

#print axioms callback_bytes
#print axioms width
#print axioms invalid_length
#print axioms key_rejection
#print axioms short_from_wire
#print axioms long_from_wire
#print axioms long

end ProductionWiredMode5

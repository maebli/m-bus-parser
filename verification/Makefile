AENEAS_RELEASE := nightly-2026.12.02-c5d8af8
STRICT_AFL_CORE ?= ../crates/m-bus-core
PRODUCT_CORE ?= ../crates/m-bus-core
PROOF_DIR := $(abspath ../target/proofs)
ifeq ($(PLAINTEXT_FIRST),1)
RECORD_FEATURES := --features plaintext-before-extension
VIF_LAYOUT_PROOF := PlaintextFirstVifProof
else
VIF_LAYOUT_PROOF := ExtensionsFirstVifProof
endif
WIRED_ROOT_FEATURES = $(RECORD_FEATURES)
WIRELESS_ROOT_PROFILE_FEATURES = $(RECORD_FEATURES)
ifeq ($(PRODUCTION_WIRED_OMS_GEN5),1)
PRODUCTION_ROOT_APPLICATION ?= 1
WIRED_ROOT_FEATURES += --features oms-gen5
WIRED_RESET_PROOF = -e 's/^def allowsEmptyReset : Bool := false$$/def allowsEmptyReset : Bool := true/'
endif
ifeq ($(PRODUCTION_WIRELESS_OMS_GEN5),1)
PRODUCTION_ROOT_APPLICATION ?= 1
PRODUCTION_WIRELESS_ROOT_ELL ?= 1
PRODUCTION_WIRELESS_ROOT_NORMALIZATION ?= 1
WIRELESS_ROOT_PROFILE_FEATURES += --features oms-gen5
WIRELESS_ROOT_RESET_PROOF = -e 's/^def allowsEmptyReset : Bool := false$$/def allowsEmptyReset : Bool := true/'
endif

ifeq ($(PRODUCTION_WIRELESS_TYPE_C_TRAVERSAL),1)
PRODUCTION_WIRELESS_PARSE_AND_TRAVERSE := 1
endif

ifeq ($(PRODUCTION_WIRELESS_PARSE_AND_TRAVERSE),1)
PRODUCTION_WIRELESS_ROOT_MESSAGE_TOTAL ?= 1
PRODUCTION_WIRELESS_ROOT_RECORDS ?= 1
PRODUCTION_WIRELESS_ROOT_DIF ?= 1
PRODUCTION_WIRELESS_ROOT_MARKERS ?= 1
PRODUCTION_WIRELESS_VARIABLE_INTEGER ?= 1
endif

ifeq ($(PRODUCTION_WIRELESS_ROOT_MESSAGE_TOTAL),1)
PRODUCTION_WIRELESS_ROOT_AFL ?= 1
PRODUCTION_MESSAGE_FORMAT ?= 1
PRODUCTION_MESSAGE_FORMAT_METADATA ?= 1
endif

ifeq ($(PRODUCTION_WIRELESS_ROOT_DECRYPT),1)
PRODUCTION_WIRELESS_ROOT_AFL ?= 1
WIRELESS_ROOT_PROFILE_FEATURES += --features decryption-api,decryption-mode-5,decryption-mode-7,decryption-mode-10
WIRELESS_DECRYPT_PROJECTION = $(call ROOT_DECRYPT_PROJECTION,$$scratch)
WIRELESS_DECRYPT_FLAGS = $(ROOT_DECRYPT_START) $(ROOT_DECRYPT_FLAGS)
endif

ifeq ($(PRODUCTION_WIRELESS_ROOT_MODE13),1)
PRODUCTION_WIRELESS_ROOT_AFL ?= 1
WIRELESS_ROOT_PROFILE_FEATURES += --features decryption-mode-13
WIRELESS_MODE13_PROJECTION = $(call MODE13_ROOT_PROJECTION,$$scratch)
WIRELESS_MODE13_FLAGS = $(MODE13_ROOT_FLAGS)
endif

ifeq ($(PRODUCTION_WIRELESS_ROOT_AFL),1)
PRODUCTION_ROOT_APPLICATION ?= 1
PRODUCTION_WIRELESS_ROOT_ELL ?= 1
PRODUCTION_WIRELESS_ROOT_NORMALIZATION ?= 1
PRODUCTION_WIRELESS_ROOT_TRANSPORT ?= 1
endif

BACKEND := $(AENEAS_HOME)/backends/lean
LEAN := LEAN_PATH="$(PROOF_DIR)" lake -d "$(BACKEND)" env lean
CHECK := $(LEAN) -DwarningAsError=true
CHARON := "$(AENEAS_HOME)/charon" cargo --preset aeneas --sysroot default
EXTRACT := "$(AENEAS_HOME)/aeneas" -backend lean -dest "$(PROOF_DIR)"

COVERAGE_SOURCE = $(if $(filter 1,$(PARSER_COVERAGE)),(cd "$(1)" && tar -cf "$(PROOF_DIR)/sources.tar" src crates/*/src);)

define QUALIFY_VIF_TYPES
	awk '/^structure value_information.ValueInformationBlock where$$/ { in_block = 1 } \
		in_block && /^$$/ { in_block = 0 } \
		in_block && $$0 == "    value_information.ValueInformationFieldExtensions" { \
			sub(/value_information[.]/, "_root_.m_bus_application_layer.value_information."); extensions++ } \
		in_block && $$0 == "  plaintext_vife : Option value_information.PlainTextValueInformationExtension" { \
			sub(/value_information[.]/, "_root_.m_bus_application_layer.value_information."); plaintext++ } \
		{ print } \
		END { if (extensions != 1 || plaintext != 1) { \
			print "Unexpected ValueInformationBlock type references" > "/dev/stderr"; exit 1 } }' \
		"$(1)" > "$(1).tmp"
	mv "$(1).tmp" "$(1)"
endef

define DECLARE_FLOAT_TYPES
	awk -v model_namespace='$(if $(2),$(2),m_bus_application_layer)' '{ print } $$0 == "namespace " model_namespace { \
		print "opaque F64 : Type := Float"; \
		print "opaque F32 : Type := Float32"; \
		model++ \
	} END { if (model != 1) exit 1 }' "$(1)" > "$(1).tmp"
	mv "$(1).tmp" "$(1)"
endef

RECORD_EXTRACTION_FLAGS := --start-from '{impl core::convert::TryFrom for crate::data_information::DataInformationBlock}::try_from' \
	--start-from crate::data_information::DataInformationField::is_special_function \
	--start-from crate::data_information::DataInformationField::special_function \
	--start-from crate::next_record_start --start-from crate::next_record \
	--start-from crate::parse_data_records --start-from crate::parse_data_records_with_header \
	--start-from '{impl core::convert::From for crate::DataRecords}::from' \
	--start-from crate::data_record::failed_record_size --start-from 'crate::data_record::_::parse' \
	--start-from '{impl core::convert::TryFrom for crate::data_record::DataRecord}::try_from' \
	--opaque 'crate::data_information::{impl core::convert::TryFrom<_> for crate::data_information::DataInformation}::try_from' \
	--opaque 'crate::value_information::{impl core::convert::TryFrom<_> for crate::value_information::ValueInformation}::try_from' \
	--include crate::data_record::date_time_coding \
	--include crate::data_record::failed_record_size \
	--include 'crate::data_record::_::parse' --include crate::data_record::ProcessedDataRecordHeader \
	--include 'crate::data_record::_::assemble' --include 'crate::data_record::_::clone' \
	--include crate::data_record::DataRecord --include crate::data_record::DataRecordHeader \
	--include 'core::option::_::as_ref' --include 'core::option::_::map_or' \
	--include 'core::option::_::clone' \
	--opaque crate::data_information::integer_as_float \
	--opaque crate::data_information::bcd_to_value_floating --opaque crate::data_information::bcd_number_to_float \
	--include 'core::option::_::is_some_and' \
	--include 'crate::data_record::_::get_size' --include crate::data_record::RawDataRecordHeader \
	--include 'core::num::_::is_ascii'

ROOT_PROOFS := core/IdentificationProof core/ManufacturerCodeProof core/FunctionProof \
	wireless/WirelessCrcProof wireless/BlockCrcProof wireless/TrailingCrcProof wireless/WirelessPayloadProof \
	wireless/DeviceTotal wireless/WirelessManufacturerProof wireless/WirelessLinkProof \
	core/AflControlsProof core/AflHeaderProof application/AflApplicationProof \
	application/ShortTransportStatusProof application/ShortTransportHeaderProof application/ShortTransportEntryProof \
	application/LongTransportProof application/LongTransportEntryProof \
	application/ExtendedLinkProof application/ApplicationEntryProof application/EllFormatTwoEntryProof \
	application/ControlCodeProof application/OmsCiTableProof application/OmsCiEntryProof \
	application/FixedDataEntryProof application/FixedDataCompleteProof application/DataFieldProof \
	application/RecordSizeProof application/RecordRecoveryProof application/RecordAssemblyProof \
	application/RecordHeaderSizeProof application/ValueExtensionsProof application/PlaintextVifeProof \
	application/PlaintextVifSpec application/ExtensionsFirstVifProof application/RecordValueHeaderProof \
	application/RecordParseConsumptionProof application/DateTimeCodingProof application/RecordHeaderProof \
	application/BcdDecodeProof application/BcdFieldProof application/UnsignedBcdReversalProof \
	application/SignedBcdOrderProof application/FourDigitBcdCoreProof application/SignedBcdRecordCoreProof \
	application/UnsignedBcdRecordCoreProof application/SpecialDifRecordProof

.PHONY: bcd-decode long-transport public-record-conversion strip-format-a field-decode binary-integer date-time-coding application-entry-model wireless-model afl-controls verify value-extensions wired application-entry identification manufacturer-code data-field configuration wireless afl short-transport extended-link transport-direction record-size record-size-plaintext-first record-model compact-header compact-signature crc-agreement wire-bytes crc-polynomial tools mode7-length mode5-iv mode13-dispatch mode13-record-iterator strict-afl-policy production-format-a record-field-width production-field-size production-field-size-trusted production-text-order
verify: dife-iterator bcd-decode long-transport public-record-conversion strip-format-a field-decode binary-integer date-time-coding value-extensions wired application-entry identification manufacturer-code data-field configuration wireless afl short-transport extended-link transport-direction record-size record-size-plaintext-first compact-header crc-agreement mode7-length mode5-iv mode13-dispatch mode13-record-iterator strict-afl-policy

tools:
	@test -n "$(AENEAS_HOME)" || { echo 'Set AENEAS_HOME to the extracted $(AENEAS_RELEASE) bundle'; exit 1; }
	@test "$$("$(AENEAS_HOME)/aeneas" -version)" = "aeneas $(AENEAS_RELEASE)"
	mkdir -p "$(PROOF_DIR)"

wired: crc-polynomial wire-bytes record-field-width oms-ci-profile
	cd .. && $(CHARON) \
		--start-from '{impl core::convert::TryFrom for crate::mbus_data::MbusData}::try_from' \
		--start-from 'crate::mbus_data::_::parse_strict_afl' \
		--include 'wired_mbus_link_layer::*' --include 'wireless_mbus_link_layer::*' \
		--include 'crc16::*' --include 'bitflags::*' --include m_bus_application_layer::UserDataBlock \
		--include m_bus_application_layer::DataRecords --include m_bus_application_layer::Counter \
		--include m_bus_application_layer::StatusField --include 'm_bus_application_layer::_::InternalBitFlags' \
		--include 'm_bus_application_layer::*' \
		--include 'm_bus_application_layer::variable_user_data::_::from' --include 'm_bus_application_layer::_::new' \
		--include m_bus_application_layer::parse_application_layer_strict_afl \
		--include 'm_bus_application_layer::_::parse' --include 'm_bus_application_layer::_::parse_authenticated' \
		--opaque m_bus_application_layer::application_message --include m_bus_application_layer::application_message::ApplicationMessage \
		--include m_bus_application_layer::extended_link_layer::ExtendedLinkLayer \
		--include m_bus_application_layer::extended_link_layer::EllFormat \
		--opaque 'm_bus_application_layer::_::parse_authenticated_transport' --include m_bus_application_layer::parse_extended_nested \
		--include m_bus_application_layer::parse_long_user_data --include m_bus_application_layer::parse_status_field \
		--include 'm_bus_core::*' \
		$(subst crate::,m_bus_application_layer::,$(RECORD_EXTRACTION_FLAGS)) \
		--start-from '{impl core::iter::traits::iterator::Iterator for m_bus_application_layer::DataRecords}::next' \
		--dest-file "$(PROOF_DIR)/wired_root.llbc" -- --lib --locked
	$(EXTRACT) "$(PROOF_DIR)/wired_root.llbc"
	$(call DECLARE_FLOAT_TYPES,$(PROOF_DIR)/WiredRoot.lean,m_bus_parser)
	$(LEAN) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/WiredRoot.olean" "$(PROOF_DIR)/WiredRoot.lean"
	@set -e; for source in $(ROOT_PROOFS); do \
		name=$${source##*/}; \
		sed -E \
			-e 's/^import (FormatA|Identification|ManufacturerCode|ApplicationEntry|LongTransport|ControlInformation|RecordSize|ValueExtensions|DateTimeCoding|BcdDecode)$$/import WiredRoot/' \
			-e 's/^import (IdentificationProof|ManufacturerCodeProof|WirelessCrcProof|BlockCrcProof|TrailingCrcProof|WirelessPayloadProof|DeviceTotal|WirelessManufacturerProof|AflControlsProof|AflHeaderProof|ShortTransportStatusProof|ShortTransportHeaderProof|LongTransportProof|AflApplicationProof|ExtendedLinkProof|FunctionProof|FixedDataEntryProof|ControlCodeProof|ApplicationEntryProof|OmsCiTableProof)$$/import Root\1/' \
			-e 's/^import (DataFieldProof|RecordSizeProof|RecordRecoveryProof|RecordAssemblyProof|RecordHeaderSizeProof|PlaintextVifeProof|PlaintextVifSpec|RecordValueHeaderProof|RecordParseConsumptionProof|RecordHeaderProof|UnsignedBcdReversalProof|SignedBcdOrderProof|FourDigitBcdCoreProof)$$/import Root\1/' \
			-e 's/^import RecordValueExtensions$$/import RootValueExtensionsProof/' \
			-e 's/^import OrderedPlaintextProof$$/import RootExtensionsFirstVifProof/' \
			-e 's/^import RecordDateTimeCoding$$/import RootDateTimeCodingProof/' \
			-e 's/^import (RecordBcdDecode|FieldDecodeBcd)$$/import RootBcdDecodeProof/' \
			-e 's/^import RecordBcdFieldProof$$/import RootBcdFieldProof/' \
			-e 's/^import (LongIdentificationProof|FixedDataIdentificationProof)$$/import RootIdentificationProof/' \
			-e 's/^import LongManufacturerCodeProof$$/import RootManufacturerCodeProof/' \
			-e 's/^import LongDeviceTotal$$/import RootDeviceTotal/' \
			-e 's/^import LongShortTransportHeader$$/import RootShortTransportHeaderProof/' \
			-e 's/^open Aeneas /open m_bus_parser Aeneas /' \
			-e 's/_root_\.m_bus_application_layer\./_root_.m_bus_parser.m_bus_application_layer./g' \
			-e 's/(wireless_mbus_link_layer|m_bus_application_layer)\.m_bus_core/m_bus_parser.m_bus_core/g' \
			"$$source.lean" > "$(PROOF_DIR)/Root$$name.lean"; \
		$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/Root$$name.olean" "$(PROOF_DIR)/Root$$name.lean"; \
	done
	$(CHECK) -R wired -o "$(PROOF_DIR)/ChecksumProof.olean" wired/ChecksumProof.lean
	$(CHECK) -R wired -o "$(PROOF_DIR)/FrameProof.olean" wired/FrameProof.lean
	$(CHECK) -R wired -o "$(PROOF_DIR)/ShortFrameProof.olean" wired/ShortFrameProof.lean
	$(CHECK) -R wired -o "$(PROOF_DIR)/TotalProof.olean" wired/TotalProof.lean
	$(CHECK) -R wired -o "$(PROOF_DIR)/LongFrameProof.olean" wired/LongFrameProof.lean
	$(CHECK) -R wired -o "$(PROOF_DIR)/WiredExactProof.olean" wired/WiredExactProof.lean
	$(CHECK) -R wired -o "$(PROOF_DIR)/ParserProof.olean" wired/ParserProof.lean
	$(CHECK) -R wired wired/FrameRecordProof.lean
	$(CHECK) -R wired -o "$(PROOF_DIR)/Mode2FramePayloadProof.olean" wired/Mode2FramePayloadProof.lean
	$(CHECK) -R wired wired/Mode2FrameRecordProof.lean
	$(CHECK) -R wired wired/Mode2UnsignedFrameProof.lean
	$(CHECK) -R wired wired/SpecialDifFrameProof.lean

data-field: record-model
	$(CHECK) -R application application/DataFieldProof.lean

date-time-coding: tools
	cd ../crates/m-bus-application-layer && $(CHARON) \
		--start-from '{impl core::convert::TryFrom for crate::data_record::ProcessedDataRecordHeader}::try_from' \
		--start-from crate::data_record::date_time_coding \
		--opaque crate::data_information --opaque crate::value_information \
		--include crate::data_information::DataFieldCoding --include crate::data_information::DataInformation \
		--include crate::data_information::SpecialFunctions \
		--include crate::data_information::DataInformationBlock --include crate::data_information::DataInformationField \
		--include crate::value_information::ValueInformationBlock --include crate::value_information::ValueInformationField \
		--include 'crate::data_information::_::eq' --include 'crate::data_information::_::from' --include 'crate::data_information::_::is_special_function' \
		--include 'core::option::_::as_ref' --include 'core::option::_::map_or' \
		--dest-file "$(PROOF_DIR)/date_time_coding.llbc" -- --lib --locked
	$(EXTRACT) "$(PROOF_DIR)/date_time_coding.llbc"
	$(call QUALIFY_VIF_TYPES,$(PROOF_DIR)/DateTimeCoding.lean)
	$(LEAN) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/DateTimeCoding.olean" "$(PROOF_DIR)/DateTimeCoding.lean"
	$(CHECK) -R application application/DateTimeCodingProof.lean

.PHONY: trusted-rust-std-model
trusted-rust-std-model: tools
	$(CHECK) -R core -o "$(PROOF_DIR)/TrustedRustStdModel.olean" core/TrustedRustStdModel.lean

.PHONY: integer-wire-math
integer-wire-math: tools
	$(CHECK) -R application -o "$(PROOF_DIR)/IntegerWireMath.olean" application/IntegerWireMath.lean

.PHONY: production-unsigned-field
production-unsigned-field: trusted-rust-std-model integer-wire-math
	@test -n "$(PRODUCTION_APPLICATION_CRATE)" || { echo 'Set PRODUCTION_APPLICATION_CRATE to the production m-bus-application-layer directory'; exit 1; }
	set -e; scratch=$$(mktemp -d "$(PROOF_DIR)/unsigned-field.XXXXXX"); trap 'rm -rf "$$scratch"' EXIT; \
		product=$$(git -C "$(PRODUCTION_APPLICATION_CRATE)" rev-parse --show-toplevel); \
		git -C "$$product" archive HEAD > "$$scratch/source.tar"; \
		tar -xf "$$scratch/source.tar" -C "$$scratch"; \
		python3 application/project_unsigned_fold.py "$$scratch/crates/m-bus-application-layer/src/data_information.rs" "$$("$(AENEAS_HOME)/charon" toolchain-path)/lib/rustlib/src/rust/library/core/src"; \
		cd "$$scratch/crates/m-bus-application-layer"; \
		$(CHARON) --start-from crate::data_information::read_unsigned_integer \
			--include 'core::iter::traits::double_ended::DoubleEndedIterator::rfold' \
			--dest-file "$(PROOF_DIR)/production_unsigned_field.llbc" -- --lib --locked
	$(EXTRACT) -filter-trait-methods "$(PROOF_DIR)/production_unsigned_field.llbc"
	sed 's/^public import Aeneas$$/public import TrustedRustStdModel/' "$(PROOF_DIR)/ProductionUnsignedField.lean" > "$(PROOF_DIR)/ProductionUnsignedField.tmp"
	mv "$(PROOF_DIR)/ProductionUnsignedField.tmp" "$(PROOF_DIR)/ProductionUnsignedField.lean"
	python3 wired/model_wired_std.py "$(PROOF_DIR)/ProductionUnsignedField.lean" "$$("$(AENEAS_HOME)/charon" toolchain-path)/lib/rustlib/src/rust/library/core/src" --slice-fold-only
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/ProductionUnsignedField.olean" "$(PROOF_DIR)/ProductionUnsignedField.lean"
	$(CHECK) -R application application/ProductionUnsignedIntegerProof.lean

binary-integer: integer-wire-math
	cd ../crates/m-bus-application-layer && $(CHARON) \
		--start-from crate::data_information::binary_integer \
		--dest-file "$(PROOF_DIR)/binary_integer.llbc" -- --lib --locked
	$(EXTRACT) "$(PROOF_DIR)/binary_integer.llbc"
	$(LEAN) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/BinaryInteger.olean" "$(PROOF_DIR)/BinaryInteger.lean"
	$(CHECK) -R application application/BinaryIntegerProof.lean

.PHONY: narrow-packing
narrow-packing: binary-integer
	@test -n "$(NARROW_PACKING_SOURCE)" || { echo 'Set NARROW_PACKING_SOURCE to the production data_information.rs'; exit 1; }
	python3 application/project_narrow_packing.py "$(NARROW_PACKING_SOURCE)" "$(PROOF_DIR)/binary_packing_probe.rs"
	"$(AENEAS_HOME)/charon" rustc --preset aeneas --sysroot default --start-from crate::narrow_packing \
		--include 'core::option::_::copied' --include '{impl core::convert::From<u8> for i64}::from' \
		--dest-file "$(PROOF_DIR)/narrow_packing.llbc" -- --crate-type lib "$(PROOF_DIR)/binary_packing_probe.rs"
	$(EXTRACT) "$(PROOF_DIR)/narrow_packing.llbc"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/NarrowPacking.olean" "$(PROOF_DIR)/NarrowPacking.lean"
	$(CHECK) -R application application/NarrowPackingProof.lean

.PHONY: production-bcd-steps
.PHONY: production-numeric
.PHONY: production-fields
production-numeric production-fields: production-bcd-steps

production-bcd-steps: integer-wire-math record-field-width trusted-rust-std-model
	@test -n "$(PRODUCTION_APPLICATION_CRATE)" || { echo 'Set PRODUCTION_APPLICATION_CRATE to the production m-bus-application-layer directory'; exit 1; }
	@set -e; source=$$(mktemp -d "$(PROOF_DIR)/bcd-source.XXXXXX"); \
		product=$$(git -C "$(PRODUCTION_APPLICATION_CRATE)" rev-parse --show-toplevel); \
		git -C "$$product" archive --output="$$source/product.tar" HEAD; \
		tar -xf "$$source/product.tar" -C "$$source"; \
		python3 application/production-bcd/project.py "$$source/crates/m-bus-application-layer/src/data_information.rs"; \
		python3 application/production-bcd/outline_bcd_entry.py "$$source/crates/m-bus-application-layer/src/data_information.rs"; \
		python3 application/production-bcd/outline_bcd_slow.py "$$source/crates/m-bus-application-layer/src/data_information.rs"; \
		python3 application/production-integer/outline.py "$$source/crates/m-bus-application-layer/src/data_information.rs"; \
		python3 application/production-field/outline.py "$$source/crates/m-bus-application-layer/src/data_information.rs"; \
		cd "$$source/crates/m-bus-application-layer"; \
		$(CHARON) --start-from crate::data_information::DataFieldCoding::parse \
			--start-from crate::data_information::DataFieldCoding::data_size \
			--include 'core::option::_::branch' --include 'core::option::_::from_residual' \
			--include m_bus_core::ConfigurationField --include 'core::option::_::copied' --include 'core::option::_::unwrap_or' \
			--include 'core::option::_::is_some_and' \
			--opaque crate::data_information::proof_bcd_signed_number --opaque crate::data_information::proof_bcd_float_sign \
			--opaque crate::data_information::proof_float_zero --opaque crate::data_information::proof_wide_step \
			--opaque crate::data_information::proof_wide_sign --opaque crate::data_information::proof_narrow_float \
			--include '{impl core::convert::From<u8> for i64}::from' \
			--opaque crate::data_information::proof_bcd_start --opaque crate::data_information::proof_bcd_accumulate \
			--include 'core::ops::bit::_::bitand' --include 'core::ops::bit::_::shr' \
			--dest-file "$(PROOF_DIR)/projected_bcd.llbc" -- --lib --locked
	mkdir -p "$(PROOF_DIR)/ProjectedBcd"
	"$(AENEAS_HOME)/aeneas" -backend lean -split-files -filter-trait-methods -dest "$(PROOF_DIR)/ProjectedBcd" "$(PROOF_DIR)/projected_bcd.llbc"
	awk '{print} $$0 == "namespace m_bus_application_layer" {print "abbrev F32 := Float32"; print "abbrev F64 := Float"; n++} END {if (n != 1) exit 1}' "$(PROOF_DIR)/ProjectedBcd/Types.lean" > "$(PROOF_DIR)/ProjectedBcd/Types.lean.tmp"
	mv "$(PROOF_DIR)/ProjectedBcd/Types.lean.tmp" "$(PROOF_DIR)/ProjectedBcd/Types.lean"
	cp application/production-bcd/BcdExternals.lean "$(PROOF_DIR)/ProjectedBcd/FunsExternal.lean"
	sed -n '/^namespace m_bus_application_layer$$/,$$p' application/production-integer/IntegerExternals.lean >> "$(PROOF_DIR)/ProjectedBcd/FunsExternal.lean"
	cat application/production-field/FloatExternals.lean >> "$(PROOF_DIR)/ProjectedBcd/FunsExternal.lean"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/ProjectedBcd/Types.olean" "$(PROOF_DIR)/ProjectedBcd/Types.lean"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/ProjectedBcd/FunsExternal.olean" "$(PROOF_DIR)/ProjectedBcd/FunsExternal.lean"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/ProjectedBcd/Funs.olean" "$(PROOF_DIR)/ProjectedBcd/Funs.lean"
	$(call CHECK_PRODUCTION_FIELDS,ProjectedBcd.Funs)

define CHECK_PRODUCTION_FIELDS
	sed 's/^import ProjectedBcd[.]Funs$$/import $(1)/' application/production-bcd/ProductionBcdStepProof.lean > "$(PROOF_DIR)/ProductionBcdStepProof.lean"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/ProductionBcdStepProof.olean" "$(PROOF_DIR)/ProductionBcdStepProof.lean"
	$(CHECK) -R application/production-bcd -o "$(PROOF_DIR)/ProductionBcdIteratorProof.olean" application/production-bcd/ProductionBcdIteratorProof.lean
	$(CHECK) -R application/production-bcd -o "$(PROOF_DIR)/ProductionBcdOrderedProof.olean" application/production-bcd/ProductionBcdOrderedProof.lean
	$(CHECK) -R application/production-bcd -o "$(PROOF_DIR)/ProductionBcdFastProof.olean" application/production-bcd/ProductionBcdFastProof.lean
	$(CHECK) -R application/production-bcd -o "$(PROOF_DIR)/ProductionBcdFloatingProof.olean" application/production-bcd/ProductionBcdFloatingProof.lean
	$(CHECK) -R application/production-bcd -o "$(PROOF_DIR)/ProductionBcdVariableOrderProof.olean" application/production-bcd/ProductionBcdVariableOrderProof.lean
	$(CHECK) -R application/production-bcd -o "$(PROOF_DIR)/ProductionBcdPublicProof.olean" application/production-bcd/ProductionBcdPublicProof.lean
	sed -e 's/^import NarrowPacking$$/import $(1)/' \
		-e 's/WP binary_packing_probe/WP m_bus_application_layer m_bus_application_layer.data_information/' \
		application/NarrowPackingProof.lean > "$(PROOF_DIR)/PackingOnPublicNumeric.lean"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/PackingOnPublicNumeric.olean" "$(PROOF_DIR)/PackingOnPublicNumeric.lean"
	sed 's/^import ProductionInteger.Funs$$/import $(1)/' application/production-integer/ProductionWideIntegerProof.lean > "$(PROOF_DIR)/WideOnPublicNumeric.lean"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/WideOnPublicNumeric.olean" "$(PROOF_DIR)/WideOnPublicNumeric.lean"
	sed -e 's/^import PackingOnInteger$$/import PackingOnPublicNumeric/' \
		-e 's/^import ProductionWideIntegerProof$$/import WideOnPublicNumeric/' \
		application/production-integer/ProductionNarrowIntegerProof.lean > "$(PROOF_DIR)/NarrowOnPublicNumeric.lean"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/NarrowOnPublicNumeric.olean" "$(PROOF_DIR)/NarrowOnPublicNumeric.lean"
	$(CHECK) -R application/production-integer -o "$(PROOF_DIR)/ProductionFixedIntegerProof.olean" application/production-integer/ProductionFixedIntegerProof.lean
	$(CHECK) -R application/production-integer -o "$(PROOF_DIR)/ProductionVariableIntegerOrderProof.olean" application/production-integer/ProductionVariableIntegerOrderProof.lean
	$(CHECK) -R application/production-integer -o "$(PROOF_DIR)/ProductionVariableIntegerBodyProof.olean" application/production-integer/ProductionVariableIntegerBodyProof.lean
	$(CHECK) -R application/production-integer -o "$(PROOF_DIR)/ProductionIntegerPublicProof.olean" application/production-integer/ProductionIntegerPublicProof.lean
	sed 's/^import FieldDecode$$/import $(1)/' application/CalendarWireValues.lean > "$(PROOF_DIR)/CalendarOnProductionFields.lean"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/CalendarOnProductionFields.olean" "$(PROOF_DIR)/CalendarOnProductionFields.lean"
	$(CHECK) -R application/production-field -o "$(PROOF_DIR)/ProductionCalendarProof.olean" application/production-field/ProductionCalendarProof.lean
	sed 's/^import ProjectedBcd[.]Funs$$/import $(1)/' application/production-field/ProductionVariableFieldSyntaxProof.lean > "$(PROOF_DIR)/ProductionVariableFieldSyntaxProof.lean"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/ProductionVariableFieldSyntaxProof.olean" "$(PROOF_DIR)/ProductionVariableFieldSyntaxProof.lean"
	$(CHECK) -R application/production-field -o "$(PROOF_DIR)/ProductionFieldExtrasProof.olean" application/production-field/ProductionFieldExtrasProof.lean
	$(CHECK) -R application/production-field -o "$(PROOF_DIR)/ProductionVariableFieldCoreProof.olean" application/production-field/ProductionVariableFieldCoreProof.lean
	$(CHECK) -R application/production-field -o "$(PROOF_DIR)/ProductionVariableFieldProof.olean" application/production-field/ProductionVariableFieldProof.lean
	$(CHECK) -R application/production-field -o "$(PROOF_DIR)/ProductionFieldsCoreProof.olean" application/production-field/ProductionFieldsCoreProof.lean
	$(CHECK) -R application/production-field -o "$(PROOF_DIR)/ProductionFieldsProof.olean" application/production-field/ProductionFieldsProof.lean
	sed 's/^import ProductionFieldSize$$/import $(1)/' application/ProductionFieldSizeProof.lean > "$(PROOF_DIR)/SizeOnFields.lean"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/SizeOnFields.olean" "$(PROOF_DIR)/SizeOnFields.lean"
	sed 's/^import TrustedProductionFieldSizeConditional$$/import SizeOnFields/' application/TrustedProductionFieldSizeProof.lean > "$(PROOF_DIR)/TrustedSizeOnFields.lean"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/TrustedSizeOnFields.olean" "$(PROOF_DIR)/TrustedSizeOnFields.lean"
	$(CHECK) -R application/production-field -o "$(PROOF_DIR)/ProductionFieldConsumptionProof.olean" application/production-field/ProductionFieldConsumptionProof.lean
endef

.PHONY: production-integer
production-integer: integer-wire-math
	@test -n "$(PRODUCTION_APPLICATION_CRATE)" || { echo 'Set PRODUCTION_APPLICATION_CRATE to the production m-bus-application-layer directory'; exit 1; }
	set -e; scratch=$$(mktemp -d "$(PROOF_DIR)/integer.XXXXXX"); trap 'rm -rf "$$scratch"' EXIT; \
		product=$$(git -C "$(PRODUCTION_APPLICATION_CRATE)" rev-parse --show-toplevel); \
		git -C "$$product" archive HEAD > "$$scratch/source.tar"; tar -xf "$$scratch/source.tar" -C "$$scratch"; \
		python3 application/production-integer/outline.py "$$scratch/crates/m-bus-application-layer/src/data_information.rs"; \
		cd "$$scratch/crates/m-bus-application-layer"; \
		$(CHARON) --start-from crate::data_information::integer_to_value_internal \
			--opaque crate::data_information::proof_float_zero --opaque crate::data_information::proof_wide_step \
			--opaque crate::data_information::proof_wide_sign --opaque crate::data_information::proof_narrow_float \
			--include 'core::option::_::copied' --include '{impl core::convert::From<u8> for i64}::from' \
			--include 'core::ops::bit::_::bitand' --include 'core::ops::bit::_::shr' \
			--dest-file "$(PROOF_DIR)/production_integer.llbc" -- --lib --locked --no-default-features
	mkdir -p "$(PROOF_DIR)/ProductionInteger"
	"$(AENEAS_HOME)/aeneas" -backend lean -split-files -filter-trait-methods -dest "$(PROOF_DIR)/ProductionInteger" "$(PROOF_DIR)/production_integer.llbc"
	awk '{print} $$0 == "namespace m_bus_application_layer" {print "abbrev F64 := Float"; n++} END {if (n != 1) exit 1}' "$(PROOF_DIR)/ProductionInteger/Types.lean" > "$(PROOF_DIR)/ProductionInteger/Types.lean.tmp"
	mv "$(PROOF_DIR)/ProductionInteger/Types.lean.tmp" "$(PROOF_DIR)/ProductionInteger/Types.lean"
	cp application/production-integer/IntegerExternals.lean "$(PROOF_DIR)/ProductionInteger/FunsExternal.lean"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/ProductionInteger/Types.olean" "$(PROOF_DIR)/ProductionInteger/Types.lean"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/ProductionInteger/FunsExternal.olean" "$(PROOF_DIR)/ProductionInteger/FunsExternal.lean"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/ProductionInteger/Funs.olean" "$(PROOF_DIR)/ProductionInteger/Funs.lean"
	sed -e 's/^import NarrowPacking$$/import ProductionInteger.Funs/' \
		-e 's/WP binary_packing_probe/WP m_bus_application_layer m_bus_application_layer.data_information/' \
		application/NarrowPackingProof.lean > "$(PROOF_DIR)/PackingOnInteger.lean"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/PackingOnInteger.olean" "$(PROOF_DIR)/PackingOnInteger.lean"
	$(CHECK) -R application/production-integer -o "$(PROOF_DIR)/ProductionWideIntegerProof.olean" application/production-integer/ProductionWideIntegerProof.lean
	$(CHECK) -R application/production-integer application/production-integer/ProductionNarrowIntegerProof.lean

bcd-decode: tools
	cd ../crates/m-bus-application-layer && $(CHARON) \
		--start-from crate::data_information::bcd_to_value_internal \
		--opaque crate::data_information::bcd_to_value_floating \
		--opaque crate::data_information::bcd_number_to_float \
		--dest-file "$(PROOF_DIR)/bcd_decode.llbc" -- --lib --locked
	$(EXTRACT) "$(PROOF_DIR)/bcd_decode.llbc"
	awk '{ print } /^namespace m_bus_application_layer$$/ { \
		print "opaque F64 : Type := Float"; model++ \
	} END { if (model != 1) exit 1 }' "$(PROOF_DIR)/BcdDecode.lean" > "$(PROOF_DIR)/BcdDecode.lean.tmp"
	mv "$(PROOF_DIR)/BcdDecode.lean.tmp" "$(PROOF_DIR)/BcdDecode.lean"
	$(LEAN) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/BcdDecode.olean" "$(PROOF_DIR)/BcdDecode.lean"
	$(CHECK) -R application application/BcdDecodeProof.lean

field-decode: integer-wire-math
	cd ../crates/m-bus-application-layer && $(CHARON) \
		--start-from crate::data_information::DataFieldCoding::parse \
		--opaque crate::data_information::integer_as_float \
		--opaque crate::data_information::bcd_to_value_floating --opaque crate::data_information::bcd_number_to_float \
		--include 'core::option::_::is_some_and' \
		--include m_bus_core::ConfigurationField \
		--dest-file "$(PROOF_DIR)/field_decode.llbc" -- --lib --locked
	$(EXTRACT) "$(PROOF_DIR)/field_decode.llbc"
	$(call DECLARE_FLOAT_TYPES,$(PROOF_DIR)/FieldDecode.lean)
	$(LEAN) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/FieldDecode.olean" "$(PROOF_DIR)/FieldDecode.lean"
	sed 's/^import BinaryInteger$$/import FieldDecode/' application/BinaryIntegerProof.lean > "$(PROOF_DIR)/FieldDecodeInteger.lean"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/FieldDecodeInteger.olean" "$(PROOF_DIR)/FieldDecodeInteger.lean"
	sed 's/^import BcdDecode$$/import FieldDecode/' application/BcdDecodeProof.lean > "$(PROOF_DIR)/FieldDecodeBcd.lean"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/FieldDecodeBcd.olean" "$(PROOF_DIR)/FieldDecodeBcd.lean"
	$(CHECK) -R application -o "$(PROOF_DIR)/TextFieldProof.olean" application/TextFieldProof.lean
	$(CHECK) -R application -o "$(PROOF_DIR)/CalendarWireValues.olean" application/CalendarWireValues.lean
	$(CHECK) -R application -o "$(PROOF_DIR)/CalendarFieldProof.olean" application/CalendarFieldProof.lean
	$(CHECK) -R application -o "$(PROOF_DIR)/IntegerFieldProof.olean" application/IntegerFieldProof.lean
	$(CHECK) -R application -o "$(PROOF_DIR)/BcdFieldProof.olean" application/BcdFieldProof.lean
	$(CHECK) -R application application/FieldDecodeProof.lean

wire-bytes: tools
	$(CHECK) -R core -o "$(PROOF_DIR)/WireBytes.olean" core/WireBytes.lean

configuration: wire-bytes
	cd ../crates/m-bus-core && $(CHARON) \
		--start-from crate::ConfigurationField::from_bytes \
		--start-from crate::ConfigurationField::security_mode \
		--start-from crate::ConfigurationField::mode_specific_lower \
		--start-from crate::ConfigurationField::mode_specific_upper \
		--start-from crate::SecurityMode::to_bits \
		--dest-file "$(PROOF_DIR)/configuration.llbc" -- --lib --locked
	$(EXTRACT) "$(PROOF_DIR)/configuration.llbc"
	$(LEAN) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/Configuration.olean" "$(PROOF_DIR)/Configuration.lean"
	$(CHECK) -R core -o "$(PROOF_DIR)/ConfigurationModeProof.olean" core/ConfigurationModeProof.lean
	$(CHECK) -R core core/ConfigurationProof.lean

.PHONY: production-wireless-address-lowered
production-wireless-address-lowered: tools
	@test -n "$(PRODUCTION_WIRELESS_CRATE)" || { echo 'Set PRODUCTION_WIRELESS_CRATE to the production wireless-mbus-link-layer directory'; exit 1; }
	cd "$(PRODUCTION_WIRELESS_CRATE)" && $(CHARON) --no-dedup-serialized-ast --mir optimized \
		--start-from '{impl core::convert::TryFrom for crate::ManufacturerId}::try_from' \
		--opaque 'm_bus_core::_::from_id' --include 'm_bus_core::*' \
		--include 'core::ops::range::RangeInclusive' --include 'core::ops::range::_::contains' \
		--include 'core::ops::range::_::start_bound' --include 'core::ops::range::_::end_bound' \
		--dest-file "$(PROOF_DIR)/production_wireless_address_source.llbc" -- --lib --locked --no-default-features
	python3 wireless/distribute_wireless_device_branch.py \
		"$(PROOF_DIR)/production_wireless_address_source.llbc" "$(PROOF_DIR)/production_wireless_address.llbc"
	$(EXTRACT) "$(PROOF_DIR)/production_wireless_address.llbc"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/ProductionWirelessAddress.olean" "$(PROOF_DIR)/ProductionWirelessAddress.lean"
	sed 's/^import FormatA$$/import ProductionWirelessAddress/' core/IdentificationProof.lean > "$(PROOF_DIR)/ProductionWirelessIdentificationProof.lean"
	$(CHECK) -R "$(PROOF_DIR)" "$(PROOF_DIR)/ProductionWirelessIdentificationProof.lean"
	$(CHECK) -R wireless wireless/ProductionWirelessAddressProof.lean

.PHONY: production-manufacturer
production-manufacturer: wire-bytes
	@test -n "$(PRODUCTION_APPLICATION_CRATE)" || { echo 'Set PRODUCTION_APPLICATION_CRATE to the production m-bus-application-layer directory'; exit 1; }
	cd "$(PRODUCTION_APPLICATION_CRATE)" && $(CHARON) \
		--start-from crate::LongTplHeader::manufacturer_from_wire \
		--opaque 'm_bus_core::_::from_id' --include m_bus_core::ManufacturerCode --include m_bus_core::ApplicationLayerError \
		--dest-file "$(PROOF_DIR)/product_manufacturer.llbc" -- --lib --locked
	$(EXTRACT) "$(PROOF_DIR)/product_manufacturer.llbc"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/ProductManufacturer.olean" "$(PROOF_DIR)/ProductManufacturer.lean"
	$(CHECK) -R application application/WireManufacturerOrderProof.lean
	cd "$(PRODUCTION_APPLICATION_CRATE)" && cargo build -p m-bus-core --locked --no-default-features --target-dir "$(PROOF_DIR)/manufacturer-cargo"
	rustc --edition 2021 --crate-type lib --emit metadata --forbid unsafe_code -D warnings \
		--extern m_bus_core="$(PROOF_DIR)/manufacturer-cargo/debug/libm_bus_core.rlib" \
		-L dependency="$(PROOF_DIR)/manufacturer-cargo/debug/deps" \
		-o "$(PROOF_DIR)/manufacturer-cargo/checked.rmeta" core/verify_manufacturer.rs

.PHONY: product-core
product-core: wire-bytes
	cd "$(PRODUCT_CORE)" && $(CHARON) \
		--start-from crate::IdentificationNumber::from_bcd_hex_digits \
		--start-from crate::ConfigurationField::from_bytes \
		--start-from crate::ConfigurationField::security_mode \
		--start-from crate::ConfigurationField::mode_specific_lower \
		--start-from crate::ConfigurationField::mode_specific_upper \
		--start-from crate::SecurityMode::to_bits \
		--dest-file "$(PROOF_DIR)/product_core.llbc" -- --lib --locked
	$(EXTRACT) "$(PROOF_DIR)/product_core.llbc"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/ProductCore.olean" "$(PROOF_DIR)/ProductCore.lean"
	@set -e; for name in IdentificationProof ConfigurationProof; do \
		sed -E 's/^import (FormatA|Configuration)$$/import ProductCore/; s/wireless_mbus_link_layer wireless_mbus_link_layer[.]m_bus_core/m_bus_core/g' \
			"core/$$name.lean" > "$(PROOF_DIR)/Product$$name.lean"; \
		$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/Product$$name.olean" "$(PROOF_DIR)/Product$$name.lean"; \
	done

crc-polynomial: tools
	$(CHECK) -R core -o "$(PROOF_DIR)/CrcPolynomial.olean" core/CrcPolynomial.lean

wireless-model: tools
	cd ../crates/wireless-mbus-link-layer && $(CHARON) \
		--start-from crate::FormatAFrame::new --start-from crate::FormatAFrame::new_strict --start-from crate::trailing_frame_crc_start \
		--start-from '{impl core::convert::TryFrom for crate::WirelessFrame}::try_from' \
		--start-from crate::FormatAFrame::bytes --start-from crate::strip_format_a_crcs \
		--start-from '{impl core::iter::traits::iterator::Iterator for crate::FormatABytes}::next' \
		--start-from '{impl core::iter::traits::iterator::Iterator for crate::FormatABytes}::size_hint' \
		--include 'crc16::*' --include 'm_bus_core::*' \
		--dest-file "$(PROOF_DIR)/format_a.llbc" -- --lib --locked
	$(EXTRACT) "$(PROOF_DIR)/format_a.llbc"
	awk '/^impl_def FormatAChunks[.]Insts[.]CoreIterTraitsIteratorIteratorSharedASliceU8 :$$/ { chunk_iterator = 1 } \
		chunk_iterator && /^  size_hint := / { omit = 1; size_hint++ } \
		chunk_iterator && /^  rev := / { rev++ } \
		chunk_iterator && /^}$$/ { chunk_iterator = 0; omit = 0 } \
		!omit { print } \
		END { if (size_hint != 1 || rev != 1 || chunk_iterator) { print "Unexpected Format A chunk iterator dictionary" > "/dev/stderr"; exit 1 } }' \
		"$(PROOF_DIR)/FormatA.lean" > "$(PROOF_DIR)/FormatA.lean.tmp"
	mv "$(PROOF_DIR)/FormatA.lean.tmp" "$(PROOF_DIR)/FormatA.lean"
	$(LEAN) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/FormatA.olean" "$(PROOF_DIR)/FormatA.lean"

identification: wireless-model
	$(CHECK) -R core -o "$(PROOF_DIR)/IdentificationProof.olean" core/IdentificationProof.lean

manufacturer-code: wireless-model
	$(CHECK) -R core -o "$(PROOF_DIR)/ManufacturerCodeProof.olean" core/ManufacturerCodeProof.lean

wireless: crc-polynomial identification manufacturer-code
	$(CHECK) -R core -o "$(PROOF_DIR)/FunctionProof.olean" core/FunctionProof.lean
	$(CHECK) -R wireless -o "$(PROOF_DIR)/DeviceTotal.olean" wireless/DeviceTotal.lean
	$(CHECK) -R wireless -o "$(PROOF_DIR)/WirelessCrcProof.olean" wireless/WirelessCrcProof.lean
	$(CHECK) -R wireless -o "$(PROOF_DIR)/BlockCrcProof.olean" wireless/BlockCrcProof.lean
	$(CHECK) -R wireless -o "$(PROOF_DIR)/StrictFrameProof.olean" wireless/StrictFrameProof.lean
	$(CHECK) -R wireless -o "$(PROOF_DIR)/TrailingCrcProof.olean" wireless/TrailingCrcProof.lean
	$(CHECK) -R wireless -o "$(PROOF_DIR)/WirelessPayloadProof.olean" wireless/WirelessPayloadProof.lean
	$(CHECK) -R wireless -o "$(PROOF_DIR)/WirelessManufacturerProof.olean" wireless/WirelessManufacturerProof.lean
	$(CHECK) -R wireless -o "$(PROOF_DIR)/WirelessLinkProof.olean" wireless/WirelessLinkProof.lean
	$(CHECK) -R wireless -o "$(PROOF_DIR)/CompatibleFrameProof.olean" wireless/CompatibleFrameProof.lean
	$(CHECK) -R wireless -o "$(PROOF_DIR)/NormalizedBytesProof.olean" wireless/NormalizedBytesProof.lean

.PHONY: site-ci-rules
site-ci-rules: oms-ci-profile oms-direction-table
	@set -e; scratch=$$(mktemp -d "$(PROOF_DIR)/site-ci.XXXXXX"); trap 'rm -rf "$$scratch"' EXIT; \
		git -C .. archive --output="$$scratch/product.tar" HEAD; \
		tar -xf "$$scratch/product.tar" -C "$$scratch"; \
		python3 application/expand_direction_ranges.py "$$scratch/crates/m-bus-oms-rules/src/layers.rs"; \
		cd "$$scratch/crates/m-bus-oms-rules"; $(CHARON) \
			--start-from crate::layers::uplink_ci --start-from crate::layers::transport::listed_ci \
			--include 'core::option::_::is_some' --dest-file "$(PROOF_DIR)/site_ci.llbc" -- --lib --locked
	$(EXTRACT) -filter-trait-methods "$(PROOF_DIR)/site_ci.llbc"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/SiteCi.olean" "$(PROOF_DIR)/SiteCi.lean"
	$(CHECK) -R application application/SiteCiProof.lean

.PHONY: production-wired
production-wired: tools
	@test -n "$(PRODUCTION_WIRED_CRATE)" || { echo 'Set PRODUCTION_WIRED_CRATE to the wired-mbus-link-layer directory'; exit 1; }
	cd "$(PRODUCTION_WIRED_CRATE)" && $(CHARON) \
		--start-from '{impl core::convert::TryFrom for crate::WiredFrame}::try_from' \
		--start-from crate::validate_checksum --include 'm_bus_core::*' \
		--dest-file "$(PROOF_DIR)/production_wired.llbc" -- --lib --locked
	$(EXTRACT) "$(PROOF_DIR)/production_wired.llbc"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/ProductionWired.olean" "$(PROOF_DIR)/ProductionWired.lean"
	$(CHECK) -R wired -o "$(PROOF_DIR)/ProductionWiredChecksumProof.olean" wired/ProductionWiredChecksumProof.lean
	$(CHECK) -R wired -o "$(PROOF_DIR)/ProductionShortFrameProof.olean" wired/ProductionShortFrameProof.lean
	$(CHECK) -R wired wired/ProductionWiredProof.lean

.PHONY: production-root-assembly
production-root-assembly: tools
	@test -n "$(PRODUCTION_PARSER_ROOT)" || { echo 'Set PRODUCTION_PARSER_ROOT to the production repository'; exit 1; }
	cd "$(PRODUCTION_PARSER_ROOT)" && $(CHARON) \
		--start-from '{impl core::convert::TryFrom for crate::mbus_data::MbusData}::try_from' \
		--start-from 'crate::mbus_data::_::from_crc_free' --start-from 'crate::mbus_data::_::require_application' \
		--opaque 'crate::mbus_data::{impl core::convert::TryFrom<_> for crate::mbus_data::MbusData<wired_mbus_link_layer::WiredFrame>}::try_from' \
		--opaque 'crate::mbus_data::_::from_wireless_frame' \
		--opaque m_bus_application_layer --opaque wired_mbus_link_layer --opaque wireless_mbus_link_layer \
		--include wireless_mbus_link_layer::WirelessFrame \
		--dest-file "$(PROOF_DIR)/production_root_assembly.llbc" -- --lib --locked
	$(EXTRACT) "$(PROOF_DIR)/production_root_assembly.llbc"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/ProductionRootAssembly.olean" "$(PROOF_DIR)/ProductionRootAssembly.lean"
	$(CHECK) -R wireless wireless/ProductionRootAssemblyProof.lean

define QUALIFY_ROOT_FORMAT_MODULE
sed -e 's/^open Aeneas /open m_bus_parser Aeneas /' \
    -e 's/m_bus_application_layer[.]core[.]/m_bus_parser.core./g' \
    -e 's/m_bus_application_layer[.]m_bus_core/m_bus_parser.m_bus_core/g' \
    "$(PROOF_DIR)/$(1).lean" > "$(PROOF_DIR)/$(1).root" && mv "$(PROOF_DIR)/$(1).root" "$(PROOF_DIR)/$(1).lean"
endef

define CHECK_FORMAT_MODULE
$(if $(filter WiredRootAssembly ProductionWirelessRoot,$(1)),$(call QUALIFY_ROOT_FORMAT_MODULE,$(2)))
$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/$(2).olean" "$(PROOF_DIR)/$(2).lean"
endef

define CHECK_FORMAT_HEADER_SIZE
sed 's/^import ProductionConsumption$$/import $(1)/' application/ProductionHeaderSizeProof.lean > "$(PROOF_DIR)/HeaderSizeOnFormatMessage.lean"
$(call CHECK_FORMAT_MODULE,$(1),HeaderSizeOnFormatMessage)
endef

define CHECK_DESCRIPTOR_TRAVERSAL
$(if $(2),,$(call CHECK_FORMAT_HEADER_SIZE,$(1)))
sed -e 's/^import ProductionConsumption$$/import $(1)/' -e 's/^import ProductionHeaderSizeProof$$/import $(or $(2),HeaderSizeOnFormatMessage)/' application/ProductionDescriptorReadProof.lean > "$(PROOF_DIR)/DescriptorReadOnFormatMessage.lean"
$(call CHECK_FORMAT_MODULE,$(1),DescriptorReadOnFormatMessage)
sed 's/^import DescriptorReadOnExpand$$/import DescriptorReadOnFormatMessage/' application/CompactTraversalProof.lean > "$(PROOF_DIR)/CompactTraversalOnFormatMessage.lean"
$(call CHECK_FORMAT_MODULE,$(1),CompactTraversalOnFormatMessage)
endef

define CHECK_FORMAT_RAW
$(call CHECK_DESCRIPTOR_TRAVERSAL,$(1))
sed 's/^import ProductionConsumption$$/import $(1)/' application/ProductionRawHeaderProof.lean > "$(PROOF_DIR)/RawHeaderOnFormatMessage.lean"
sed 's/^import ProductionDib$$/import $(1)/' application/ProductionDibProof.lean > "$(PROOF_DIR)/DibOnFormatMessage.lean"
sed -e 's/^import ProductionPrimaryVif$$/import $(1)/' -e 's/^def plaintextFirst : Bool := false$$/def plaintextFirst : Bool := $(if $(filter 1,$(PLAINTEXT_FIRST)),true,false)/' application/ProductionVifWireProof.lean > "$(PROOF_DIR)/VifOnFormatMessage.lean"
python3 application/project_record_len.py proof "$(PROOF_DIR)/RawHeaderOnFormatMessage.lean" "$(PROOF_DIR)/VifOnFormatMessage.lean"
python3 application/project_record_scan.py proof "$(PROOF_DIR)/DibOnFormatMessage.lean" "$(PROOF_DIR)/VifOnFormatMessage.lean"
$(call CHECK_FORMAT_MODULE,$(1),RawHeaderOnFormatMessage)
$(call CHECK_FORMAT_MODULE,$(1),DibOnFormatMessage)
$(call CHECK_FORMAT_MODULE,$(1),VifOnFormatMessage)
sed 's/^import RawHeaderOnIterator$$/import RawHeaderOnFormatMessage/' application/ProductionDifeLengthProof.lean > "$(PROOF_DIR)/DifeLengthOnFormatMessage.lean"
$(call CHECK_FORMAT_MODULE,$(1),DifeLengthOnFormatMessage)
sed 's/^import ProductionRawHeaderProof$$/import RawHeaderOnFormatMessage/' application/ProductionHeaderExtensionProof.lean > "$(PROOF_DIR)/HeaderExtensionOnFormatMessage.lean"
python3 application/project_record_scan.py header "$(PROOF_DIR)/HeaderExtensionOnFormatMessage.lean"
$(call CHECK_FORMAT_MODULE,$(1),HeaderExtensionOnFormatMessage)
sed -e 's/^import DibOnExpand$$/import DibOnFormatMessage/' -e 's/^import HeaderExtensionOnExpand$$/import HeaderExtensionOnFormatMessage/' application/CompactRawHeaderProof.lean > "$(PROOF_DIR)/RawParseOnFormatMessage.lean"
$(call CHECK_FORMAT_MODULE,$(1),RawParseOnFormatMessage)
sed 's/^import RecordMetadataIterator$$/import $(1)/' application/ProductionDifeScanProof.lean > "$(PROOF_DIR)/DifeScanOnFormatMessage.lean"
$(call CHECK_FORMAT_MODULE,$(1),DifeScanOnFormatMessage)
sed 's/^import ProductionDifeScanProof$$/import DifeScanOnFormatMessage/' application/ProductionRecordScanProof.lean > "$(PROOF_DIR)/RecordScanOnFormatMessage.lean"
$(call CHECK_FORMAT_MODULE,$(1),RecordScanOnFormatMessage)
sed -e 's/^import DibOnIterator$$/import DibOnFormatMessage/' \
    -e 's/^import ProductionDifeScanProof$$/import DifeScanOnFormatMessage/' application/ProductionDifeStdProof.lean > "$(PROOF_DIR)/DifeStdOnFormatMessage.lean"
$(call CHECK_FORMAT_MODULE,$(1),DifeStdOnFormatMessage)
sed -e 's/^import VifOnNumeric$$/import VifOnFormatMessage/' \
    -e 's/^import ProductionDifeStdProof$$/import DifeStdOnFormatMessage/' \
    -e 's/^import ProductionRecordScanProof$$/import RecordScanOnFormatMessage/' \
    application/ProductionHeaderStdProof.lean > "$(PROOF_DIR)/HeaderStdOnFormatMessage.lean"
$(call CHECK_FORMAT_MODULE,$(1),HeaderStdOnFormatMessage)
cp application/ProductionRawHeaderTotalProof.lean "$(PROOF_DIR)/ProductionRawHeaderTotalProof.lean"
$(call CHECK_FORMAT_MODULE,$(1),ProductionRawHeaderTotalProof)
cp application/ProductionFormatDescriptorSizeProof.lean "$(PROOF_DIR)/ProductionFormatDescriptorSizeProof.lean"
$(call CHECK_FORMAT_MODULE,$(1),ProductionFormatDescriptorSizeProof)
cp application/ProductionFormatRawTotalProof.lean "$(PROOF_DIR)/ProductionFormatRawTotalProof.lean"
$(call CHECK_FORMAT_MODULE,$(1),ProductionFormatRawTotalProof)
endef

define CHECK_WIRE_CONTROL
sed -e 's/^import WiredProductionApplicationEntryProof$$/import $(1)ProductionApplicationEntryProof/' \
    -e 's/^def generationFive := false$$/def generationFive := $(2)/' application/ProductionWireControlProof.lean > "$(PROOF_DIR)/ProductionWireControlProof.lean"
$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/ProductionWireControlProof.olean" "$(PROOF_DIR)/ProductionWireControlProof.lean"
sed -e 's/^import MessageExactOnWired$$/import MessageExactOn$(1)/' \
    -e 's/^open ProductionWireControl ProductionWiredMessageExact$$/open ProductionWireControl Production$(1)MessageExact/' \
    application/ProductionMessageControl.lean > "$(PROOF_DIR)/ProductionMessageControl.lean"
$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/ProductionMessageControl.olean" "$(PROOF_DIR)/ProductionMessageControl.lean"
sed 's/^open OmsCiTable ProductionWireControl ProductionWirelessMessageExact$$/open OmsCiTable ProductionWireControl Production$(1)MessageExact/' \
    application/ProductionOmsServiceProof.lean > "$(PROOF_DIR)/ProductionOmsServiceProof.lean"
$(CHECK) -R "$(PROOF_DIR)" "$(PROOF_DIR)/ProductionOmsServiceProof.lean"
endef

define CHECK_SENSOR_TABLE_ON_ROOT
sed 's/^import SensorTable$$/import $(1)/' application/ProductionSensorTableProof.lean > "$(PROOF_DIR)/SensorTableOnFormat.lean"
$(call CHECK_FORMAT_MODULE,$(1),SensorTableOnFormat)
endef

define CHECK_ROOT_SENSOR_ROWS
$(call CHECK_SENSOR_TABLE_ON_ROOT,$(1))
sed 's/^import ProductionSensorTableProof$$/import SensorTableOnFormat/' application/ProductionOmsSensorRowsProof.lean > "$(PROOF_DIR)/OmsRowsOnFormat.lean"
$(call CHECK_FORMAT_MODULE,$(1),OmsRowsOnFormat)
endef

ROOT_SENSOR_ROWS = $(or $(and $(filter WiredRootAssembly,$(1)),$(filter 1,$(PRODUCTION_WIRED_OMS_GEN5))),$(and $(filter ProductionWirelessRoot,$(1)),$(filter 1,$(PRODUCTION_WIRELESS_OMS_GEN5))))

define CHECK_WILDCARD_READOUT
sed 's/^import VifMetadataPath$$/import $(1)/' application/ProductionWildcardReadoutProof.lean > "$(PROOF_DIR)/WildcardReadoutOnFormat.lean"
$(call CHECK_FORMAT_MODULE,$(1),WildcardReadoutOnFormat)
endef

define CHECK_ROOT_PRIMARY_ROWS
sed 's/^import ProductionPrimaryVif$$/import $(1)/' application/ProductionVifRowInfo.lean > "$(PROOF_DIR)/RowInfoOnWire.lean"
$(call CHECK_FORMAT_MODULE,$(1),RowInfoOnWire)
sed 's/^import ProductionPrimaryVif$$/import $(1)/' application/ProductionPrimaryVifProof.lean > "$(PROOF_DIR)/PrimaryRowsOnWire.lean"
$(call CHECK_FORMAT_MODULE,$(1),PrimaryRowsOnWire)
sed -e 's/^import ProductionPrimaryVifProof$$/import PrimaryRowsOnWire/' -e 's/^import ProductionVifRowInfo$$/import RowInfoOnWire/' application/ProductionPrimaryHeadTotalProof.lean > "$(PROOF_DIR)/PrimaryHeadTotal.lean"
$(call CHECK_FORMAT_MODULE,$(1),PrimaryHeadTotal)
endef

define CHECK_ROOT_SPECIAL_ROWS
cp application/ProductionSpecialVifProof.lean "$(PROOF_DIR)/SpecialHeads.lean"
$(call CHECK_FORMAT_MODULE,$(1),SpecialHeads)
endef

define CHECK_VIF_HEAD_METADATA
$(if $(filter WiredRootAssembly ProductionWirelessRoot,$(1)),$(call CHECK_ROOT_PRIMARY_ROWS,$(1)))
$(if $(filter 1,$(PRODUCTION_WILDCARD_READOUT)),$(call CHECK_WILDCARD_READOUT,$(1)))
sed -e 's/^import VifeCatalog$$/import $(1)/' application/ProductionVifeTransformsProof.lean > "$(PROOF_DIR)/VifeTransformOnFormat.lean"
$(call CHECK_FORMAT_MODULE,$(1),VifeTransformOnFormat)
sed -e 's/^import ProductionVifeTransformsProof$$/import VifeTransformOnFormat/' application/ProductionVifeRowsProof.lean > "$(PROOF_DIR)/VifeRowsOnFormat.lean"
$(call CHECK_FORMAT_MODULE,$(1),VifeRowsOnFormat)
sed -e 's/^import ProductionVifeTransformsProof$$/import VifeTransformOnFormat/' application/ProductionNonmetricRowsProof.lean > "$(PROOF_DIR)/NonmetricOnFormat.lean"
$(call CHECK_FORMAT_MODULE,$(1),NonmetricOnFormat)
sed -e 's/^import ProductionVifeRowsProof$$/import VifeRowsOnFormat/' -e 's/^import ProductionNonmetricRowsProof$$/import NonmetricOnFormat/' application/ProductionVifWithTransformsProof.lean > "$(PROOF_DIR)/VifMetadataOnFormat.lean"
$(call CHECK_FORMAT_MODULE,$(1),VifMetadataOnFormat)
$(if $(and $(filter 1,$(PRODUCTION_WILDCARD_READOUT)),$(filter WiredRootAssembly ProductionWirelessRoot,$(1))),$(call CHECK_ROOT_SPECIAL_ROWS,$(1)))
$(if $(call ROOT_SENSOR_ROWS,$(1)),$(call CHECK_ROOT_SENSOR_ROWS,$(1)))
sed -e 's/^import ProductionVifWithTransformsProof$$/import VifMetadataOnFormat/' $(if $(call ROOT_SENSOR_ROWS,$(1)),-e 's/^import VifMetadataOnFormat$$/import VifMetadataOnFormat\nimport OmsRowsOnFormat/') application/ProductionVifHeadProof.lean > "$(PROOF_DIR)/VifHeadOnFormat.lean"
$(call CHECK_FORMAT_MODULE,$(1),VifHeadOnFormat)
endef

define CHECK_RECORD_HEADER_METADATA
$(call CHECK_VIF_HEAD_METADATA,$(1))
sed -e 's/^import ProductionDif$$/import $(1)/' application/DifeScanProof.lean > "$(PROOF_DIR)/DifeMetadataScanOnFormatMessage.lean"
$(call CHECK_FORMAT_MODULE,$(1),DifeMetadataScanOnFormatMessage)
sed -e 's/^import DifeScanProof$$/import DifeMetadataScanOnFormatMessage/' application/ProductionDifMetadataProof.lean > "$(PROOF_DIR)/DifOnFormatMessage.lean"
$(call CHECK_FORMAT_MODULE,$(1),DifOnFormatMessage)
sed -e 's/^import ProductVif$$/import $(1)/' application/ProductVifProof.lean > "$(PROOF_DIR)/CalendarOnFormatMessage.lean"
$(call CHECK_FORMAT_MODULE,$(1),CalendarOnFormatMessage)
sed -e 's/^import DifOnMetadata$$/import DifOnFormatMessage/' -e 's/^import CalendarOnMetadata$$/import CalendarOnFormatMessage/' application/ProductionProcessedHeaderProof.lean > "$(PROOF_DIR)/ProcessedOnFormatMessage.lean"
$(call CHECK_FORMAT_MODULE,$(1),ProcessedOnFormatMessage)
cp application/ProductionRecordHeaderTotalProof.lean "$(PROOF_DIR)/ProductionRecordHeaderTotalProof.lean"
$(call CHECK_FORMAT_MODULE,$(1),ProductionRecordHeaderTotalProof)
endef

define CHECK_FORMAT_METADATA
$(call CHECK_RECORD_HEADER_METADATA,$(1))
cp application/ProductionFormatVifTotalProof.lean "$(PROOF_DIR)/ProductionFormatVifTotalProof.lean"
$(call CHECK_FORMAT_MODULE,$(1),ProductionFormatVifTotalProof)
endef

define CHECK_WIRELESS_HEADER_TOTAL
$(if $(filter 1,$(PRODUCTION_WIRELESS_TYPE_C_TRAVERSAL)),,$(call CHECK_UNSIGNED_HEADER,ProductionWirelessRoot))
sed 's/^import ProductionRawHeaderProof$$/import RawHeaderOnFormatMessage/' application/ProductionHeaderExtensionProof.lean > "$(PROOF_DIR)/HeaderExtensionOnFormatMessage.lean"
python3 application/project_record_scan.py header "$(PROOF_DIR)/HeaderExtensionOnFormatMessage.lean"
$(call CHECK_FORMAT_MODULE,ProductionWirelessRoot,HeaderExtensionOnFormatMessage)
sed -e 's/^import DibOnExpand$$/import WirelessDibProof/' -e 's/^import HeaderExtensionOnExpand$$/import HeaderExtensionOnFormatMessage/' application/CompactRawHeaderProof.lean > "$(PROOF_DIR)/RawParseOnFormatMessage.lean"
$(call CHECK_FORMAT_MODULE,ProductionWirelessRoot,RawParseOnFormatMessage)
sed 's/^import HeaderStdOnFormatMessage$$/import WirelessSignedStd/' application/ProductionRawHeaderTotalProof.lean > "$(PROOF_DIR)/ProductionRawHeaderTotalProof.lean"
$(call CHECK_FORMAT_MODULE,ProductionWirelessRoot,ProductionRawHeaderTotalProof)
$(call CHECK_VIF_HEAD_METADATA,ProductionWirelessRoot)
sed 's/^import ProcessedOnFormatMessage$$/import WirelessMarkerProcessedProof/' application/ProductionRecordHeaderTotalProof.lean > "$(PROOF_DIR)/ProductionRecordHeaderTotalProof.lean"
$(call CHECK_FORMAT_MODULE,ProductionWirelessRoot,ProductionRecordHeaderTotalProof)
endef

define CHECK_RAW_DESCRIPTOR_PREDICTION
sed 's/^import WiredRecordCursorProof$$/import $(2)/' \
  application/ProductionRawDescriptorPredictionProof.lean > "$(PROOF_DIR)/RawDescriptorPredictionOnRoot.lean"
$(call CHECK_FORMAT_MODULE,$(1),RawDescriptorPredictionOnRoot)
endef

define CHECK_VERIFIED_VIF_CATALOG
$(CHECK) -R application -o "$(PROOF_DIR)/ProductionAlternateVifProof.olean" application/ProductionAlternateVifProof.lean
$(CHECK) -R application -o "$(PROOF_DIR)/ProductionVifCatalogProof.olean" application/ProductionVifCatalogProof.lean
endef

define CHECK_VIF_CATALOG_CURSOR
sed 's/^import ProductionRecordRecoveryCoreOnWired$$/import $(1)/' application/ProductionVifCatalogCursor.lean > "$(PROOF_DIR)/CatalogCursor.lean"
$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/CatalogCursor.olean" "$(PROOF_DIR)/CatalogCursor.lean"
$(if $(filter 1,$(PRODUCTION_ROOT_MAIN_VIF_CATALOG)),$(CHECK) -R application application/ProductionMainVifCursorProof.lean)
endef

define CHECK_MAIN_CATALOG_PROFILE
sed $(if $(2),-e 's/^import ProductionLegacySensorRowsProof$$/import $(2)/') \
  $(if $(3),-e 's/legacyRow/omsRow/' -e 's/legacy_nested/oms_nested/') \
  application/ProductionMainVifProfileProof.lean > "$(PROOF_DIR)/ProductionMainVifProfileProof.lean"
$(call CHECK_FORMAT_MODULE,$(1),ProductionMainVifProfileProof)
endef

define CHECK_MAIN_CATALOG_ON_ROOT
$(if $(call ROOT_SENSOR_ROWS,$(1)),,$(call CHECK_SENSOR_TABLE_ON_ROOT,$(1)))
$(if $(call ROOT_SENSOR_ROWS,$(1)),,sed 's/^import ProductionSensorTableProof$$/import SensorTableOnFormat/' application/ProductionLegacySensorRowsProof.lean > "$(PROOF_DIR)/LegacyRowsOnFormat.lean")
$(if $(call ROOT_SENSOR_ROWS,$(1)),,$(call CHECK_FORMAT_MODULE,$(1),LegacyRowsOnFormat))
sed 's/^import ProductionSensorTableProof$$/import SensorTableOnFormat/' application/ProductionMainVifCatalogProof.lean > "$(PROOF_DIR)/ProductionMainVifCatalogProof.lean"
$(call CHECK_FORMAT_MODULE,$(1),ProductionMainVifCatalogProof)
$(call CHECK_MAIN_CATALOG_PROFILE,$(1),$(if $(call ROOT_SENSOR_ROWS,$(1)),OmsRowsOnFormat,LegacyRowsOnFormat),$(call ROOT_SENSOR_ROWS,$(1)))
$(CHECK) -R application -o "$(PROOF_DIR)/ProductionMainVifPredictionProof.olean" application/ProductionMainVifPredictionProof.lean
endef

define CHECK_PROCESSED_METADATA
sed 's/^import TrustedSizeOnRootRecords$$/import $(2)/' \
  application/ProductionProcessedMetadataExactProof.lean > "$(PROOF_DIR)/ProcessedMetadataOnRoot.lean"
$(call CHECK_FORMAT_MODULE,$(1),ProcessedMetadataOnRoot)
$(CHECK) -R application -o "$(PROOF_DIR)/ProductionVifPredictionProof.olean" application/ProductionVifPredictionProof.lean
$(CHECK) -R application -o "$(PROOF_DIR)/ProductionProcessedVifPredictionProof.olean" application/ProductionProcessedVifPredictionProof.lean
$(if $(filter 1,$(PRODUCTION_WILDCARD_READOUT)),$(call CHECK_VERIFIED_VIF_CATALOG))
$(if $(and $(filter 1,$(PRODUCTION_ROOT_MAIN_VIF_CATALOG)),$(filter 1,$(PRODUCTION_WILDCARD_READOUT))),$(call CHECK_MAIN_CATALOG_ON_ROOT,$(1)))
endef

define CHECK_ROOT_COMPLETE_RUN
sed 's/^import IteratorOnMetadata$$/import $(3)/' application/ProductionIteratorRunCore.lean > "$(PROOF_DIR)/RecordIteratorRun$(2).lean"
$(call CHECK_FORMAT_MODULE,$(1),RecordIteratorRun$(2))
sed 's/^import ProductionMarkerRecordProof$$/import $(4)/' application/ProductionIteratorClosureProof.lean > "$(PROOF_DIR)/RecordIteratorClosure$(2).lean"
$(call CHECK_FORMAT_MODULE,$(1),RecordIteratorClosure$(2))
sed 's/^import ProductionFieldSize$$/import $(1)/' application/ProductionFieldSizeProof.lean > "$(PROOF_DIR)/SizeOn$(2).lean"
$(call CHECK_FORMAT_MODULE,$(1),SizeOn$(2))
sed 's/^import TrustedProductionFieldSizeConditional$$/import SizeOn$(2)/' application/TrustedProductionFieldSizeProof.lean > "$(PROOF_DIR)/TrustedSizeOn$(2).lean"
$(call CHECK_FORMAT_MODULE,$(1),TrustedSizeOn$(2))
sed 's/^import VifeRowsOnIterator$$/import VifeRowsOnFormat/' application/ProductionRecordLabelsProof.lean > "$(PROOF_DIR)/RecordLabelsOn$(2).lean"
$(call CHECK_FORMAT_MODULE,$(1),RecordLabelsOn$(2))
sed 's/^import RecordMetadataIterator$$/import $(1)/' application/RecordRelabelProof.lean > "$(PROOF_DIR)/RelabelOn$(2).lean"
$(call CHECK_FORMAT_MODULE,$(1),RelabelOn$(2))
sed 's/^import WiredRootAssembly$$/import $(1)/' wired/ProductionWiredFieldExtent.lean > "$(PROOF_DIR)/FieldExtentOn$(2).lean"
$(call CHECK_FORMAT_MODULE,$(1),FieldExtentOn$(2))
$(if $(filter 1,$(PRODUCTION_WIRELESS_TYPE_C_TRAVERSAL)),sed 's/^import ProductionWiredFieldExtent$$/import FieldExtentOn$(2)/' wired/ProductionContextualFieldExtent.lean > "$(PROOF_DIR)/ProductionContextualFieldExtent.lean")
$(if $(filter 1,$(PRODUCTION_WIRELESS_TYPE_C_TRAVERSAL)),$(call CHECK_FORMAT_MODULE,$(1),ProductionContextualFieldExtent))
sed -e 's/^import ProductionWiredFieldExtent$$/import FieldExtentOn$(2)/' \
    -e 's/^import RecordIteratorRunOnRoot$$/import RecordIteratorRun$(2)/' \
    -e 's/^import RecordIteratorClosureOnRoot$$/import RecordIteratorClosure$(2)/' \
    -e 's/^import RecordAssemblyOnRoot$$/import $(5)/' \
    -e 's/^import TrustedSizeOnRootRecords$$/import TrustedSizeOn$(2)/' \
    -e 's/^import RecordLabelsOnRootRecords$$/import RecordLabelsOn$(2)/' \
    -e 's/^import RelabelOnRootRecords$$/import RelabelOn$(2)/' \
    application/ProductionRecordCompleteRunProof.lean > "$(PROOF_DIR)/RecordCompleteRunOn$(2).lean"
$(if $(filter 1,$(PRODUCTION_WIRELESS_TYPE_C_TRAVERSAL)),python3 application/project_contextual_record_run.py traversal "$(PROOF_DIR)/RecordCompleteRunOn$(2).lean")
$(call CHECK_FORMAT_MODULE,$(1),RecordCompleteRunOn$(2))
endef

define CHECK_ROOT_BCD_FIELD
sed 's/^import ProjectedBcd[.]Funs$$/import $(1)/' application/production-bcd/ProductionBcdStepProof.lean > "$(PROOF_DIR)/BcdStepsOn$(2).lean"
$(call CHECK_FORMAT_MODULE,$(1),BcdStepsOn$(2))
sed 's/^import ProductionBcdStepProof$$/import BcdStepsOn$(2)/' application/production-bcd/ProductionBcdIteratorProof.lean > "$(PROOF_DIR)/BcdIteratorOn$(2).lean"
$(call CHECK_FORMAT_MODULE,$(1),BcdIteratorOn$(2))
sed 's/^import ProductionBcdIteratorProof$$/import BcdIteratorOn$(2)/' application/production-bcd/ProductionBcdOrderedProof.lean > "$(PROOF_DIR)/BcdOrderOn$(2).lean"
$(call CHECK_FORMAT_MODULE,$(1),BcdOrderOn$(2))
sed 's/^import ProductionBcdOrderedProof$$/import BcdOrderOn$(2)/' application/production-bcd/ProductionBcdFastProof.lean > "$(PROOF_DIR)/BcdFastOn$(2).lean"
$(call CHECK_FORMAT_MODULE,$(1),BcdFastOn$(2))
endef

define CHECK_ROOT_BCD
$(call CHECK_ROOT_BCD_FIELD,$(1),$(2))
sed -e 's/^import SignedSampleOnWired$$/import SignedSampleOn$(2)/' -e 's/^import BcdFastOnWired$$/import BcdFastOn$(2)/' \
    application/ProductionFixedDecimalRecordProof.lean > "$(PROOF_DIR)/FixedDecimalOn$(2).lean"
$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/FixedDecimalOn$(2).olean" "$(PROOF_DIR)/FixedDecimalOn$(2).lean"
endef

define CHECK_FORMAT_WITH_WIRELESS_RECORDS
$(call CHECK_DESCRIPTOR_TRAVERSAL,ProductionWirelessRoot,WirelessMarkerHeaderSizeProof)
cp application/ProductionFormatDescriptorSizeProof.lean "$(PROOF_DIR)/ProductionFormatDescriptorSizeProof.lean"
$(call CHECK_FORMAT_MODULE,ProductionWirelessRoot,ProductionFormatDescriptorSizeProof)
cp application/ProductionFormatRawTotalProof.lean "$(PROOF_DIR)/ProductionFormatRawTotalProof.lean"
$(call CHECK_FORMAT_MODULE,ProductionWirelessRoot,ProductionFormatRawTotalProof)
cp application/ProductionFormatVifTotalProof.lean "$(PROOF_DIR)/ProductionFormatVifTotalProof.lean"
$(call CHECK_FORMAT_MODULE,ProductionWirelessRoot,ProductionFormatVifTotalProof)
endef

define CHECK_FORMAT_VALIDATION
cp application/ProductionFormatValidationProof.lean "$(PROOF_DIR)/ProductionFormatValidationProof.lean"
$(call CHECK_FORMAT_MODULE,$(1),ProductionFormatValidationProof)
endef

ifeq ($(PRODUCTION_WIRED_CLOCK),1)
PRODUCTION_ROOT_MESSAGE ?= 1
PRODUCTION_WIRED_FIELD_DECODING ?= 1
endif

ifeq ($(PRODUCTION_WIRED_VARIABLE_INTEGER),1)
PRODUCTION_WIRED_BCD_VALUES ?= 1
WIRED_VARIABLE_INTEGER_SCOPE = --include
endif

ifeq ($(PRODUCTION_WIRED_BCD_VALUES),1)
PRODUCTION_WIRED_INTEGER_VALUES ?= 1
WIRED_BCD_TAIL_SCOPE = --include
else
WIRED_BCD_TAIL_SCOPE = --opaque
endif

ifeq ($(PRODUCTION_WIRED_INTEGER_VALUES),1)
PRODUCTION_WIRED_FIELD_DECODING ?= 1
WIRED_FIXED_INTEGER_SCOPE = --include
else
WIRED_FIXED_INTEGER_SCOPE = --opaque
endif

ROOT_FIELD_PROJECTION = python3 application/production-bcd/project.py "$(1)/crates/m-bus-application-layer/src/data_information.rs"; \
    python3 application/production-bcd/outline_bcd_entry.py "$(1)/crates/m-bus-application-layer/src/data_information.rs"; \
    python3 application/production-bcd/outline_bcd_slow.py "$(1)/crates/m-bus-application-layer/src/data_information.rs"; \
    python3 application/production-integer/outline.py "$(1)/crates/m-bus-application-layer/src/data_information.rs"; \
    python3 application/production-field/outline.py "$(1)/crates/m-bus-application-layer/src/data_information.rs";
ROOT_FIELD_FLAGS = $(2) m_bus_application_layer::data_information::proof_bcd_tail \
    $(1) 'm_bus_application_layer::data_information::_::proof_fixed_integer' \
    $(or $(3),--opaque) 'm_bus_application_layer::data_information::_::proof_variable_integer' \
    --include 'm_bus_application_layer::data_record::_::proof_relabel_data' \
    --include 'm_bus_application_layer::data_information::_::parse_with_order' \
    --opaque m_bus_application_layer::data_information::proof_bcd_signed_number --opaque m_bus_application_layer::data_information::proof_bcd_float_sign \
    --opaque m_bus_application_layer::data_information::proof_float_zero --opaque m_bus_application_layer::data_information::proof_wide_step \
    --opaque m_bus_application_layer::data_information::proof_wide_sign --opaque m_bus_application_layer::data_information::proof_narrow_float \
    --opaque m_bus_application_layer::data_information::proof_bcd_start --opaque m_bus_application_layer::data_information::proof_bcd_accumulate \
    --include '{impl core::convert::From<u8> for i64}::from' \
    --include 'core::ops::bit::_::bitand' --include 'core::ops::bit::_::shr' \
    --include 'core::option::_::is_some_and' --include 'core::option::_::copied' \
    --include 'core::option::_::map' --include 'core::option::_::is_none' --include 'core::option::_::is_some' \
    --include 'core::option::_::clone' --include 'core::option::_::map_or' --include 'core::option::_::and_then' \
    --include 'core::option::_::filter' --include 'core::option::_::unwrap_or' --include 'core::option::_::branch' \
    --include 'core::option::_::as_ref' --include 'core::option::_::from_residual' --include 'm_bus_core::*'
ifeq ($(PRODUCTION_WIRED_FIELD_DECODING),1)
PRODUCTION_WIRED_RECORD_VALUES ?= 1
WIRED_DATATYPE = --include m_bus_application_layer::data_information::DataType
WIRED_FIELD_PROJECTION = $(call ROOT_FIELD_PROJECTION,$$projection)
WIRED_FIELD_FLAGS = $(call ROOT_FIELD_FLAGS,$(WIRED_FIXED_INTEGER_SCOPE),$(WIRED_BCD_TAIL_SCOPE),$(WIRED_VARIABLE_INTEGER_SCOPE))
else
WIRED_DATATYPE = --opaque m_bus_application_layer::data_information::DataType
endif

ROOT_RELABEL_PROJECTION = python3 application/project_relabel.py "$(1)/crates/m-bus-application-layer/src/data_record.rs";

ifeq ($(PRODUCTION_WIRED_RECORD_VALUES),1)
PRODUCTION_WIRED_RECORDS ?= 1
PRODUCTION_WIRED_DESCRIPTORS ?= 1
WIRED_VALUE_PROJECTION = $(call ROOT_RELABEL_PROJECTION,$$projection)
WIRED_VALUE_FLAGS = --include 'm_bus_application_layer::data_record::_::parse' \
    --include 'core::option::_::map_or' $(WIRED_FIELD_FLAGS)
ifneq ($(PRODUCTION_WIRED_FIELD_DECODING),1)
WIRED_FIELD_FLAGS = --opaque 'm_bus_application_layer::data_record::_::proof_relabel_data' \
    --opaque 'm_bus_application_layer::data_information::_::parse_with_order'
endif
endif

ROOT_ITERATOR_PROJECTION = python3 application/project_record_retry.py "$(1)/crates/m-bus-application-layer/src/lib.rs"; \
    cat tools/wired_record_next.rs >> "$(1)/src/mbus_data.rs";
ROOT_ITERATOR_FLAGS = --start-from crate::mbus_data::proof_wired_record_next \
    --include '{impl core::iter::traits::iterator::Iterator for m_bus_application_layer::DataRecords}::next' \
    --include m_bus_application_layer::data_information::DataInformationField \
    --include m_bus_application_layer::data_information::SpecialFunctions \
    --include 'm_bus_application_layer::data_information::_::from' \
    --include 'm_bus_application_layer::data_information::_::is_special_function' \
    --include 'm_bus_application_layer::data_information::_::special_function' \
    --include 'core::option::_::branch' --include 'core::option::_::from_residual'
ifeq ($(PRODUCTION_WIRED_RECORDS),1)
PRODUCTION_ROOT_APPLICATION ?= 1
WIRED_ITERATOR_PROJECTION = $(call ROOT_ITERATOR_PROJECTION,$$projection)
WIRED_ITERATOR_FLAGS = $(ROOT_ITERATOR_FLAGS)
endif

ifeq ($(PRODUCTION_WIRED_DESCRIPTORS),1)
PRODUCTION_WIRED_FORMAT ?= 1
PRODUCTION_MESSAGE_FORMAT ?= 1
PRODUCTION_MESSAGE_FORMAT_METADATA ?= 1
endif

ROOT_RECORD_METADATA_FLAGS = --include m_bus_application_layer::proof_split_first $(1) --include '{impl core::convert::From<u8> for isize}::from' \
    --include m_bus_application_layer::variable_user_data::DataRecordError \
    --include 'm_bus_application_layer::compact::*' \
    --include 'm_bus_application_layer::data_record::*' --include 'm_bus_application_layer::data_information::*' \
    --include 'm_bus_application_layer::value_information::*' \
    --include 'core::option::_::as_ref' --include 'core::option::_::branch' \
    --include 'core::option::_::from_residual' --include 'core::ops::bit::_::bitand' \
    $(FORMAT_METADATA_OPTIONS)

ifeq ($(PRODUCTION_WIRED_MESSAGE_TOTAL),1)
PRODUCTION_WIRED_AFL ?= 1
PRODUCTION_ROOT_MESSAGE ?= 1
PRODUCTION_WIRED_FORMAT ?= 1
endif

ifeq ($(PRODUCTION_WIRED_FORMAT),1)
PRODUCTION_ROOT_MESSAGE ?= 1
ifeq ($(PRODUCTION_WIRED_DESCRIPTORS),1)
WIRED_FORMAT_PROJECTION = scratch="$$projection"; $(PRODUCTION_FORMAT_PROJECTION)
WIRED_DESCRIPTOR_FLAGS = $(call ROOT_RECORD_METADATA_FLAGS,$(WIRED_DATATYPE))
else
WIRED_FORMAT_PROJECTION = python3 application/outline_format_message.py "$$projection/crates/m-bus-application-layer/src/application_message.rs"; \
    python3 application/outline_format_check.py "$$projection/crates/m-bus-application-layer/src/compact.rs";
endif
WIRED_COMPACT_PROJECTION = python3 application/outline_compact_message.py "$$projection/crates/m-bus-application-layer/src/application_message.rs";
WIRED_FORMAT_FLAGS = $(WIRED_DESCRIPTOR_FLAGS) --include 'm_bus_application_layer::application_message::_::proof_compact_payload' \
    --include m_bus_application_layer::compact::CompactFrame --include 'm_bus_application_layer::application_message::_::proof_format_payload' \
    --include 'm_bus_application_layer::compact::_::parse' --include m_bus_application_layer::compact::FormatFrame \
    --include m_bus_application_layer::compact::format_signature
WIRED_ROOT_LLBC = wired_root_source.llbc
else
WIRED_ROOT_LLBC = wired_root_assembly.llbc
endif

ifeq ($(PRODUCTION_WIRED_NESTED_ELL),1)
PRODUCTION_ROOT_APPLICATION ?= 1
WIRED_NESTED_ELL_FLAGS = --include 'm_bus_application_layer::_::proof_dispatch_nested_ell'
WIRED_NESTED_ELL_STD = --nested-ell
endif

ROOT_AFL_PROJECTION = python3 application/outline_production_authentication.py "$(1)/crates/m-bus-application-layer/src/lib.rs" --finish; \
    python3 core/project_production_afl.py "$(1)/crates/m-bus-core/src/authentication.rs";
ROOT_AFL_FLAGS = --include m_bus_application_layer::Counter --include 'm_bus_application_layer::_::proof_dispatch_fixed' \
    --include 'm_bus_application_layer::_::COUNTER_BINARY_SIGNED' \
    --include 'm_bus_application_layer::_::from_bcd_hex_digits' \
    --include 'm_bus_application_layer::_::_::contains' \
    --include 'm_bus_application_layer::_::parse_authenticated' \
    --include 'm_bus_application_layer::_::proof_finish_authentication' \
    --include 'm_bus_application_layer::_::proof_check_authentication_mode' \
    --include 'm_bus_application_layer::_::proof_finish_application_message' \
    --include 'm_bus_application_layer::application_message::_::short_header' \
    --include 'm_bus_core::authentication::*'

ROOT_DECRYPT_PROJECTION = python3 tools/project_wired_decryption.py "$(1)/src/lib.rs"; \
    python3 application/project_tpl_decrypt.py "$(1)/crates/m-bus-application-layer/src/lib.rs"; \
    python3 application/project_short_tpl_decrypt.py "$(1)/crates/m-bus-application-layer/src/lib.rs"; \
    python3 core/project_decryption_result.py "$(1)/crates/m-bus-core/src/decryption.rs"; \
    python3 core/project_mode7_preflight.py "$(1)/crates/m-bus-core/src/decryption/mode7.rs"; \
    python3 core/project_mode7_completion.py "$(1)/crates/m-bus-core/src/decryption/mode7.rs"; \
    python3 core/project_afl_crypto.py "$(1)/crates/m-bus-core/src/decryption/afl.rs"; \
    python3 core/project_aes_cbc_worker.py "$(1)/crates/m-bus-core/src/decryption.rs"; \
    python3 core/project_mode10_preflight.py "$(1)/crates/m-bus-core/src/decryption/mode10.rs"; \
    python3 core/project_mode10_output.py "$(1)/crates/m-bus-core/src/decryption/mode10.rs"; \
    python3 core/project_mode10_setup.py "$(1)/crates/m-bus-core/src/decryption/mode10.rs"; \
    python3 core/outline_manufacturer_id.py "$(1)/crates/m-bus-core/src/lib.rs";
ROOT_DECRYPT_START = --start-from 'crate::proof_call_decrypt_variable_data' \
    --start-from 'crate::proof_call_decrypt_variable_data_with_context'
ROOT_DECRYPT_FLAGS = --include 'm_bus_application_layer::_::decrypt_variable_data' \
    --include 'm_bus_application_layer::_::decrypt_variable_data_with_context' \
    --include 'm_bus_application_layer::_::decrypt_payload' \
    --include 'm_bus_application_layer::_::proof_decrypt_authentication' \
    --include 'm_bus_application_layer::_::proof_decrypt_long' \
    --include 'm_bus_application_layer::_::proof_decrypt_mode5' \
    --include 'm_bus_application_layer::_::is_encrypted' \
    --include 'm_bus_core::decryption::_::decrypt_into' --include 'm_bus_core::decryption::_::new' \
    --opaque 'm_bus_core::proof_char_to_u16' \
    --opaque 'm_bus_core::decryption::afl::proof_aes_cmac_verify' \
    --opaque 'm_bus_core::decryption::afl::proof_aes_cmac_derive' \
    --opaque 'm_bus_core::decryption::proof_aes_cbc_blocks' \
    --opaque 'm_bus_core::decryption::mode10::proof_cmac' \
    --opaque 'm_bus_core::decryption::mode10::proof_aes_ccm_open'

define MODE13_ROOT_PROJECTION
 for step in record_header validation decrypt wipe record_cipher; do \
    python3 "core/project_mode13_$$step.py" "$(1)/crates/m-bus-core/src/decryption/mode13.rs"; \
    done; python3 core/outline_mode13_gcm.py "$(1)/crates/m-bus-core/src/decryption/mode13.rs"; \
    python3 application/project_mode13_access.py "$(1)/crates/m-bus-application-layer/src/lib.rs"; \
    python3 tools/project_wired_mode13.py "$(1)/src/lib.rs";
endef
MODE13_ROOT_FLAGS = --start-from 'crate::proof_call_mode13_payload' --start-from 'crate::proof_call_mode13_decrypt' \
    --include 'm_bus_application_layer::_::mode13_payload' --include 'm_bus_application_layer::_::proof_mode13_transport' \
    --opaque 'm_bus_core::decryption::mode13::proof_open_aes_gcm'

ifeq ($(PRODUCTION_WIRED_MODE13),1)
PRODUCTION_WIRED_AFL ?= 1
WIRED_CLOCK_PROFILE ?= $(if $(filter 1,$(PRODUCTION_WIRED_OMS_GEN5)),true,false)
WIRED_ROOT_FEATURES += --features decryption-mode-13
WIRED_MODE13_PROJECTION = $(call MODE13_ROOT_PROJECTION,$$projection)
WIRED_MODE13_FLAGS = $(MODE13_ROOT_FLAGS)
endif

ifeq ($(PRODUCTION_WIRED_DECRYPT),1)
PRODUCTION_WIRED_AFL ?= 1
WIRED_ROOT_FEATURES += --features decryption-api,decryption-mode-5,decryption-mode-7,decryption-mode-10
WIRED_DECRYPT_PROJECTION = $(call ROOT_DECRYPT_PROJECTION,$$projection)
WIRED_DECRYPT_START = $(ROOT_DECRYPT_START)
WIRED_DECRYPT_FLAGS = $(ROOT_DECRYPT_FLAGS)
endif

ifeq ($(PRODUCTION_WIRED_AFL),1)
PRODUCTION_ROOT_APPLICATION ?= 1
PRODUCTION_WIRED_ROOT_TRANSPORT ?= 1
WIRED_AFL_PROJECTION = $(call ROOT_AFL_PROJECTION,$$projection)
WIRED_AFL_FLAGS = $(ROOT_AFL_FLAGS)
endif

ifeq ($(PRODUCTION_ROOT_MESSAGE),1)
PRODUCTION_ROOT_APPLICATION ?= 1
endif

ifeq ($(PRODUCTION_ROOT_APPLICATION),1)
ROOT_APPLICATION_PROJECTION = python3 application/outline_production_application.py "$(1)/crates/m-bus-application-layer/src/lib.rs" $(2);
WIRED_ROOT_OPTION_FLAGS = --include 'core::option::_::eq' --include 'm_bus_application_layer::_::proof_dispatch_select' --include m_bus_application_layer::SecondaryAddressMask
ROOT_APPLICATION_FLAGS = --include m_bus_application_layer::parse_application_layer \
	--include m_bus_application_layer::parse_application_layer_strict_afl \
	--include 'm_bus_application_layer::_::try_from' --include 'm_bus_application_layer::_::parse' \
	--include 'm_bus_application_layer::_::with_ell_ii' --include 'm_bus_application_layer::_::has_ell_ii_inner_ci' \
	--include 'core::option::_::eq' --include 'm_bus_application_layer::_::proof_dispatch_control' --include 'm_bus_application_layer::_::proof_dispatch_ell_ii' \
	--include 'm_bus_application_layer::_::from' --include m_bus_application_layer::ControlInformation \
	--include m_bus_application_layer::ApplicationResetSubcode --include m_bus_application_layer::ShortTplHeader \
	--include m_bus_application_layer::application_message::ApplicationMessage \
	--include m_bus_application_layer::application_message::TransportHeader \
	--include m_bus_application_layer::application_message::ApplicationProtocol --include m_bus_application_layer::Direction \
	--include m_bus_application_layer::UserDataBlock --include 'm_bus_application_layer::extended_link_layer::*'
endif

define CHECK_ROOT_ELL_II
sed -e 's/^import ProductionApplicationEntryProof$$/import $(1)/' \
	-e 's/^open Aeneas /open m_bus_parser Aeneas /' \
	-e 's/Result m_bus_application_layer$$/Result m_bus_parser.m_bus_application_layer/' \
	application/ProductionPublicDispatchProof.lean > "$(PROOF_DIR)/$(3)Public.lean"
$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/$(3)Public.olean" "$(PROOF_DIR)/$(3)Public.lean"
sed -e 's/^import ProductionEllIiPublicProof$$/import $(3)Public/' \
	-e 's/^import ProductionEllIiHeaderProof$$/import $(2)/' \
	-e 's/^open Aeneas /open m_bus_parser Aeneas /' \
	-e 's/Result WP m_bus_application_layer$$/Result WP m_bus_parser.m_bus_application_layer/' \
	-e 's/m_bus_application_layer\.m_bus_core/m_bus_parser.m_bus_core/g' \
	$(4) application/ProductionEllIiInnerProof.lean > "$(PROOF_DIR)/$(3).lean"
$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/$(3).olean" "$(PROOF_DIR)/$(3).lean"
endef

define CHECK_ROOT_RECORD_SELECTION
sed 's/^import ProjectedWirelessRoot$$/import $(1)/' application/ProductionEllEncryptionProof.lean > "$(PROOF_DIR)/$(2)Ell.lean"
$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/$(2)Ell.olean" "$(PROOF_DIR)/$(2)Ell.lean"
sed 's/^import RootConfiguration$$/import $(1)/' application/ProductionConfigurationProtectionProof.lean > "$(PROOF_DIR)/$(2)Configuration.lean"
$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/$(2)Configuration.olean" "$(PROOF_DIR)/$(2)Configuration.lean"
sed -e 's/^import RootEllEncryption$$/import $(2)Ell/' -e 's/^import RootConfigurationProtection$$/import $(2)Configuration/' application/RootRecordSelectionProof.lean > "$(PROOF_DIR)/$(2).lean"
$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/$(2).olean" "$(PROOF_DIR)/$(2).lean"
endef

ROOT_RECORD_FLAGS = --include m_bus_application_layer::extended_link_layer::ExtendedLinkLayer \
	--include m_bus_application_layer::extended_link_layer::EncryptionFields \
	--include 'm_bus_application_layer::extended_link_layer::_::is_encrypted' \
	--include m_bus_application_layer::ShortTplHeader --include m_bus_core::ConfigurationField \
	--include m_bus_core::SecurityMode --include 'm_bus_core::_::is_encrypted' \
	--include 'm_bus_core::_::security_mode' --include 'm_bus_core::_::mode_specific_lower' --include 'm_bus_core::_::from_bits'

ifeq ($(PRODUCTION_ROOT_MESSAGE),1)
WIRED_MESSAGE_PROJECTION = cat tools/wired_message_decode.rs >> "$$projection/src/mbus_data.rs"; \
    python3 application/outline_application_message.py "$$projection/crates/m-bus-application-layer/src/application_message.rs" "$$projection/crates/m-bus-application-layer/src/lib.rs";
WIRED_MESSAGE_FLAGS = --start-from crate::mbus_data::proof_wired_message_decode \
    --include 'm_bus_application_layer::application_message::_::decode' \
    --include 'm_bus_application_layer::application_message::_::decode_payload' \
    --include 'm_bus_application_layer::application_message::_::proof_requires_verification' \
    --include 'm_bus_application_layer::_::proof_dispatch_message' \
    --include 'm_bus_application_layer::application_message::_::parse' \
    --include 'm_bus_application_layer::application_message::_::proof_message_route' \
    --include 'm_bus_application_layer::application_message::_::proof_message_header' \
    --include 'm_bus_application_layer::application_message::_::proof_accept_message' \
    --include 'm_bus_application_layer::application_message::_::proof_message_payload' \
    --include 'm_bus_application_layer::application_message::_::proof_payload_head' \
    --include 'm_bus_application_layer::application_message::_::short_header' \
    --include 'm_bus_application_layer::application_message::_::is_encrypted' \
    --include m_bus_application_layer::application_message::require_length \
    --include m_bus_application_layer::application_message::ApplicationPayload
ifeq ($(PRODUCTION_WIRED_MESSAGE_TOTAL),1)
WIRED_MESSAGE_PROJECTION += python3 application/outline_sitp.py "$$projection/crates/m-bus-application-layer/src/sitp.rs" "$$projection/crates/m-bus-application-layer/src/application_message.rs";
WIRED_MESSAGE_FLAGS += --include 'm_bus_application_layer::sitp::*' \
    --include m_bus_application_layer::application_message::parse_sitp \
    --include m_bus_application_layer::application_message::proof_sitp_remaining
endif
ifeq ($(PRODUCTION_WIRED_CLOCK),1)
WIRED_MESSAGE_PROJECTION += python3 application/outline_clock.py "$$projection/crates/m-bus-application-layer/src/application_message.rs";
WIRED_MESSAGE_FLAGS += --include m_bus_application_layer::application_message::parse_clock --include m_bus_application_layer::application_message::ClockOperation \
    --include m_bus_application_layer::application_message::proof_clock_operation --include m_bus_application_layer::application_message::proof_check_clock_layout \
    --include m_bus_application_layer::application_message::proof_decode_clock_value --include m_bus_application_layer::application_message::proof_strip_clock_prefix \
    --include m_bus_application_layer::application_message::proof_bad_clock_reserved --include m_bus_application_layer::application_message::proof_bad_clock_padding \
    --include m_bus_application_layer::application_message::proof_other_reserved_bytes \
    --include m_bus_application_layer::application_message::proof_parse_clock_field --include 'm_bus_application_layer::data_information::_::parse' \
    --include 'm_bus_application_layer::application_message::_::eq'
WIRED_CLOCK_PROFILE = $(if $(filter 1,$(PRODUCTION_WIRED_OMS_GEN5)),true,false)
endif
ifeq ($(PRODUCTION_WIRED_AFL),1)
WIRED_MESSAGE_PROJECTION += python3 application/project_message_transport_headers.py "$$projection/crates/m-bus-application-layer/src/lib.rs";
WIRED_MESSAGE_FLAGS += --include 'm_bus_application_layer::_::is_encrypted' \
    --include 'm_bus_application_layer::application_message::_::proof_message_short_header' \
    --include 'm_bus_application_layer::application_message::_::proof_message_long_header'
endif
endif

ROOT_TRANSPORT_FLAGS = --include 'm_bus_application_layer::_::proof_dispatch_short' \
	--include 'm_bus_application_layer::_::proof_dispatch_long' --include 'm_bus_application_layer::_::proof_identification_order' \
	--include 'm_bus_core::_::from_bytes' --include 'bitflags::*' --include m_bus_application_layer::StatusField \
	--include 'm_bus_application_layer::_::_::from_bits_truncate' --include 'm_bus_application_layer::_::_::from_bits_retain' \
	--include 'm_bus_application_layer::_::InternalBitFlags' --include 'm_bus_application_layer::_::_::bits' --include 'm_bus_application_layer::_::_::all' --include 'm_bus_application_layer::_::FLAGS' --include 'm_bus_application_layer::_::manufacturer_from_wire' \
	--include 'm_bus_application_layer::_::COUNTER_BINARY_SIGNED' --include 'm_bus_application_layer::_::COUNTER_FIXED_DATE' \
	--include 'm_bus_application_layer::_::POWER_LOW' --include 'm_bus_application_layer::_::PERMANENT_ERROR' \
	--include 'm_bus_application_layer::_::TEMPORARY_ERROR' --include 'm_bus_application_layer::_::MANUFACTURER_SPECIFIC_1' \
	--include 'm_bus_application_layer::_::MANUFACTURER_SPECIFIC_2' --include 'm_bus_application_layer::_::MANUFACTURER_SPECIFIC_3' \
	--include 'core::iter::adapters::skip::Skip' --include 'core::iter::adapters::skip::_::next' \
	--include 'core::iter::adapters::skip::_::new' --include 'core::iter::traits::iterator::Iterator::skip' --include core::mem::take

ifeq ($(PRODUCTION_WIRED_ROOT_TRANSPORT),1)
PRODUCTION_ROOT_APPLICATION ?= 1
WIRED_ROOT_TRANSPORT_FLAGS = $(ROOT_TRANSPORT_FLAGS) --opaque 'm_bus_core::proof_char_from_byte'
WIRED_ROOT_TRANSPORT_OUTLINE = python3 core/outline_manufacturer_char.py "$$projection/crates/m-bus-core/src/lib.rs";
WIRED_ROOT_TRANSPORT_PROJECT = --transport-helpers
endif

define CHECK_UNSIGNED_HEADER
sed 's/^import ProductionConsumption$$/import $(1)/' application/ProductionRawHeaderProof.lean > "$(PROOF_DIR)/RawHeaderOnFormatMessage.lean"
python3 application/project_record_len.py proof-dife "$(PROOF_DIR)/RawHeaderOnFormatMessage.lean"
$(call CHECK_FORMAT_MODULE,$(1),RawHeaderOnFormatMessage)
sed 's/^import RawHeaderOnIterator$$/import RawHeaderOnFormatMessage/' application/ProductionDifeLengthProof.lean > "$(PROOF_DIR)/DifeLengthOnFormatMessage.lean"
$(call CHECK_FORMAT_MODULE,$(1),DifeLengthOnFormatMessage)
endef

define CHECK_TYPE_C_MODULES
$(call CHECK_UNSIGNED_HEADER,$(1))
sed 's/^import FieldEncoding$$/import $(1)/' application/ProductionFieldEncodingProof.lean > "$(PROOF_DIR)/TypeCDispatchOnContext.lean"
$(call CHECK_FORMAT_MODULE,$(1),TypeCDispatchOnContext)
sed 's/^import ProductionUnsignedField$$/import $(1)/' application/ProductionUnsignedIntegerProof.lean > "$(PROOF_DIR)/TypeCReaderOnContext.lean"
$(call CHECK_FORMAT_MODULE,$(1),TypeCReaderOnContext)
sed 's/^import ProductionTypeCRecord$$/import $(1)/' application/ProductionUnsignedSelectorProof.lean > "$(PROOF_DIR)/ProductionUnsignedSelectorProof.lean"
$(call CHECK_FORMAT_MODULE,$(1),ProductionUnsignedSelectorProof)
sed 's/^import ProductionTypeCRecord$$/import $(1)/' application/ProductionUnsignedContextProof.lean > "$(PROOF_DIR)/ProductionUnsignedContextProof.lean"
$(call CHECK_FORMAT_MODULE,$(1),ProductionUnsignedContextProof)
sed 's/^import DifeLengthOnTypeC$$/import DifeLengthOnFormatMessage/' application/ProductionUnsignedAccessorProof.lean > "$(PROOF_DIR)/ProductionUnsignedAccessorProof.lean"
$(call CHECK_FORMAT_MODULE,$(1),ProductionUnsignedAccessorProof)
endef

ROOT_TYPE_C_PROJECTION = rust_source=$$("$(AENEAS_HOME)/charon" toolchain-path)/lib/rustlib/src/rust/library/core/src; \
		src="$(1)/crates/m-bus-application-layer/src"; \
		python3 application/project_unsigned_fold.py "$$src/data_information.rs" "$$rust_source"; \
		python3 application/project_unsigned_record_selector.py "$$src/data_record.rs" "$$src/value_information.rs" "$$rust_source"; \
		cat tools/wired_unsigned_integer_value.rs >> "$(1)/src/mbus_data.rs";
ROOT_TYPE_C_FLAGS = --start-from crate::mbus_data::proof_wired_unsigned_integer_value \
			--include 'm_bus_application_layer::data_record::_::unsigned_integer_value' \
			--include 'm_bus_application_layer::data_record::_::proof_parse_contextual_field' \
			--include 'm_bus_application_layer::data_record::_::uses_unsigned_integers' \
			--include 'm_bus_application_layer::data_information::_::parse_with_encoding' \
			--include 'm_bus_application_layer::data_information::_::fixed_integer_width' \
			--include m_bus_application_layer::data_information::read_unsigned_integer \
			--opaque m_bus_application_layer::data_information::proof_unsigned_integer_float \
			--include 'core::iter::traits::double_ended::DoubleEndedIterator::rfold'
ifeq ($(PRODUCTION_WIRED_TYPE_C),1)
WIRED_TYPE_C_PROJECTION = $(call ROOT_TYPE_C_PROJECTION,$$projection)
WIRED_TYPE_C_FLAGS = $(ROOT_TYPE_C_FLAGS)
endif
ifeq ($(PRODUCTION_WIRELESS_TYPE_C_TRAVERSAL),1)
WIRELESS_TYPE_C_PROJECTION = $(call ROOT_TYPE_C_PROJECTION,$$scratch)
WIRELESS_TYPE_C_FLAGS = $(ROOT_TYPE_C_FLAGS)
endif

WIRED_TRAVERSALS := wired-legacy-extensions-first wired-legacy-plaintext-first \
                    wired-gen5-extensions-first wired-gen5-plaintext-first

.PHONY: production-wired-type-c-matrix $(WIRED_TRAVERSALS)
production-wired-type-c-matrix: $(WIRED_TRAVERSALS)

.PHONY: production-parser-traversal-matrix profile-traversal
PARSER_PROFILE_TARGET := $(if $(filter 1,$(PARSER_COVERAGE)),profile-coverage,production-wired-type-c-traversal)
production-parser-traversal-matrix: PARSER_PROFILE_TARGET := profile-traversal
production-parser-traversal-matrix: $(WIRED_TRAVERSALS)

$(WIRED_TRAVERSALS):
	LEAN_PATH="$(PROOF_DIR)/$@:$$LEAN_PATH" $(MAKE) $(PARSER_PROFILE_TARGET) \
		PRODUCTION_PARSER_ROOT="$(or $(PRODUCTION_PARSER_ROOT),$(abspath ..))" \
		PROOF_DIR="$(PROOF_DIR)/$@" \
		PRODUCTION_WIRED_OMS_GEN5=$(if $(filter wired-gen5-%,$@),1,0) \
		PLAINTEXT_FIRST=$(if $(filter %-plaintext-first,$@),1,0)

.PHONY: production-parser-coverage profile-coverage wireless-coverage observer-coverage coverage-report
production-parser-coverage:
	$(MAKE) production-wired-type-c-matrix PARSER_COVERAGE=1

define CHECK_COVERAGE
	(printf 'import %s\n' Lean $(1); cat tools/ProofCoverage.lean; echo 'run_cmd reportProofCoverage') | \
		$(CHECK) --stdin > "$(PROOF_DIR)/references.tsv" || { cat "$(PROOF_DIR)/references.tsv"; exit 1; }
endef

profile-traversal: production-wired-type-c-traversal
	LEAN_PATH="$(PROOF_DIR)/wireless:$$LEAN_PATH" $(MAKE) $(if $(filter 1,$(PARSER_COVERAGE)),wireless-coverage,production-wireless-type-c-traversal) \
		PROOF_DIR="$(PROOF_DIR)/wireless" PRODUCTION_WIRELESS_OMS_GEN5=$(PRODUCTION_WIRED_OMS_GEN5)

profile-coverage: profile-traversal
	$(call CHECK_COVERAGE,ProductionWiredParseAndTraverseProof ProductionUnsignedAccessorProof)
	LEAN_PATH="$(PROOF_DIR)/observers:$$LEAN_PATH" $(MAKE) observer-coverage \
		PROOF_DIR="$(PROOF_DIR)/observers" PRODUCTION_SENSOR_OMS=$(PRODUCTION_WIRED_OMS_GEN5) \
		PRODUCTION_APPLICATION_CRATE="$(PRODUCTION_PARSER_ROOT)/crates/m-bus-application-layer"
	$(MAKE) coverage-report

COVERAGE_CRATES := m-bus-parser m-bus-core m-bus-application-layer wired-mbus-link-layer wireless-mbus-link-layer

coverage-report: tools
	@set -e; source_dir=$$(mktemp -d "$(PROOF_DIR)/inventory.XXXXXX"); trap 'rm -rf "$$source_dir"' EXIT; \
		tar -xf "$(PROOF_DIR)/original.tar" -C "$$source_dir"; \
		toolchain=$$("$(AENEAS_HOME)/charon" toolchain-path); \
		(cd "$$source_dir" && cargo "+$$(basename "$$toolchain")" -Z unstable-options doc --locked \
			--lib --no-deps --document-private-items --output-format json --target-dir target \
			$(addprefix -p ,$(COVERAGE_CRATES)) \
			$(if $(filter 1,$(PRODUCTION_WIRED_OMS_GEN5)),--features m-bus-parser/oms-gen5) \
			$(if $(filter 1,$(PLAINTEXT_FIRST)),--features m-bus-parser/plaintext-before-extension)); \
		python3 tools/function_coverage.py "$(PROOF_DIR)" "$$source_dir" $(COVERAGE_CRATES)

observer-coverage: production-vif-observers
	$(call CHECK_COVERAGE,ProductionVifObserversProof)

.PHONY: production-wireless-handoff
production-wireless-handoff:
	$(MAKE) production-wireless-root-link PRODUCTION_WIRELESS_ROOT_MESSAGE_TOTAL=1 \
		PRODUCTION_PARSER_ROOT="$(or $(PRODUCTION_PARSER_ROOT),$(abspath ..))"

.PHONY: production-wireless-type-c-traversal
production-wireless-type-c-traversal:
	$(MAKE) production-wireless-root-link PRODUCTION_WIRELESS_TYPE_C_TRAVERSAL=1 \
		PRODUCTION_PARSER_ROOT="$(or $(PRODUCTION_PARSER_ROOT),$(abspath ..))"

wireless-coverage: production-wireless-type-c-traversal
	$(call CHECK_COVERAGE,ProductionWirelessParseAndTraverseProof ProductionUnsignedAccessorProof ProductionWirelessNoTransportProof)

.PHONY: production-wired-type-c-traversal
production-wired-type-c-traversal:
	$(MAKE) production-wired-type-c PRODUCTION_WIRED_TYPE_C_TRAVERSAL=1 \
		PRODUCTION_WIRED_CLOCK=1 PRODUCTION_WIRED_MESSAGE_TOTAL=1 PRODUCTION_WIRED_NESTED_ELL=1

.PHONY: production-wired-type-c
production-wired-type-c:
	$(MAKE) production-wired-root PRODUCTION_WIRED_TYPE_C=1 PRODUCTION_WIRED_VARIABLE_INTEGER=1 PRODUCTION_WIRED_ROOT_TRANSPORT=1

.PHONY: production-wired-root
production-wired-root: $(if $(filter 1,$(PRODUCTION_ROOT_APPLICATION)),oms-ci-service oms-direction-table) $(if $(filter 1,$(PRODUCTION_WIRED_INTEGER_VALUES)),integer-wire-math) $(if $(filter 1,$(PRODUCTION_WIRED_FORMAT)),crc-polynomial) trusted-rust-std-model $(if $(filter 1,$(PRODUCTION_ROOT_APPLICATION)),wire-bytes) $(if $(filter 1,$(PRODUCTION_WIRED_FIELD_DECODING)),record-field-width)
	@test "$(PRODUCTION_WIRED_AFL)" != 1 || test "$(PRODUCTION_ROOT_APPLICATION)$(PRODUCTION_WIRED_ROOT_TRANSPORT)" = 11
	@test "$(PRODUCTION_WIRED_MESSAGE_TOTAL)" != 1 || test "$(PRODUCTION_WIRED_AFL)$(PRODUCTION_ROOT_MESSAGE)$(PRODUCTION_WIRED_FORMAT)" = 111
	@test "$(PRODUCTION_WIRED_ROOT_TRANSPORT)" != 1 || test "$(PRODUCTION_ROOT_APPLICATION)" = 1
	@test -n "$(PRODUCTION_PARSER_ROOT)" || { echo 'Set PRODUCTION_PARSER_ROOT to the production repository'; exit 1; }
	@set -e; projection=$$(mktemp -d "$(PROOF_DIR)/wired-root-source.XXXXXX"); \
		git -C "$(PRODUCTION_PARSER_ROOT)" archive --output="$$projection/product.tar" HEAD; \
		tar -xf "$$projection/product.tar" -C "$$projection"; \
		python3 tools/project_wired_root.py "$$projection/src/mbus_data.rs" "$$projection/crates/m-bus-application-layer/src/lib.rs"; \
		$(WIRED_ROOT_TRANSPORT_OUTLINE) $(call ROOT_APPLICATION_PROJECTION,$$projection,$(WIRED_ROOT_TRANSPORT_PROJECT)) $(WIRED_MESSAGE_PROJECTION) $(WIRED_AFL_PROJECTION) $(WIRED_DECRYPT_PROJECTION) $(WIRED_MODE13_PROJECTION) $(WIRED_FORMAT_PROJECTION) $(WIRED_COMPACT_PROJECTION) $(WIRED_ITERATOR_PROJECTION) $(WIRED_VALUE_PROJECTION) $(WIRED_FIELD_PROJECTION) $(WIRED_TYPE_C_PROJECTION) \
		$(if $(filter 1,$(PARSER_COVERAGE)),cp "$$projection/product.tar" "$(PROOF_DIR)/original.tar";) \
		$(call COVERAGE_SOURCE,$$projection) \
		cd "$$projection"; \
		$(CHARON) --start-from '{impl core::convert::TryFrom for crate::mbus_data::MbusData}::try_from' \
			--start-from 'crate::mbus_data::_::parse_strict_wired_afl' \
			--opaque 'crate::mbus_data::{impl core::convert::TryFrom<_> for crate::mbus_data::MbusData<wireless_mbus_link_layer::WirelessFrame>}::try_from' \
			$(ROOT_RECORD_FLAGS) --include m_bus_application_layer::UserDataBlock --include m_bus_application_layer::DataRecords \
			--include m_bus_application_layer::LongTplHeader --include m_bus_application_layer::parse_data_records \
			--include 'm_bus_application_layer::_::new' --include 'm_bus_application_layer::_::with_wire_order' \
			$(WIRED_TYPE_C_FLAGS) $(WIRED_VALUE_FLAGS) $(WIRED_ITERATOR_FLAGS) $(WIRED_FORMAT_FLAGS) $(WIRED_MESSAGE_FLAGS) $(WIRED_ROOT_OPTION_FLAGS) $(WIRED_ROOT_TRANSPORT_FLAGS) $(ROOT_APPLICATION_FLAGS) $(WIRED_AFL_FLAGS) $(WIRED_DECRYPT_START) $(WIRED_DECRYPT_FLAGS) $(WIRED_MODE13_FLAGS) $(WIRED_NESTED_ELL_FLAGS) --opaque m_bus_application_layer --opaque wireless_mbus_link_layer \
			--include 'wired_mbus_link_layer::*' --include 'm_bus_core::*' \
			--dest-file "$(PROOF_DIR)/$(WIRED_ROOT_LLBC)" -- --lib --locked $(WIRED_ROOT_FEATURES)
ifeq ($(PRODUCTION_WIRED_FORMAT),1)
	python3 tools/lower_slice_metadata.py wired-compact-and-format "$(PROOF_DIR)/$(WIRED_ROOT_LLBC)" "$(PROOF_DIR)/wired_root_assembly.llbc"
endif
	$(EXTRACT) "$(PROOF_DIR)/wired_root_assembly.llbc"
	python3 application/model_application_slice_first.py "$(PROOF_DIR)/WiredRootAssembly.lean"
	python3 wired/model_wired_std.py "$(PROOF_DIR)/WiredRootAssembly.lean" "$$("$(AENEAS_HOME)/charon" toolchain-path)/lib/rustlib/src/rust/library/core/src" $(WIRED_NESTED_ELL_STD)
ifeq ($(PRODUCTION_WIRED_TYPE_C),1)
	python3 tools/normalize_type_c_rfold.py "$(PROOF_DIR)/WiredRootAssembly.lean"
	python3 application/link_field_externals.py --wired-unsigned-float "$(PROOF_DIR)/WiredRootAssembly.lean" application/UnsignedFieldFloat.lean
endif
ifeq ($(PRODUCTION_WIRED_FORMAT),1)
	$(CHECK) -R application -o "$(PROOF_DIR)/TrustedCompactMetadata.olean" application/TrustedCompactMetadata.lean
	awk '{ print } /^public import TrustedRustStdModel$$/ { print "public import TrustedCompactMetadata"; imports++ } END { if (imports != 1) exit 1 }' \
		"$(PROOF_DIR)/WiredRootAssembly.lean" > "$(PROOF_DIR)/WiredRootAssembly.lean.tmp"
	mv "$(PROOF_DIR)/WiredRootAssembly.lean.tmp" "$(PROOF_DIR)/WiredRootAssembly.lean"
	python3 application/model_format_padding.py "$(PROOF_DIR)/WiredRootAssembly.lean" "$$("$(AENEAS_HOME)/charon" toolchain-path)/lib/rustlib/src/rust/library/core/src"
endif
ifeq ($(PRODUCTION_WIRED_DESCRIPTORS),1)
	python3 application/project_record_split.py model-root "$(PROOF_DIR)/WiredRootAssembly.lean"
	python3 application/model_slice_ascii.py "$(PROOF_DIR)/WiredRootAssembly.lean" "$$("$(AENEAS_HOME)/charon" toolchain-path)/lib/rustlib/src/rust/library/core/src"
endif
ifneq ($(filter 1,$(PRODUCTION_WIRED_RECORDS) $(PRODUCTION_WIRED_DESCRIPTORS)),)
	python3 application/link_field_externals.py --assume-only "$(PROOF_DIR)/WiredRootAssembly.lean" application/production-bcd/BcdExternals.lean
endif
ifeq ($(PRODUCTION_WIRED_FIELD_DECODING),1)
	python3 wired/model_record_field_std.py "$(PROOF_DIR)/WiredRootAssembly.lean"
endif
ifeq ($(PRODUCTION_WIRED_INTEGER_VALUES),1)
	python3 application/link_field_externals.py --wired-integers "$(PROOF_DIR)/WiredRootAssembly.lean" application/production-integer/IntegerExternals.lean
endif
ifeq ($(PRODUCTION_WIRED_BCD_VALUES),1)
	python3 application/link_field_externals.py --wired-bcd "$(PROOF_DIR)/WiredRootAssembly.lean" application/production-bcd/BcdExternals.lean
	python3 application/link_field_externals.py --real32 "$(PROOF_DIR)/WiredRootAssembly.lean" application/production-field/FloatExternals.lean
endif
ifeq ($(PRODUCTION_WIRED_ROOT_TRANSPORT),1)
	sed -e 's/^public import ManufacturerDirect.Types$$/public import Aeneas/' \
	    -e 's/m_bus_application_layer/m_bus_parser/g' core/ManufacturerExternals.lean > "$(PROOF_DIR)/WiredRootManufacturerExternals.lean"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/WiredRootManufacturerExternals.olean" "$(PROOF_DIR)/WiredRootManufacturerExternals.lean"
	python3 wireless/link_manufacturer_model.py "$(PROOF_DIR)/WiredRootAssembly.lean" \
	    "$(PROOF_DIR)/WiredRootAssembly.lean.tmp" WiredRootManufacturerExternals
	mv "$(PROOF_DIR)/WiredRootAssembly.lean.tmp" "$(PROOF_DIR)/WiredRootAssembly.lean"
	python3 application/model_application_skip.py "$(PROOF_DIR)/WiredRootAssembly.lean" --parser-root
endif
ifeq ($(PRODUCTION_WIRED_AFL),1)
	python3 application/model_fixed_chunks.py "$(PROOF_DIR)/WiredRootAssembly.lean" --parser-root
endif
ifeq ($(PRODUCTION_WIRED_DECRYPT),1)
	python3 core/model_char_cast.py "$(PROOF_DIR)/WiredRootAssembly.lean" --parser-root
endif
	$(CHECK) -Dlinter.style.nameCheck=false -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/WiredRootAssembly.olean" "$(PROOF_DIR)/WiredRootAssembly.lean"
ifeq ($(PRODUCTION_WIRED_TYPE_C),1)
	$(call CHECK_TYPE_C_MODULES,WiredRootAssembly)
endif
ifneq ($(PRODUCTION_WIRED_TYPE_C)$(PRODUCTION_WIRED_TYPE_C_TRAVERSAL),1)
ifneq ($(filter 1,$(PRODUCTION_WIRED_CLOCK) $(PRODUCTION_WIRED_BCD_VALUES)),)
	sed -e 's/^import FieldDecode$$/import WiredRootAssembly/' -e 's/ WP m_bus_application_layer/ WP m_bus_parser.m_bus_application_layer/' application/CalendarWireValues.lean > "$(PROOF_DIR)/CalendarOnWiredExtent.lean"
	$(call CHECK_FORMAT_MODULE,WiredRootAssembly,CalendarOnWiredExtent)
	sed -e 's/^import CalendarOnProductionFields$$/import CalendarOnWiredExtent/' \
	    -e 's/core.slice.Slice.first, wire/core.slice.Slice.first, TrustedRustStdModel.sliceFirst, wire/g' \
	    -e 's/ WP m_bus_application_layer/ WP m_bus_parser.m_bus_application_layer/' \
	    application/production-field/ProductionCalendarProof.lean > "$(PROOF_DIR)/CalendarProofOnWiredExtent.lean"
	$(call CHECK_FORMAT_MODULE,WiredRootAssembly,CalendarProofOnWiredExtent)
endif
ifeq ($(PRODUCTION_WIRED_CLOCK),1)
	sed 's/^import ProductionMessagePublic$$/import WiredRootAssembly/' application/ProductionClockCoreProof.lean > "$(PROOF_DIR)/WiredClockProof.lean"
	$(call CHECK_FORMAT_MODULE,WiredRootAssembly,WiredClockProof)
	sed 's/^def omsGen5 := false$$/def omsGen5 := $(WIRED_CLOCK_PROFILE)/' wired/ProductionWiredClockProof.lean > "$(PROOF_DIR)/ProductionWiredClockProof.lean"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/ProductionWiredClockProof.olean" "$(PROOF_DIR)/ProductionWiredClockProof.lean"
endif
	$(call CHECK_ROOT_RECORD_SELECTION,WiredRootAssembly,WiredRootRecordSelection)
	$(CHECK) -R wired -o "$(PROOF_DIR)/ProductionWiredRootProof.olean" wired/ProductionWiredRootProof.lean
	set -e; for spec in ProductionWiredChecksumProof:WiredRootChecksumProof ProductionShortFrameProof:WiredRootShortProof ProductionWiredProof:WiredRootLinkProof; do \
		source=$$(printf '%s' "$$spec" | cut -d: -f1); target=$$(printf '%s' "$$spec" | cut -d: -f2); \
		sed -e 's/^import ProductionWired$$/import WiredRootAssembly/' \
			-e 's/^import ProductionWiredChecksumProof$$/import WiredRootChecksumProof/' \
			-e 's/^import ProductionShortFrameProof$$/import WiredRootShortProof/' \
			-e 's/wired_mbus_link_layer\.m_bus_core/m_bus_core/g' \
			-e 's/wired_mbus_link_layer\.core/m_bus_parser.core/g' \
			-e 's/^open Aeneas /open m_bus_parser Aeneas /' \
			"wired/$$source.lean" > "$(PROOF_DIR)/$$target.lean"; \
		$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/$$target.olean" "$(PROOF_DIR)/$$target.lean"; \
	done
	$(CHECK) -R wired -o "$(PROOF_DIR)/ProductionWiredRootLinkProof.olean" wired/ProductionWiredRootLinkProof.lean
	$(CHECK) -R wired -o "$(PROOF_DIR)/ProductionWiredStdProof.olean" wired/ProductionWiredStdProof.lean
ifeq ($(PRODUCTION_ROOT_APPLICATION),1)
	sed -e 's/^import ProductionApplicationEntry$$/import WiredRootAssembly/' $(WIRED_RESET_PROOF) \
		-e 's/^open Aeneas /open m_bus_parser Aeneas /' \
		-e 's/ WP m_bus_application_layer/ WP m_bus_parser.m_bus_application_layer/' \
		-e 's/m_bus_application_layer\.m_bus_core/m_bus_parser.m_bus_core/g' \
		-e 's/m_bus_application_layer\.core/m_bus_parser.core/g' \
		application/ProductionApplicationEntryProof.lean > "$(PROOF_DIR)/WiredProductionApplicationEntryProof.lean"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/WiredProductionApplicationEntryProof.olean" "$(PROOF_DIR)/WiredProductionApplicationEntryProof.lean"
	sed -e 's/^import ProductionApplicationEntryProof$$/import WiredProductionApplicationEntryProof/' \
		-e 's/^open Aeneas /open m_bus_parser Aeneas /' \
		application/ProductionApplicationStrictCompatibilityProof.lean > "$(PROOF_DIR)/WiredApplicationStrictCompatibilityProof.lean"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/WiredApplicationStrictCompatibilityProof.olean" "$(PROOF_DIR)/WiredApplicationStrictCompatibilityProof.lean"
	$(CHECK) -R wired -o "$(PROOF_DIR)/ProductionWiredApplicationComposition.olean" wired/ProductionWiredApplicationComposition.lean
	$(CHECK) -R wired -o "$(PROOF_DIR)/ProductionWiredStdApplicationProof.olean" wired/ProductionWiredStdApplicationProof.lean
	$(CHECK) -R wired -o "$(PROOF_DIR)/ProductionWiredPayloadProof.olean" wired/ProductionWiredPayloadProof.lean
	$(CHECK) -R application -o "$(PROOF_DIR)/ProductionCiRecognitionProof.olean" application/ProductionCiRecognitionProof.lean
	$(CHECK) -R wired wired/ProductionWiredUnsupportedControlProof.lean
	$(CHECK) -R wired -o "$(PROOF_DIR)/ProductionWiredStrictCompatibilityProof.olean" wired/ProductionWiredStrictCompatibilityProof.lean
	sed -e 's/^import ProductionApplicationEntry$$/import WiredProductionApplicationEntryProof/' \
		-e 's/^open Aeneas /open m_bus_parser Aeneas /' \
		application/ProductionResetSubcodeProof.lean > "$(PROOF_DIR)/WiredResetSubcode.lean"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/WiredResetSubcode.olean" "$(PROOF_DIR)/WiredResetSubcode.lean"
	$(CHECK) -R wired wired/ProductionWiredResetProof.lean
	$(CHECK) -R wired -o "$(PROOF_DIR)/ProductionWiredClearRecordsProof.olean" wired/ProductionWiredClearRecordsProof.lean
ifeq ($(PRODUCTION_WIRED_RECORDS),1)
	sed 's/^import ProductionConsumption$$/import WiredRootAssembly/' application/ProductionRecordCursorProof.lean > "$(PROOF_DIR)/WiredRecordCursorProof.lean"
	$(call CHECK_FORMAT_MODULE,WiredRootAssembly,WiredRecordCursorProof)
	$(CHECK) -R wired -o "$(PROOF_DIR)/ProductionWiredRecordIteratorProof.olean" wired/ProductionWiredRecordIteratorProof.lean
endif
	sed -e 's/^import ApplicationEntry$$/import WiredRootAssembly/' \
		-e 's/m_bus_application_layer\.m_bus_core/m_bus_core/g' \
		-e 's/^open Aeneas /open m_bus_parser Aeneas /' \
		application/ExtendedLinkProof.lean > "$(PROOF_DIR)/WiredRootExtendedLinkProof.lean"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/WiredRootExtendedLinkProof.olean" "$(PROOF_DIR)/WiredRootExtendedLinkProof.lean"
	$(call CHECK_ROOT_ELL_II,WiredProductionApplicationEntryProof,WiredRootExtendedLinkProof,WiredRootEllIi)
ifeq ($(PRODUCTION_WIRED_NESTED_ELL),1)
	$(CHECK) -R application -o "$(PROOF_DIR)/ProductionNestedEllDispatchProof.olean" application/ProductionNestedEllDispatchProof.lean
	$(CHECK) -R wired -o "$(PROOF_DIR)/ProductionWiredNestedEllProof.olean" wired/ProductionWiredNestedEllProof.lean
	$(CHECK) -R wired wired/ProductionWiredNestedRoutingProof.lean
endif
	sed -e 's/^import ProductionPublicDispatchProof$$/import WiredRootEllIiPublic/' \
		-e 's/^open Aeneas /open m_bus_parser Aeneas /' \
		-e 's/m_bus_application_layer\.m_bus_core/m_bus_parser.m_bus_core/g' \
		application/ProductionSelectProof.lean > "$(PROOF_DIR)/WiredSelectApplicationProof.lean"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/WiredSelectApplicationProof.olean" "$(PROOF_DIR)/WiredSelectApplicationProof.lean"
	$(CHECK) -R wired wired/ProductionWiredSelectProof.lean
ifeq ($(PRODUCTION_WIRED_ROOT_TRANSPORT),1)
	python3 wireless/project_transport_proofs.py "$(PROOF_DIR)" --wired
	set -e; for target in WiredTransportStatusProof WiredShortApplicationProof WiredShortIteratorProof \
	    WiredLongIdentificationProof WiredLongDeviceProof WiredLongManufacturerSemantics \
	    WiredLongManufacturerOrderProof WiredLongManufacturerWireProof WiredLongApplicationProof; do \
	    $(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/$$target.olean" "$(PROOF_DIR)/$$target.lean"; \
	done
	sed -e 's/^import WirelessShortApplicationProof$$/import WiredShortApplicationProof/' \
	    -e 's/^import WirelessRootRecordSelectionConfiguration$$/import WiredRootRecordSelectionConfiguration/' \
	    application/ProductionTransportPayloadProof.lean > "$(PROOF_DIR)/WiredTransportPayloadProof.lean"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/WiredTransportPayloadProof.olean" "$(PROOF_DIR)/WiredTransportPayloadProof.lean"
	$(CHECK) -R wired -o "$(PROOF_DIR)/ProductionWiredTransportPayloadProof.olean" wired/ProductionWiredTransportPayloadProof.lean
ifeq ($(PRODUCTION_WIRED_AFL),1)
	python3 core/reuse_production_afl_proofs.py core/AflControlsProof.lean core/AflHeaderProof.lean "$(PROOF_DIR)"
	set -e; for target in ProductionAflControlsProof ProductionAflHeaderProof; do \
	    sed -e 's/^import ProductionAuthEntry$$/import WiredRootAssembly/' \
	        -e 's/^open Aeneas /open m_bus_parser Aeneas /' \
	        -e 's/m_bus_application_layer\.m_bus_core/m_bus_parser.m_bus_core/g' \
	        "$(PROOF_DIR)/$$target.lean" > "$(PROOF_DIR)/$$target.tmp"; \
	    mv "$(PROOF_DIR)/$$target.tmp" "$(PROOF_DIR)/$$target.lean"; \
	    $(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/$$target.olean" "$(PROOF_DIR)/$$target.lean"; \
	done
	set -e; for spec in core/ConfigurationModeProof:WiredAflModeProof \
	    application/ProductionAuthenticationProof:WiredAuthenticationProof \
	    application/ProductionAflFinishProof:WiredAflFinishProof \
	    application/ProductionAflNestedProof:WiredAflNestedProof \
	    application/ProductionAflShortProof:WiredAflShortProof \
	    application/ProductionAflLongProof:WiredAflLongProof; do \
	    source=$${spec%:*}; target=$${spec#*:}; \
	    sed -e 's/^open Aeneas /open m_bus_parser Aeneas /' \
	        -e 's/^import Configuration$$/import WiredRootAssembly/' \
	        -e 's/^import ProductionAuthApplicationDispatchProof$$/import WiredProductionApplicationEntryProof/' \
	        -e 's/^import ProductionAflModeProof$$/import WiredAflModeProof/' \
	        -e 's/^import ProductionAuthenticationProof$$/import WiredAuthenticationProof/' \
	        -e 's/^import ProductionAuthPublicDispatchProof$$/import WiredRootEllIiPublic/' \
	        -e 's/^import ProductionAflFinishProof$$/import WiredAflFinishProof/' \
	        -e 's/^import ProductionAflNestedProof$$/import WiredAflNestedProof/' \
	        -e 's/^import AflShortIteratorProof$$/import WiredShortIteratorProof/' \
	        -e 's/^import AflLongApplicationProof$$/import WiredLongApplicationProof/' \
	        "$$source.lean" > "$(PROOF_DIR)/$$target.lean"; \
	    $(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/$$target.olean" "$(PROOF_DIR)/$$target.lean"; \
	done
	$(CHECK) -R wired -o "$(PROOF_DIR)/ProductionWiredAflProof.olean" wired/ProductionWiredAflProof.lean
	$(CHECK) -R wired -o "$(PROOF_DIR)/ProductionWiredAflCiphertextProof.olean" wired/ProductionWiredAflCiphertextProof.lean
ifeq ($(PRODUCTION_WIRED_MODE13),1)
	set -e; targets=$$(python3 tools/reuse_wired_mode13_proofs.py . "$(PROOF_DIR)"); \
	for target in $$targets; do \
	    $(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/$$target.olean" "$(PROOF_DIR)/$$target.lean"; \
	done
	$(CHECK) -R wired -o "$(PROOF_DIR)/ProductionWiredMode13Proof.olean" wired/ProductionWiredMode13Proof.lean
endif
ifeq ($(PRODUCTION_WIRED_DECRYPT),1)
	set -e; for source in ProductionTplDecryptProof ShortTplDispatcherProof ShortTplMode5Proof; do \
	    sed -e 's/^import ProductionTplDecrypt$$/import WiredRootAssembly/' \
	        -e 's/^import ProductionShortTplDecrypt$$/import WiredRootAssembly/' \
	        -e 's/^open Aeneas /open m_bus_parser Aeneas /' \
	        -e 's/m_bus_application_layer\.m_bus_core/m_bus_parser.m_bus_core/g' \
	        -e 's/m_bus_application_layer\.core/m_bus_parser.core/g' \
	        -e 's/_root_\.m_bus_application_layer/_root_.m_bus_parser.m_bus_application_layer/g' \
	        "application/$$source.lean" > "$(PROOF_DIR)/Wired$$source.lean"; \
	    $(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/Wired$$source.olean" "$(PROOF_DIR)/Wired$$source.lean"; \
	done
	set -e; targets=$$(python3 tools/reuse_wired_decrypt_proofs.py core "$(PROOF_DIR)"); \
	for target in $$targets; do \
	    $(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/$$target.olean" "$(PROOF_DIR)/$$target.lean"; \
	done
	$(CHECK) -R application -o "$(PROOF_DIR)/AflWorkerDispatchOnWired.olean" application/ProductionAflWorkerDispatchProof.lean
	sed 's/^import RootWirelessManufacturerSemantics$$/import WiredLongManufacturerSemantics/' \
	    core/WireManufacturerEncodeProof.lean > "$(PROOF_DIR)/WireManufacturerEncodeOnWired.lean"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/WireManufacturerEncodeOnWired.olean" "$(PROOF_DIR)/WireManufacturerEncodeOnWired.lean"
	sed -e 's/^import WireManufacturerEncodeOnWireless$$/import WireManufacturerEncodeOnWired/' \
	    -e 's/^import WirelessMode10SetupProof$$/import WiredMode10SetupProof/' \
	    core/Mode10WireIdentityProof.lean > "$(PROOF_DIR)/Mode10WireIdentityOnWired.lean"
	$(CHECK) -R "$(PROOF_DIR)" "$(PROOF_DIR)/Mode10WireIdentityOnWired.lean"
	$(CHECK) -R wired wired/ProductionWiredAflDecryptProof.lean
	sed -e 's/^import ProductionDecrypt$$/import WiredRootAssembly/' -e 's/^open Aeneas /open m_bus_parser Aeneas /' \
	    core/ProductionDecryptProof.lean > "$(PROOF_DIR)/WiredGenericDecryptProof.lean"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/WiredGenericDecryptProof.olean" "$(PROOF_DIR)/WiredGenericDecryptProof.lean"
	sed -e 's/^import Mode5Iv$$/import WiredRootAssembly/' -e 's/^open Aeneas /open m_bus_parser Aeneas /' \
	    core/Mode5IvAssemblyProof.lean > "$(PROOF_DIR)/WiredMode5IvAssembly.lean"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/WiredMode5IvAssembly.olean" "$(PROOF_DIR)/WiredMode5IvAssembly.lean"
	$(CHECK) -R wired -o "$(PROOF_DIR)/ProductionWiredMode5Proof.olean" wired/ProductionWiredMode5Proof.lean
	$(CHECK) -R wired wired/ProductionWiredMode5IvProof.lean
	$(CHECK) -R wired wired/ProductionWiredUnsupportedSecurityProof.lean
endif
	$(CHECK) -R application -o "$(PROOF_DIR)/ProductionAflCommandReturnProof.olean" application/ProductionAflCommandReturnProof.lean
	$(CHECK) -R wired -o "$(PROOF_DIR)/ProductionWiredAflCommandsProof.olean" wired/ProductionWiredAflCommandsProof.lean
	set -e; for phase in Response Counter Semantic; do \
	    target=WiredAflFixed$${phase}Proof; \
	    sed -e 's/^open Aeneas /open m_bus_parser Aeneas /' \
	        -e 's/m_bus_application_layer\.m_bus_core/m_bus_parser.m_bus_core/g' \
	        -e 's/m_bus_application_layer\.core/m_bus_parser.core/g' \
	        -e 's/_root_\.m_bus_application_layer/_root_.m_bus_parser.m_bus_application_layer/g' \
	        -e 's/^import ProductionPublicDispatchProof$$/import WiredRootEllIiPublic/' \
	        -e 's/^import ProductionLongIdentification$$/import WiredLongIdentificationProof/' \
	        -e 's/^import ProductionShortTransportStatus$$/import WiredTransportStatusProof/' \
	        -e 's/^import ProductionFixedResponseProof$$/import WiredAflFixedResponseProof/' \
	        -e 's/^import ProductionFixedCounterProof$$/import WiredAflFixedCounterProof/' \
	        "application/ProductionFixed$${phase}Proof.lean" > "$(PROOF_DIR)/$$target.lean"; \
	    $(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/$$target.olean" "$(PROOF_DIR)/$$target.lean"; \
	done
	$(CHECK) -R application -o "$(PROOF_DIR)/ProductionAflFixedReturnProof.olean" application/ProductionAflFixedReturnProof.lean
	$(CHECK) -R wired -o "$(PROOF_DIR)/ProductionWiredAflFixedProof.olean" wired/ProductionWiredAflFixedProof.lean
ifeq ($(PRODUCTION_WIRED_NESTED_ELL),1)
	$(CHECK) -R application -o "$(PROOF_DIR)/ProductionEnvelopeReturnProof.olean" application/ProductionEnvelopeReturnProof.lean
	$(CHECK) -R wired -o "$(PROOF_DIR)/ProductionWiredEnvelopeReturnProof.olean" wired/ProductionWiredEnvelopeReturnProof.lean
	$(CHECK) -R application -o "$(PROOF_DIR)/ProductionMessageReturnProof.olean" application/ProductionMessageReturnProof.lean
	$(CHECK) -R wired -o "$(PROOF_DIR)/ProductionWiredMessageReturnProof.olean" wired/ProductionWiredMessageReturnProof.lean
endif
endif
endif
ifeq ($(PRODUCTION_ROOT_MESSAGE),1)
	sed -e 's/^import ProductionMessagePublic$$/import WiredRootAssembly/' \
		-e 's/^open Aeneas /open m_bus_parser Aeneas /' \
		application/ProductionMessageProof.lean > "$(PROOF_DIR)/WiredMessageProof.lean"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/WiredMessageProof.olean" "$(PROOF_DIR)/WiredMessageProof.lean"
	sed -e 's/^import ProductionMessageProof$$/import WiredMessageProof/' \
		-e 's/^import ProductionMessageDispatchProof$$/import WiredProductionApplicationEntryProof/' \
		-e 's/^import ProductionMessageStdProof$$/import WiredRootEllIiPublic/' \
		-e 's/^open Aeneas /open m_bus_parser Aeneas /' \
		-e 's/m_bus_application_layer[.]core[.]slice/m_bus_parser.core.slice/g' \
		application/ProductionMessagePublicProof.lean > "$(PROOF_DIR)/WiredMessagePublicProof.lean"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/WiredMessagePublicProof.olean" "$(PROOF_DIR)/WiredMessagePublicProof.lean"
ifeq ($(PRODUCTION_WIRED_AFL),1)
	$(CHECK) -R wired wired/ProductionWiredAflMessageProof.lean
	sed -e 's/^import ShortTransportStatusProof$$/import WiredTransportStatusProof/' \
	    -e 's/^open Aeneas /open m_bus_parser Aeneas /' \
	    -e 's/m_bus_application_layer\.m_bus_core/m_bus_parser.m_bus_core/g' \
	    -e 's/m_bus_application_layer\.core/m_bus_parser.core/g' \
	    -e 's/_root_\.m_bus_application_layer/_root_.m_bus_parser.m_bus_application_layer/g' \
	    application/ShortTransportHeaderProof.lean > "$(PROOF_DIR)/WiredMessageShortTransportHeader.lean"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/WiredMessageShortTransportHeader.olean" "$(PROOF_DIR)/WiredMessageShortTransportHeader.lean"
	sed -e 's/^import ProductionMessagePublicProof$$/import WiredMessagePublicProof/' \
	    -e 's/^import MessageShortTransportHeader$$/import WiredMessageShortTransportHeader/' \
	    -e 's/^import MessageConfigurationProtection$$/import WiredRootRecordSelectionConfiguration/' \
	    -e 's/^import MessageIdentificationProof$$/import WiredLongIdentificationProof/' \
	    -e 's/^import MessageManufacturerProof$$/import WiredLongManufacturerSemantics/' \
	    -e 's/^import MessageDeviceProof$$/import WiredLongDeviceProof/' \
	    -e 's/^open Aeneas /open m_bus_parser Aeneas /' \
	    -e 's/m_bus_application_layer\.m_bus_core/m_bus_parser.m_bus_core/g' \
	    application/ProductionMessageTransportProof.lean > "$(PROOF_DIR)/WiredMessageTransportProof.lean"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/WiredMessageTransportProof.olean" "$(PROOF_DIR)/WiredMessageTransportProof.lean"
	$(CHECK) -R application -o "$(PROOF_DIR)/MessageExactOnWired.olean" application/ProductionMessageExactProof.lean
	$(call CHECK_WIRE_CONTROL,Wired,$(WIRED_CLOCK_PROFILE))
	$(CHECK) -R wired -o "$(PROOF_DIR)/ProductionWiredMessageExactProof.olean" wired/ProductionWiredMessageExactProof.lean
ifeq ($(PRODUCTION_WIRED_MODE13),1)
	$(CHECK) -R wired wired/ProductionWiredMode13MessageProof.lean
endif
ifeq ($(PRODUCTION_WIRED_OMS_GEN5),1)
	sed -e 's/^def omsGenerationFive : Bool := false$$/def omsGenerationFive : Bool := true/' \
	    -e 's/(change (ok _ >>= _) = _; rw \[bind_tc_ok\]; rfl)/rfl/' \
	    wired/ProductionWiredMessageProfileProof.lean > "$(PROOF_DIR)/WiredMessageProfileProof.lean"
else
	cp wired/ProductionWiredMessageProfileProof.lean "$(PROOF_DIR)/WiredMessageProfileProof.lean"
endif
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/WiredMessageProfileProof.olean" "$(PROOF_DIR)/WiredMessageProfileProof.lean"
ifeq ($(PRODUCTION_WIRED_CLOCK),1)
	$(CHECK) -R wired wired/ProductionWiredMessageClockProof.lean
endif
	$(CHECK) -R wired -o "$(PROOF_DIR)/ProductionWiredAflTransportMessageProof.olean" wired/ProductionWiredAflTransportMessageProof.lean
endif
	$(CHECK) -R wired -o "$(PROOF_DIR)/ProductionWiredMessageProof.olean" wired/ProductionWiredMessageProof.lean
ifeq ($(PRODUCTION_WIRED_FORMAT),1)
	sed -e 's/^import CompactSignature$$/import WiredRootAssembly/' -e 's/^open Aeneas /open m_bus_parser Aeneas /' \
		application/CompactSignatureProof.lean > "$(PROOF_DIR)/WiredFormatSignatureProof.lean"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/WiredFormatSignatureProof.olean" "$(PROOF_DIR)/WiredFormatSignatureProof.lean"
	sed -e 's/^import FormatSignatureOnWire$$/import WiredFormatSignatureProof/' -e 's/^open Aeneas /open m_bus_parser Aeneas /' \
		-e 's/m_bus_application_layer[.]m_bus_core/m_bus_parser.m_bus_core/g' \
		-e 's/m_bus_application_layer[.]core[.]slice/m_bus_parser.core.slice/g' \
		application/ProductionFormatFrameProof.lean > "$(PROOF_DIR)/WiredFormatFrameProof.lean"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/WiredFormatFrameProof.olean" "$(PROOF_DIR)/WiredFormatFrameProof.lean"
	sed -e 's/^import ProductionFormatHeaderInMessageProof$$/import WiredFormatFrameProof/' -e 's/^open Aeneas /open m_bus_parser Aeneas /' \
		application/ProductionFormatPaddingProof.lean > "$(PROOF_DIR)/WiredFormatPaddingProof.lean"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/WiredFormatPaddingProof.olean" "$(PROOF_DIR)/WiredFormatPaddingProof.lean"
	$(CHECK) -R wired -o "$(PROOF_DIR)/ProductionWiredFormatProof.olean" wired/ProductionWiredFormatProof.lean
	sed 's/^import ProductionCompactHeaderLowered$$/import WiredRootAssembly/' application/ProductionCompactHeaderProof.lean > "$(PROOF_DIR)/WiredCompactHeaderProof.lean"
	$(call CHECK_FORMAT_MODULE,WiredRootAssembly,WiredCompactHeaderProof)
	$(CHECK) -R wired wired/ProductionWiredCompactProof.lean
ifeq ($(PRODUCTION_WIRED_AFL),1)
	$(CHECK) -R wired wired/ProductionWiredAflFormatCompactProof.lean
ifeq ($(PRODUCTION_WIRED_MESSAGE_TOTAL),1)
	sed -e 's/^import ProductionMessagePublic$$/import WiredRootAssembly/' \
	    -e 's/^open Aeneas /open m_bus_parser Aeneas /' \
	    -e 's/m_bus_application_layer\.m_bus_core/m_bus_parser.m_bus_core/g' \
	    application/ProductionSitpProof.lean > "$(PROOF_DIR)/WiredSitpProof.lean"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/WiredSitpProof.olean" "$(PROOF_DIR)/WiredSitpProof.lean"
	$(CHECK) -R application -o "$(PROOF_DIR)/ProductionTypedMessageProof.olean" application/ProductionTypedMessageProof.lean
	$(CHECK) -R wired wired/ProductionWiredTypedMessageProof.lean
	$(CHECK) -R wired -o "$(PROOF_DIR)/ProductionWiredMessageTotalProof.olean" wired/ProductionWiredMessageTotalProof.lean
endif
endif
ifeq ($(PRODUCTION_WIRED_DESCRIPTORS),1)
	$(call CHECK_FORMAT_RAW,WiredRootAssembly)
	$(call CHECK_FORMAT_METADATA,WiredRootAssembly)
	$(call CHECK_FORMAT_VALIDATION,WiredRootAssembly)
	$(CHECK) -R application -o "$(PROOF_DIR)/ProductionFormatPayloadReturnProof.olean" application/ProductionFormatPayloadReturnProof.lean
	$(CHECK) -R wired -o "$(PROOF_DIR)/ProductionWiredFormatDescriptorsProof.olean" wired/ProductionWiredFormatDescriptorsProof.lean
ifeq ($(PRODUCTION_WIRED_AFL),1)
	$(CHECK) -R wired wired/ProductionWiredMessageFormatProof.lean
endif
ifeq ($(PRODUCTION_WIRED_CLOCK)$(PRODUCTION_WIRED_MESSAGE_TOTAL)$(PRODUCTION_WIRED_NESTED_ELL),111)
	$(CHECK) -R application -o "$(PROOF_DIR)/ProductionMessageClosureProof.olean" application/ProductionMessageClosureProof.lean
	$(CHECK) -R wired -o "$(PROOF_DIR)/ProductionWiredAllReturnProof.olean" wired/ProductionWiredAllReturnProof.lean
	$(CHECK) -R application -o "$(PROOF_DIR)/ProductionStrictAdmission.olean" application/ProductionStrictAdmission.lean
	$(CHECK) -R wired -o "$(PROOF_DIR)/ProductionWiredStrictAdmission.olean" wired/ProductionWiredStrictAdmission.lean
	$(CHECK) -R wired wired/ProductionWiredOutcomeProof.lean
endif
	$(CHECK) -R wired wired/ProductionWiredAsciiFormatProof.lean
ifeq ($(PRODUCTION_WIRED_RECORD_VALUES),1)
	sed 's/^import ProductionHeaderSizeProof$$/import HeaderSizeOnFormatMessage/' application/ProductionConsumptionProof.lean > "$(PROOF_DIR)/WiredRecordConsumptionProof.lean"
	$(call CHECK_FORMAT_MODULE,WiredRootAssembly,WiredRecordConsumptionProof)
	sed -e 's/^import ProductionConsumptionProof$$/import WiredRecordConsumptionProof/' -e 's/^import ProductionRecordCursorProof$$/import WiredRecordCursorProof/' application/ProductionRecordStepsProof.lean > "$(PROOF_DIR)/WiredFullIteratorProof.lean"
	$(call CHECK_FORMAT_MODULE,WiredRootAssembly,WiredFullIteratorProof)
	$(CHECK) -R wired wired/ProductionWiredRecordBoundsProof.lean
	$(CHECK) -R application -o "$(PROOF_DIR)/WiredRecordDifeErrorProof.olean" application/ProductionRecordDifeErrorProof.lean
	$(CHECK) -R wired wired/ProductionWiredRecordErrorProof.lean
ifeq ($(PRODUCTION_WIRED_FIELD_DECODING),1)
	sed 's/^import RecordSize$$/import WiredRootAssembly/' application/RecordAssemblyProof.lean > "$(PROOF_DIR)/WiredRecordAssemblyProof.lean"
	$(call CHECK_FORMAT_MODULE,WiredRootAssembly,WiredRecordAssemblyProof)
	awk '/^import ProductionRecordVifProof$$/ {print "import WiredRecordConsumptionProof"; print "import VifMetadataOnFormat"; print "import ProcessedOnFormatMessage"; print "import HeaderStdOnFormatMessage"; print "import WiredFullIteratorProof"; next} \
		/^import ProductionFieldExtrasProof$$/ {print "import WiredRecordAssemblyProof"; next} \
		{ sub(/^open ProductionVifMetadataPath ProductionRecordIterator ProductionMetadataIterator$$/, "open ProductionVifMetadataPath ProductionRecordIterator"); print }' \
		application/ProductionMarkerRecordProof.lean > "$(PROOF_DIR)/WiredMarkerRecordProof.lean"
ifeq ($(PRODUCTION_WIRED_TYPE_C_TRAVERSAL),1)
	python3 application/project_contextual_record_run.py marker "$(PROOF_DIR)/WiredMarkerRecordProof.lean"
endif
	$(call CHECK_FORMAT_MODULE,WiredRootAssembly,WiredMarkerRecordProof)
	$(CHECK) -R application -o "$(PROOF_DIR)/WiredMarkerIteratorProof.olean" application/ProductionMarkerIteratorProof.lean
	$(CHECK) -R wired wired/ProductionWiredMarkerRecordProof.lean
	sed 's/^import IteratorOnMetadata$$/import WiredFullIteratorProof/' application/ProductionIteratorRunCore.lean > "$(PROOF_DIR)/WiredIteratorRunCore.lean"
	$(call CHECK_FORMAT_MODULE,WiredRootAssembly,WiredIteratorRunCore)
	sed 's/^import ProductionMarkerRecordProof$$/import WiredMarkerRecordProof/' application/ProductionIteratorClosureProof.lean > "$(PROOF_DIR)/WiredIteratorClosureProof.lean"
	$(call CHECK_FORMAT_MODULE,WiredRootAssembly,WiredIteratorClosureProof)
	sed 's/^import ProductionFieldSize$$/import WiredRootAssembly/' application/ProductionFieldSizeProof.lean > "$(PROOF_DIR)/SizeOnWiredRecords.lean"
	$(call CHECK_FORMAT_MODULE,WiredRootAssembly,SizeOnWiredRecords)
	sed 's/^import TrustedProductionFieldSizeConditional$$/import SizeOnWiredRecords/' application/TrustedProductionFieldSizeProof.lean > "$(PROOF_DIR)/TrustedSizeOnWiredRecords.lean"
	$(call CHECK_FORMAT_MODULE,WiredRootAssembly,TrustedSizeOnWiredRecords)
	sed 's/^import VifeRowsOnIterator$$/import VifeRowsOnFormat/' application/ProductionRecordLabelsProof.lean > "$(PROOF_DIR)/RecordLabelsOnWiredRecords.lean"
	$(call CHECK_FORMAT_MODULE,WiredRootAssembly,RecordLabelsOnWiredRecords)
	sed 's/^import RecordMetadataIterator$$/import WiredRootAssembly/' application/RecordRelabelProof.lean > "$(PROOF_DIR)/RelabelOnWiredRecords.lean"
	$(call CHECK_FORMAT_MODULE,WiredRootAssembly,RelabelOnWiredRecords)
	$(CHECK) -R wired -o "$(PROOF_DIR)/ProductionWiredFieldExtent.olean" wired/ProductionWiredFieldExtent.lean
ifeq ($(PRODUCTION_WIRED_TYPE_C_TRAVERSAL),1)
	$(CHECK) -R wired -o "$(PROOF_DIR)/ProductionContextualFieldExtent.olean" wired/ProductionContextualFieldExtent.lean
endif
	sed -e 's/^import RecordIteratorRunOnRoot$$/import WiredIteratorRunCore/' \
	    -e 's/^import RecordIteratorClosureOnRoot$$/import WiredIteratorClosureProof/' \
	    -e 's/^import RecordAssemblyOnRoot$$/import WiredRecordAssemblyProof/' \
	    -e 's/^import TrustedSizeOnRootRecords$$/import TrustedSizeOnWiredRecords/' \
	    -e 's/^import RecordLabelsOnRootRecords$$/import RecordLabelsOnWiredRecords/' \
	    -e 's/^import RelabelOnRootRecords$$/import RelabelOnWiredRecords/' \
	    application/ProductionRecordCompleteRunProof.lean > "$(PROOF_DIR)/RecordCompleteRunOnWired.lean"
ifeq ($(PRODUCTION_WIRED_TYPE_C_TRAVERSAL),1)
	python3 application/project_contextual_record_run.py traversal "$(PROOF_DIR)/RecordCompleteRunOnWired.lean"
endif
	$(call CHECK_FORMAT_MODULE,WiredRootAssembly,RecordCompleteRunOnWired)
	$(CHECK) -R wired -o "$(PROOF_DIR)/ProductionWiredCompleteRunProof.olean" wired/ProductionWiredCompleteRunProof.lean
ifeq ($(PRODUCTION_WIRED_INTEGER_VALUES),1)
	sed -e 's/^import NarrowPacking$$/import WiredRootAssembly/' \
		-e 's/WP binary_packing_probe/WP m_bus_application_layer m_bus_application_layer.data_information/' \
		application/NarrowPackingProof.lean > "$(PROOF_DIR)/PackingOnWiredInteger.lean"
	$(call CHECK_FORMAT_MODULE,WiredRootAssembly,PackingOnWiredInteger)
	sed 's/^import ProductionInteger.Funs$$/import WiredRootAssembly/' application/production-integer/ProductionWideIntegerProof.lean > "$(PROOF_DIR)/WideOnWiredInteger.lean"
	$(call CHECK_FORMAT_MODULE,WiredRootAssembly,WideOnWiredInteger)
	sed -e 's/^import PackingOnInteger$$/import PackingOnWiredInteger/' \
		-e 's/^import ProductionWideIntegerProof$$/import WideOnWiredInteger/' \
		application/production-integer/ProductionNarrowIntegerProof.lean > "$(PROOF_DIR)/NarrowOnWiredInteger.lean"
	$(call CHECK_FORMAT_MODULE,WiredRootAssembly,NarrowOnWiredInteger)
	sed 's/^import NarrowOnPublicNumeric$$/import NarrowOnWiredInteger/' application/production-integer/ProductionFixedIntegerProof.lean > "$(PROOF_DIR)/FixedOnWiredInteger.lean"
	$(call CHECK_FORMAT_MODULE,WiredRootAssembly,FixedOnWiredInteger)
ifneq ($(PRODUCTION_WIRED_TYPE_C_TRAVERSAL),1)
	sed -e 's/^import IteratorOnMetadata$$/import WiredFullIteratorProof/' -e 's/^import ProcessedOnRecordMetadata$$/import ProcessedOnFormatMessage/' \
		application/ProductionProcessedRecordProof.lean > "$(PROOF_DIR)/ProcessedOnWiredInteger.lean"
	$(call CHECK_FORMAT_MODULE,WiredRootAssembly,ProcessedOnWiredInteger)
	sed 's/^import ProductionPrimaryVif$$/import WiredRootAssembly/' application/ProductionPrimaryVifProof.lean > "$(PROOF_DIR)/PrimaryOnWiredInteger.lean"
	$(call CHECK_FORMAT_MODULE,WiredRootAssembly,PrimaryOnWiredInteger)
	sed -e 's/^import ProductionFixedIntegerProof$$/import FixedOnWiredInteger/' \
		-e 's/^import ProductionProcessedRecordProof$$/import ProcessedOnWiredInteger/' \
		-e 's/^import ProductionHeaderStdProof$$/import HeaderStdOnFormatMessage/' \
		-e 's/^import AssemblyOnRecordMetadata$$/import WiredRecordAssemblyProof/' \
		-e 's/^import RecordRelabelProof$$/import RelabelOnWiredRecords/' \
		-e 's/^import PrimaryOnNumeric$$/import PrimaryOnWiredInteger/' -e 's/^import VifOnNumeric$$/import VifOnFormatMessage/' \
		application/ProductionSignedSampleProof.lean > "$(PROOF_DIR)/SignedSampleOnWired.lean"
	$(call CHECK_FORMAT_MODULE,WiredRootAssembly,SignedSampleOnWired)
	$(CHECK) -R wired wired/ProductionWiredSignedRecordProof.lean
ifeq ($(PRODUCTION_WIRED_ROOT_TRANSPORT),1)
	sed 's/^import SignedSampleOnWireless$$/import SignedSampleOnWired/' application/ProductionTransportSignedSelectionProof.lean > "$(PROOF_DIR)/WiredTransportSignedSelectionProof.lean"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/WiredTransportSignedSelectionProof.olean" "$(PROOF_DIR)/WiredTransportSignedSelectionProof.lean"
	$(CHECK) -R wired wired/ProductionWiredTransportSignedProof.lean
endif
	$(CHECK) -R wired wired/ProductionWiredMixedRecordProof.lean
endif
endif
ifeq ($(PRODUCTION_WIRED_BCD_VALUES),1)
ifeq ($(PRODUCTION_WIRED_TYPE_C_TRAVERSAL),1)
	$(call CHECK_ROOT_BCD_FIELD,WiredRootAssembly,Wired)
else
	$(call CHECK_ROOT_BCD,WiredRootAssembly,Wired)
	$(CHECK) -R wired wired/ProductionWiredBcdRecordProof.lean
endif
	$(CHECK) -R wired -o "$(PROOF_DIR)/ProductionWiredFixedFieldExtentProof.olean" wired/ProductionWiredFixedFieldExtentProof.lean
	sed -e 's/^import ProductionBcdFastProof$$/import BcdFastOnWired/' \
		application/production-bcd/ProductionBcdFloatingProof.lean > "$(PROOF_DIR)/BcdFloatingOnWired.lean"
	$(call CHECK_FORMAT_MODULE,WiredRootAssembly,BcdFloatingOnWired)
	sed -e 's/^import ProductionBcdFloatingProof$$/import BcdFloatingOnWired/' -e 's/core.slice.Slice.first,/core.slice.Slice.first, TrustedRustStdModel.sliceFirst,/g' \
		application/production-bcd/ProductionBcdVariableOrderProof.lean > "$(PROOF_DIR)/BcdVariableOrderOnWired.lean"
	$(call CHECK_FORMAT_MODULE,WiredRootAssembly,BcdVariableOrderOnWired)
	sed -e 's/^import ProductionFixedIntegerProof$$/import FixedOnWiredInteger/' -e 's/core.slice.Slice.first,/core.slice.Slice.first, TrustedRustStdModel.sliceFirst,/g' \
		application/production-integer/ProductionVariableIntegerOrderProof.lean > "$(PROOF_DIR)/VariableIntegerOrderOnWired.lean"
	$(call CHECK_FORMAT_MODULE,WiredRootAssembly,VariableIntegerOrderOnWired)
	sed -e 's/^import ProjectedBcd[.]Funs$$/import WiredRootAssembly/' -e 's/core.slice.Slice.first,/core.slice.Slice.first, TrustedRustStdModel.sliceFirst,/g' \
		application/production-field/ProductionVariableFieldSyntaxProof.lean > "$(PROOF_DIR)/VariableFieldSyntaxOnWired.lean"
	$(call CHECK_FORMAT_MODULE,WiredRootAssembly,VariableFieldSyntaxOnWired)
	$(CHECK) -R wired -o "$(PROOF_DIR)/ProductionWiredVariableFieldExtentProof.olean" wired/ProductionWiredVariableFieldExtentProof.lean
ifeq ($(PRODUCTION_WIRED_VARIABLE_INTEGER),1)
	sed 's/^import ProductionFixedIntegerProof$$/import FixedOnWiredInteger/' application/production-integer/ProductionVariableIntegerBodyProof.lean > "$(PROOF_DIR)/VariableIntegerBodyOnWired.lean"
	$(call CHECK_FORMAT_MODULE,WiredRootAssembly,VariableIntegerBodyOnWired)
	$(CHECK) -R wired -o "$(PROOF_DIR)/ProductionWiredVariableIntegerExtentProof.olean" wired/ProductionWiredVariableIntegerExtentProof.lean
endif
	$(CHECK) -R application -o "$(PROOF_DIR)/ProductionFloatWireProof.olean" application/ProductionFloatWireProof.lean
	$(CHECK) -R wired -o "$(PROOF_DIR)/ProductionWiredReal32ExtentProof.olean" wired/ProductionWiredReal32ExtentProof.lean
ifeq ($(PRODUCTION_WIRED_TYPE_C_TRAVERSAL),1)
	$(CHECK) -R wired -o "$(PROOF_DIR)/ProductionWiredTotalTraversalProof.olean" wired/ProductionWiredTotalTraversalProof.lean
	$(CHECK) -R wired -o "$(PROOF_DIR)/ProductionWiredParseAndTraverseProof.olean" wired/ProductionWiredParseAndTraverseProof.lean
else
	$(CHECK) -R wired -o "$(PROOF_DIR)/ProductionWiredReal32RecordProof.olean" wired/ProductionWiredReal32RecordProof.lean
ifeq ($(PRODUCTION_WIRED_ROOT_TRANSPORT),1)
	$(CHECK) -R wired wired/ProductionWiredTransportReal32Proof.lean
endif
ifeq ($(PRODUCTION_WIRED_VARIABLE_INTEGER),1)
	sed \
		-e 's/^import ConsumptionOnIterator$$/import WiredRecordConsumptionProof/' \
		-e 's/^import ProcessedOnRecordMetadata$$/import ProcessedOnFormatMessage/' \
		-e 's/^import AssemblyOnRecordMetadata$$/import WiredRecordAssemblyProof/' \
		application/ProductionRecordFieldResultProof.lean > "$(PROOF_DIR)/RecordFieldResultOnWired.lean"
	$(call CHECK_FORMAT_MODULE,WiredRootAssembly,RecordFieldResultOnWired)
	sed \
		-e 's/^import ProductionSignedSampleProof$$/import SignedSampleOnWired/' \
		-e 's/^import ProductionRecordFieldResultProof$$/import RecordFieldResultOnWired/' \
		application/ProductionPrimaryFieldProof.lean > "$(PROOF_DIR)/PrimaryFieldOnWired.lean"
	$(call CHECK_FORMAT_MODULE,WiredRootAssembly,PrimaryFieldOnWired)
	sed \
		-e 's/^import ProductionPrimaryFieldProof$$/import PrimaryFieldOnWired/' \
		-e 's/^import RecordRelabelProof$$/import RelabelOnWiredRecords/' \
		application/ProductionRecordObservationProof.lean > "$(PROOF_DIR)/RecordObservationOnWired.lean"
	$(call CHECK_FORMAT_MODULE,WiredRootAssembly,RecordObservationOnWired)
	sed \
		-e 's/^import ProductionRecordObservationProof$$/import RecordObservationOnWired/' \
		-e 's/^import TrustedSizeOnFields$$/import TrustedSizeOnWiredRecords/' \
		-e 's/^import ProductionVariableIntegerBodyProof$$/import VariableIntegerBodyOnWired/' \
		-e 's/^import ProductionVariableIntegerOrderProof$$/import VariableIntegerOrderOnWired/' \
		application/ProductionVariableIntegerCoreProof.lean > "$(PROOF_DIR)/VariableIntegerRecordOnWired.lean"
	$(call CHECK_FORMAT_MODULE,WiredRootAssembly,VariableIntegerRecordOnWired)
	sed \
		-e 's/^import ProductionRecordObservationProof$$/import RecordObservationOnWired/' \
		-e 's/^import ProductionVariableFieldSyntaxProof$$/import VariableFieldSyntaxOnWired/' \
		-e 's/^import ProductionBcdVariableOrderProof$$/import BcdVariableOrderOnWired/' \
		-e 's/^import TrustedSizeOnFields$$/import TrustedSizeOnWiredRecords/' \
		-e 's/^import ProductionHeaderStdProof$$/import HeaderStdOnFormatMessage/' \
		application/ProductionTextRecordCoreProof.lean > "$(PROOF_DIR)/TextRecordOnWired.lean"
	$(call CHECK_FORMAT_MODULE,WiredRootAssembly,TextRecordOnWired)
	sed \
		-e 's/^import ProductionRecordObservationProof$$/import RecordObservationOnWired/' \
		-e 's/^import ProductionBcdVariableOrderProof$$/import BcdVariableOrderOnWired/' \
		-e 's/^import TrustedSizeOnFields$$/import TrustedSizeOnWiredRecords/' \
		application/ProductionVariableBcdCoreProof.lean > "$(PROOF_DIR)/VariableBcdRecordOnWired.lean"
	$(call CHECK_FORMAT_MODULE,WiredRootAssembly,VariableBcdRecordOnWired)
	$(CHECK) -R wired -o "$(PROOF_DIR)/ProductionWiredVariableRecordProof.olean" wired/ProductionWiredVariableRecordProof.lean
ifeq ($(PRODUCTION_WIRED_ROOT_TRANSPORT),1)
	$(CHECK) -R wired wired/ProductionWiredTransportVariableRecordProof.lean
endif
	$(CHECK) -R wired -o "$(PROOF_DIR)/ProductionWiredTotalTraversalProof.olean" wired/ProductionWiredTotalTraversalProof.lean
	sed \
		-e 's/^import ProductionVariableFieldSyntaxProof$$/import VariableFieldSyntaxOnWired/' \
		application/production-field/ProductionFieldExtrasProof.lean > "$(PROOF_DIR)/FieldExtrasOnWired.lean"
	$(call CHECK_FORMAT_MODULE,WiredRootAssembly,FieldExtrasOnWired)
	sed \
		-e 's/^import ProductionVariableIntegerOrderProof$$/import VariableIntegerOrderOnWired/' \
		-e 's/^import ProductionVariableIntegerBodyProof$$/import VariableIntegerBodyOnWired/' \
		-e 's/^import ProductionBcdVariableOrderProof$$/import BcdVariableOrderOnWired/' \
		-e 's/^import ProductionFieldExtrasProof$$/import FieldExtrasOnWired/' \
		application/production-field/ProductionVariableFieldCoreProof.lean > "$(PROOF_DIR)/VariableFieldCoreOnWired.lean"
	$(call CHECK_FORMAT_MODULE,WiredRootAssembly,VariableFieldCoreOnWired)
	sed \
		-e 's/^import ProductionVariableFieldCoreProof$$/import VariableFieldCoreOnWired/' \
		-e 's/^import ProductionBcdFastProof$$/import BcdFastOnWired/' \
		-e 's/^import ProductionCalendarProof$$/import CalendarProofOnWiredExtent/' \
		application/production-field/ProductionFieldsCoreProof.lean > "$(PROOF_DIR)/FieldsCoreOnWired.lean"
	$(call CHECK_FORMAT_MODULE,WiredRootAssembly,FieldsCoreOnWired)
	$(CHECK) -R wired -o "$(PROOF_DIR)/ProductionInverseLabelProof.olean" wired/ProductionInverseLabelProof.lean
	$(CHECK) -R application -o "$(PROOF_DIR)/ProductionDescriptorRecordCoreOnWired.olean" application/ProductionDescriptorRecordCoreProof.lean
	$(CHECK) -R wired -o "$(PROOF_DIR)/ProductionWiredDescriptorRecordProof.olean" wired/ProductionWiredDescriptorRecordProof.lean
ifeq ($(PRODUCTION_WIRED_ROOT_TRANSPORT),1)
	$(CHECK) -R wired wired/ProductionAnnexBillingProof.lean
endif
	$(call CHECK_PROCESSED_METADATA,WiredRootAssembly,TrustedSizeOnWiredRecords)
	$(call CHECK_RAW_DESCRIPTOR_PREDICTION,WiredRootAssembly,WiredRecordCursorProof)
	$(CHECK) -R application -o "$(PROOF_DIR)/ProductionRecordRecoveryCoreOnWired.olean" application/ProductionRecordRecoveryCoreProof.lean
	$(if $(filter 1,$(PRODUCTION_WILDCARD_READOUT)),$(call CHECK_VIF_CATALOG_CURSOR,ProductionRecordRecoveryCoreOnWired))
	$(CHECK) -R wired -o "$(PROOF_DIR)/ProductionWiredRecordRecoveryProof.olean" wired/ProductionWiredRecordRecoveryProof.lean
	$(CHECK) -R application -o "$(PROOF_DIR)/OmsAlternateQuantityRows.olean" application/OmsAlternateQuantityRows.lean
ifeq ($(PRODUCTION_WIRED_CLOCK)$(PRODUCTION_WIRED_MESSAGE_TOTAL)$(PRODUCTION_WIRED_NESTED_ELL),111)
	$(CHECK) -R wired -o "$(PROOF_DIR)/ProductionWiredParseAndTraverseProof.olean" wired/ProductionWiredParseAndTraverseProof.lean
endif
endif
endif
endif
endif
endif
endif
endif
endif
endif

ifeq ($(PRODUCTION_WIRELESS_ROOT_ELL),1)
WIRELESS_ROOT_ELL_PROJECTION = python3 tools/project_wireless_root.py "$$scratch/src/mbus_data.rs" "$$scratch/crates/m-bus-application-layer/src/lib.rs";
WIRELESS_ROOT_ASSEMBLY_FLAGS = $(ROOT_RECORD_FLAGS) --start-from 'crate::mbus_data::_::parse_strict_wireless_afl' \
	--include 'm_bus_application_layer::extended_link_layer::*' \
	--include m_bus_application_layer::UserDataBlock --include m_bus_application_layer::DataRecords \
	--include m_bus_application_layer::LongTplHeader --include m_bus_application_layer::parse_data_records \
	--include 'm_bus_application_layer::_::new' --include 'm_bus_application_layer::_::with_wire_order'
else
WIRELESS_ROOT_ELL_PROJECTION =
WIRELESS_ROOT_ASSEMBLY_FLAGS = --opaque 'crate::mbus_data::_::from_wireless_frame'
endif

ifeq ($(PRODUCTION_WIRELESS_ROOT_MESSAGE_TOTAL),1)
WIRELESS_MESSAGE_PROJECTION = cat tools/wired_message_decode.rs >> "$$scratch/src/mbus_data.rs"; \
    python3 application/outline_application_message.py "$$scratch/crates/m-bus-application-layer/src/application_message.rs" "$$scratch/crates/m-bus-application-layer/src/lib.rs";
WIRELESS_MESSAGE_FLAGS = --start-from crate::mbus_data::proof_wired_message_decode \
    --include 'm_bus_application_layer::application_message::_::decode' \
    --include 'm_bus_application_layer::application_message::_::decode_payload' \
    --include 'm_bus_application_layer::application_message::_::proof_requires_verification' \
    --include 'm_bus_application_layer::_::proof_dispatch_message' \
    --include 'm_bus_application_layer::application_message::_::parse' \
    --include 'm_bus_application_layer::application_message::_::proof_message_route' \
    --include 'm_bus_application_layer::application_message::_::proof_message_header' \
    --include 'm_bus_application_layer::application_message::_::proof_accept_message' \
    --include 'm_bus_application_layer::application_message::_::proof_message_payload' \
    --include 'm_bus_application_layer::application_message::_::proof_payload_head' \
    --include 'm_bus_application_layer::application_message::_::short_header' \
    --include 'm_bus_application_layer::application_message::_::is_encrypted' \
    --include m_bus_application_layer::application_message::require_length \
    --include m_bus_application_layer::application_message::ApplicationPayload
WIRELESS_MESSAGE_PROJECTION += python3 application/outline_sitp.py "$$scratch/crates/m-bus-application-layer/src/sitp.rs" "$$scratch/crates/m-bus-application-layer/src/application_message.rs";
WIRELESS_MESSAGE_FLAGS += --include 'm_bus_application_layer::sitp::*' \
    --include m_bus_application_layer::application_message::parse_sitp \
    --include m_bus_application_layer::application_message::proof_sitp_remaining
WIRELESS_MESSAGE_PROJECTION += python3 application/outline_clock.py "$$scratch/crates/m-bus-application-layer/src/application_message.rs";
WIRELESS_MESSAGE_FLAGS += --include m_bus_application_layer::application_message::parse_clock --include m_bus_application_layer::application_message::ClockOperation \
    --include m_bus_application_layer::application_message::proof_clock_operation --include m_bus_application_layer::application_message::proof_check_clock_layout \
    --include m_bus_application_layer::application_message::proof_decode_clock_value --include m_bus_application_layer::application_message::proof_strip_clock_prefix \
    --include m_bus_application_layer::application_message::proof_other_reserved_bytes \
    --include m_bus_application_layer::application_message::proof_bad_clock_reserved --include m_bus_application_layer::application_message::proof_bad_clock_padding \
    --include m_bus_application_layer::application_message::proof_parse_clock_field --include 'm_bus_application_layer::data_information::_::parse' \
    --include 'm_bus_application_layer::application_message::_::eq'
WIRELESS_CLOCK_PROFILE = $(if $(filter 1,$(PRODUCTION_WIRELESS_OMS_GEN5)),true,false)
WIRELESS_MESSAGE_PROJECTION += python3 application/project_message_transport_headers.py "$$scratch/crates/m-bus-application-layer/src/lib.rs";
WIRELESS_MESSAGE_FLAGS += --include 'm_bus_application_layer::_::is_encrypted' \
    --include 'm_bus_application_layer::application_message::_::proof_message_short_header' \
    --include 'm_bus_application_layer::application_message::_::proof_message_long_header'
WIRELESS_MESSAGE_PROJECTION += $(PRODUCTION_FORMAT_PROJECTION) $(call ROOT_FIELD_PROJECTION,$$scratch) \
    python3 application/outline_compact_message.py "$$scratch/crates/m-bus-application-layer/src/application_message.rs";
WIRELESS_MESSAGE_FLAGS += $(call ROOT_RECORD_METADATA_FLAGS,--include m_bus_application_layer::data_information::DataType) \
    $(call ROOT_FIELD_FLAGS,--include,--include,--include) \
    --include 'm_bus_application_layer::application_message::_::proof_compact_payload' \
    --include m_bus_application_layer::compact::CompactFrame --include 'm_bus_application_layer::application_message::_::proof_format_payload' \
    --include 'm_bus_application_layer::compact::_::parse' --include m_bus_application_layer::compact::FormatFrame \
    --include m_bus_application_layer::compact::format_signature
endif

ifeq ($(PRODUCTION_WIRELESS_ROOT_AFL),1)
WIRELESS_AFL_PROJECTION = $(call ROOT_AFL_PROJECTION,$$scratch)
WIRELESS_AFL_FLAGS = $(ROOT_AFL_FLAGS) --include 'm_bus_application_layer::_::proof_dispatch_nested_ell' $(WIRED_ROOT_OPTION_FLAGS)
endif

ifeq ($(PRODUCTION_WIRELESS_ROOT_TRANSPORT),1)
WIRELESS_ROOT_TRANSPORT_FLAGS = $(ROOT_TRANSPORT_FLAGS)
WIRELESS_ROOT_TRANSPORT_PROJECT = --transport-helpers
endif

ifeq ($(PRODUCTION_WIRELESS_ROOT_RECORDS),1)
WIRELESS_ROOT_ITERATOR_PROJECTION = $(call ROOT_ITERATOR_PROJECTION,$$scratch)
WIRELESS_ROOT_ITERATOR_FLAGS = $(ROOT_ITERATOR_FLAGS)
endif

ifeq ($(PRODUCTION_WIRELESS_VARIABLE_INTEGER),1)
PRODUCTION_WIRELESS_ROOT_BCD_VALUES ?= 1
WIRELESS_VARIABLE_INTEGER_SCOPE = --include
endif

ifeq ($(PRODUCTION_WIRELESS_ROOT_BCD_VALUES),1)
PRODUCTION_WIRELESS_ROOT_INTEGER_VALUES ?= 1
WIRELESS_BCD_TAIL_SCOPE = --include
else
WIRELESS_BCD_TAIL_SCOPE = --opaque
endif

ifeq ($(PRODUCTION_WIRELESS_ROOT_INTEGER_VALUES),1)
WIRELESS_FIXED_INTEGER_SCOPE = --include
else
WIRELESS_FIXED_INTEGER_SCOPE = --opaque
endif

ifneq ($(PRODUCTION_WIRELESS_TYPE_C_TRAVERSAL),1)
WIRELESS_SIGNED_SAMPLES = ProcessedOnWirelessInteger RelabelOnWirelessInteger PrimaryOnWirelessInteger SignedSampleOnWireless
endif

ifeq ($(PRODUCTION_WIRELESS_ROOT_DIF),1)
ifeq ($(PRODUCTION_WIRELESS_ROOT_MARKERS),1)
PRODUCTION_MESSAGE_FORMAT_METADATA ?= 1
WIRELESS_MARKER_PROJECTION = $(call ROOT_RELABEL_PROJECTION,$$scratch) $(if $(filter 1,$(PRODUCTION_WIRELESS_ROOT_MESSAGE_TOTAL)),,$(PRODUCTION_RECORD_METADATA_PROJECTION) $(call ROOT_FIELD_PROJECTION,$$scratch))
WIRELESS_MARKER_FLAGS = $(call ROOT_RECORD_METADATA_FLAGS,--include m_bus_application_layer::data_information::DataType) \
	--include 'm_bus_application_layer::data_record::_::parse' --include 'core::option::_::map_or'
ifneq ($(PRODUCTION_WIRELESS_ROOT_MESSAGE_TOTAL),1)
WIRELESS_MARKER_FLAGS += $(call ROOT_FIELD_FLAGS,$(WIRELESS_FIXED_INTEGER_SCOPE),$(WIRELESS_BCD_TAIL_SCOPE),$(WIRELESS_VARIABLE_INTEGER_SCOPE))
endif
else
WIRELESS_DIF_SOURCE = python3 application/project_relabel.py "$$scratch/crates/m-bus-application-layer/src/data_record.rs"; \
	python3 application/project_record_split.py source-raw "$$scratch/crates/m-bus-application-layer/src" "$$("$(AENEAS_HOME)/charon" toolchain-path)/lib/rustlib/src/rust/library/core/src"; \
	python3 application/project_record_scan.py source "$$scratch/crates/m-bus-application-layer/src" "$$("$(AENEAS_HOME)/charon" toolchain-path)/lib/rustlib/src/rust/library/core/src";
WIRELESS_DIF_FLAGS = --include m_bus_application_layer::proof_split_first --include m_bus_application_layer::variable_user_data::DataRecordError \
	--include 'm_bus_application_layer::data_record::*' --include 'm_bus_application_layer::data_information::*' \
	--include 'm_bus_application_layer::value_information::_::proof_vife_find' \
	--opaque 'm_bus_application_layer::data_record::_::proof_relabel_data' \
	--opaque 'm_bus_application_layer::data_information::_::parse_with_order' \
	--opaque 'm_bus_application_layer::data_information::DataType' \
	--opaque 'm_bus_application_layer::data_record::{impl core::convert::TryFrom<_> for m_bus_application_layer::data_record::ProcessedDataRecordHeader}::try_from' \
	--opaque 'm_bus_application_layer::data_information::{impl core::convert::TryFrom<_> for m_bus_application_layer::data_information::DataInformation}::try_from' \
	--opaque 'm_bus_application_layer::data_information::_::get_size' \
	--include 'core::option::_::map_or' --include 'core::option::_::as_ref'
endif
endif

endif

.PHONY: production-wireless-root-link
ifeq ($(PRODUCTION_WIRELESS_ROOT_NORMALIZATION),1)
WIRELESS_ROOT_NORMALIZATION_FLAGS = --start-from crate::mbus_data::normalized_wireless_frame --start-from crate::mbus_data::proof_new_strict_format_a \
	--include 'core::bool::_::then_some'
WIRELESS_ROOT_NORMALIZATION_FEATURES = --no-default-features $(if $(filter 1,$(PRODUCTION_WIRELESS_ROOT_DECRYPT) $(PRODUCTION_WIRELESS_ROOT_MODE13)),,--features std)
WIRELESS_ROOT_NORMALIZATION_PROJECTION = python3 wireless/project_format_a.py "$$scratch/crates/wireless-mbus-link-layer/src/lib.rs"; \
	python3 wireless/project_format_a_root.py "$$scratch/src/mbus_data.rs" $(if $(filter 1,$(PRODUCTION_WIRELESS_ROOT_DECRYPT) $(PRODUCTION_WIRELESS_ROOT_MODE13)),--without-std);
WIRELESS_ROOT_NORMALIZATION_STATUS = -e 's/m_bus_application_layer\.«_»\.StatusField\.from_bits_truncate/m_bus_application_layer.__1.StatusField.from_bits_truncate/g'
endif

production-wireless-root-link: $(if $(filter 1,$(PRODUCTION_WIRELESS_ROOT_BCD_VALUES)),record-field-width) $(if $(filter 1,$(PRODUCTION_WIRELESS_ROOT_INTEGER_VALUES)),integer-wire-math) crc-polynomial $(if $(filter 1,$(PRODUCTION_WIRELESS_ROOT_ELL)),wire-bytes) trusted-rust-std-model $(if $(filter 11,$(PRODUCTION_ROOT_APPLICATION)$(PRODUCTION_WIRELESS_ROOT_NORMALIZATION)),oms-direction-table oms-ci-service)
	@test "$(PRODUCTION_WIRELESS_ROOT_NORMALIZATION)" != 1 || test "$(PRODUCTION_WIRELESS_ROOT_ELL)" = 1
	@test "$(PRODUCTION_WIRELESS_ROOT_BCD_VALUES)" != 1 || test "$(PRODUCTION_WIRELESS_ROOT_INTEGER_VALUES)" = 1
	@test "$(PRODUCTION_WIRELESS_ROOT_INTEGER_VALUES)" != 1 || test "$(PRODUCTION_WIRELESS_ROOT_MARKERS)" = 1
	@test "$(PRODUCTION_WIRELESS_ROOT_MARKERS)" != 1 || test "$(PRODUCTION_WIRELESS_ROOT_DIF)" = 1
	@test "$(PRODUCTION_WIRELESS_ROOT_DIF)" != 1 || test "$(PRODUCTION_WIRELESS_ROOT_RECORDS)" = 1
	@test "$(PRODUCTION_WIRELESS_ROOT_RECORDS)" != 1 || test "$(PRODUCTION_ROOT_APPLICATION)$(PRODUCTION_WIRELESS_ROOT_NORMALIZATION)" = 11
	@test "$(PRODUCTION_WIRELESS_ROOT_TRANSPORT)" != 1 || test "$(PRODUCTION_ROOT_APPLICATION)$(PRODUCTION_WIRELESS_ROOT_NORMALIZATION)" = 11
	@test "$(PRODUCTION_ROOT_APPLICATION)" != 1 || test "$(PRODUCTION_WIRELESS_ROOT_ELL)" = 1
	@test -n "$(PRODUCTION_PARSER_ROOT)" || { echo 'Set PRODUCTION_PARSER_ROOT to the production repository'; exit 1; }
	set -e; scratch=$$(mktemp -d "$(PROOF_DIR)/wireless-root-link.XXXXXX"); trap 'rm -rf "$$scratch"' EXIT; \
		git -C "$(PRODUCTION_PARSER_ROOT)" archive --output="$$scratch/product.tar" HEAD; \
		tar -xf "$$scratch/product.tar" -C "$$scratch"; \
		$(WIRELESS_ROOT_NORMALIZATION_PROJECTION) \
		python3 core/outline_manufacturer_char.py "$$scratch/crates/m-bus-core/src/lib.rs"; \
		$(WIRELESS_ROOT_ELL_PROJECTION) $(call ROOT_APPLICATION_PROJECTION,$$scratch,$(WIRELESS_ROOT_TRANSPORT_PROJECT)) $(WIRELESS_MESSAGE_PROJECTION) $(WIRELESS_AFL_PROJECTION) $(WIRELESS_DECRYPT_PROJECTION) $(WIRELESS_MODE13_PROJECTION) $(WIRELESS_ROOT_ITERATOR_PROJECTION) $(WIRELESS_DIF_SOURCE) $(WIRELESS_MARKER_PROJECTION) $(WIRELESS_TYPE_C_PROJECTION) \
		$(if $(filter 1,$(PARSER_COVERAGE)),cmp "$$scratch/product.tar" "$(PROOF_DIR)/../original.tar";) \
		$(call COVERAGE_SOURCE,$$scratch) \
		cd "$$scratch"; \
		$(CHARON) --no-dedup-serialized-ast \
			--start-from '{impl core::convert::TryFrom for crate::mbus_data::MbusData}::try_from' \
			$(WIRELESS_ROOT_NORMALIZATION_FLAGS) --start-from 'crate::mbus_data::_::from_crc_free' --start-from 'crate::mbus_data::_::require_application' \
			--opaque 'crate::mbus_data::{impl core::convert::TryFrom<_> for crate::mbus_data::MbusData<wired_mbus_link_layer::WiredFrame>}::try_from' \
			$(WIRELESS_TYPE_C_FLAGS) $(WIRELESS_ROOT_ASSEMBLY_FLAGS) $(WIRELESS_ROOT_TRANSPORT_FLAGS) $(WIRELESS_ROOT_ITERATOR_FLAGS) $(WIRELESS_DIF_FLAGS) $(WIRELESS_MARKER_FLAGS) $(ROOT_APPLICATION_FLAGS) $(WIRELESS_AFL_FLAGS) $(WIRELESS_MESSAGE_FLAGS) $(WIRELESS_DECRYPT_FLAGS) $(WIRELESS_MODE13_FLAGS) --opaque m_bus_application_layer --opaque wired_mbus_link_layer \
			--opaque 'm_bus_core::proof_char_from_byte' --include 'm_bus_core::*' --include 'wireless_mbus_link_layer::*' \
			--include 'core::ops::range::RangeInclusive' --include 'core::ops::range::_::contains' \
			--include 'core::ops::range::_::start_bound' --include 'core::ops::range::_::end_bound' \
			--include 'core::option::_::branch' --include 'core::option::_::from_residual' --include 'crc16::*' \
			--dest-file "$(PROOF_DIR)/wireless_root_link_source.llbc" -- --lib --locked $(WIRELESS_ROOT_NORMALIZATION_FEATURES) $(WIRELESS_ROOT_PROFILE_FEATURES)
	python3 wireless/split_wireless_mode.py "$(PROOF_DIR)/wireless_root_link_source.llbc" "$(PROOF_DIR)/wireless_root_link_mode.llbc"
	python3 wireless/distribute_wireless_device_branch.py "$(PROOF_DIR)/wireless_root_link_mode.llbc" "$(PROOF_DIR)/production_wireless_root.llbc"
ifeq ($(PRODUCTION_WIRELESS_ROOT_MESSAGE_TOTAL),1)
	mv "$(PROOF_DIR)/production_wireless_root.llbc" "$(PROOF_DIR)/wireless_root_message_metadata.llbc"
	python3 tools/lower_slice_metadata.py wireless-compact-and-format "$(PROOF_DIR)/wireless_root_message_metadata.llbc" "$(PROOF_DIR)/production_wireless_root.llbc"
endif
	$(EXTRACT) -filter-trait-methods "$(PROOF_DIR)/production_wireless_root.llbc"
	sed -e 's/^public import ManufacturerDirect.Types$$/public import Aeneas/' \
		-e 's/m_bus_application_layer/m_bus_parser/g' \
		core/ManufacturerExternals.lean > "$(PROOF_DIR)/RootWirelessManufacturerExternals.lean"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/RootWirelessManufacturerExternals.olean" "$(PROOF_DIR)/RootWirelessManufacturerExternals.lean"
	python3 wireless/link_manufacturer_model.py "$(PROOF_DIR)/ProductionWirelessRoot.lean" \
		"$(PROOF_DIR)/ProductionWirelessRoot.lean.tmp" RootWirelessManufacturerExternals
	mv "$(PROOF_DIR)/ProductionWirelessRoot.lean.tmp" "$(PROOF_DIR)/ProductionWirelessRoot.lean"
ifeq ($(PRODUCTION_WIRELESS_ROOT_NORMALIZATION),1)
	python3 wireless/model_split_last_chunk.py "$(PROOF_DIR)/ProductionWirelessRoot.lean" "$$("$(AENEAS_HOME)/charon" toolchain-path)/lib/rustlib/src/rust/library/core/src/slice/mod.rs"
	python3 wireless/model_wireless_result_ok.py "$(PROOF_DIR)/ProductionWirelessRoot.lean" "$$("$(AENEAS_HOME)/charon" toolchain-path)/lib/rustlib/src/rust/library/core/src/result.rs"
endif
ifneq ($(filter 1,$(PRODUCTION_ROOT_APPLICATION) $(PRODUCTION_WIRELESS_ROOT_NORMALIZATION)),)
	python3 application/model_application_slice_first.py "$(PROOF_DIR)/ProductionWirelessRoot.lean"
endif
ifeq ($(PRODUCTION_WIRELESS_ROOT_AFL),1)
	python3 wired/model_wired_std.py "$(PROOF_DIR)/ProductionWirelessRoot.lean" "$$("$(AENEAS_HOME)/charon" toolchain-path)/lib/rustlib/src/rust/library/core/src" $(if $(filter 1,$(PRODUCTION_WIRELESS_ROOT_MESSAGE_TOTAL)),--wireless-descriptors,--string-equality-only)
ifneq ($(filter 1,$(PRODUCTION_WIRELESS_ROOT_DECRYPT) $(PRODUCTION_WIRELESS_ROOT_MODE13)),)
	python3 wireless/rebind_decrypt_status.py "$(PROOF_DIR)/ProductionWirelessRoot.lean"
endif
ifeq ($(PRODUCTION_WIRELESS_TYPE_C_TRAVERSAL),1)
	python3 application/link_field_externals.py --wired-unsigned-float "$(PROOF_DIR)/ProductionWirelessRoot.lean" application/UnsignedFieldFloat.lean
endif
	python3 application/model_fixed_chunks.py "$(PROOF_DIR)/ProductionWirelessRoot.lean" --parser-root --wireless-root
ifeq ($(PRODUCTION_WIRELESS_ROOT_MESSAGE_TOTAL),1)
	$(CHECK) -R application -o "$(PROOF_DIR)/TrustedCompactMetadata.olean" application/TrustedCompactMetadata.lean
	awk '{ print } /^public import TrustedRustStdModel$$/ { print "public import TrustedCompactMetadata"; imports++ } END { if (imports != 1) exit 1 }' \
		"$(PROOF_DIR)/ProductionWirelessRoot.lean" > "$(PROOF_DIR)/ProductionWirelessRoot.lean.tmp"
	mv "$(PROOF_DIR)/ProductionWirelessRoot.lean.tmp" "$(PROOF_DIR)/ProductionWirelessRoot.lean"
	python3 application/model_format_padding.py "$(PROOF_DIR)/ProductionWirelessRoot.lean" "$$("$(AENEAS_HOME)/charon" toolchain-path)/lib/rustlib/src/rust/library/core/src"
endif
endif
ifeq ($(PRODUCTION_WIRELESS_ROOT_TRANSPORT),1)
	python3 application/model_application_skip.py "$(PROOF_DIR)/ProductionWirelessRoot.lean" --parser-root
endif
ifneq ($(filter 1,$(PRODUCTION_WIRELESS_ROOT_DIF) $(PRODUCTION_WIRELESS_ROOT_MESSAGE_TOTAL)),)
	python3 application/project_record_split.py model-root "$(PROOF_DIR)/ProductionWirelessRoot.lean"
endif
ifeq ($(PRODUCTION_WIRELESS_ROOT_MARKERS),1)
ifneq ($(PRODUCTION_WIRELESS_ROOT_MESSAGE_TOTAL),1)
	python3 wireless/qualify_marker_units.py "$(PROOF_DIR)/ProductionWirelessRoot.lean"
endif
endif
ifneq ($(filter 1,$(PRODUCTION_WIRELESS_ROOT_MARKERS) $(PRODUCTION_WIRELESS_ROOT_MESSAGE_TOTAL)),)
	python3 wired/model_record_field_std.py "$(PROOF_DIR)/ProductionWirelessRoot.lean"
endif
ifneq ($(filter 1,$(PRODUCTION_WIRELESS_ROOT_INTEGER_VALUES) $(PRODUCTION_WIRELESS_ROOT_MESSAGE_TOTAL)),)
	python3 application/link_field_externals.py --wired-integers "$(PROOF_DIR)/ProductionWirelessRoot.lean" application/production-integer/IntegerExternals.lean
endif
ifneq ($(filter 1,$(PRODUCTION_WIRELESS_ROOT_BCD_VALUES) $(PRODUCTION_WIRELESS_ROOT_MESSAGE_TOTAL)),)
	python3 application/link_field_externals.py --wired-bcd "$(PROOF_DIR)/ProductionWirelessRoot.lean" application/production-bcd/BcdExternals.lean
	python3 application/link_field_externals.py --real32 "$(PROOF_DIR)/ProductionWirelessRoot.lean" application/production-field/FloatExternals.lean
	python3 application/model_slice_ascii.py "$(PROOF_DIR)/ProductionWirelessRoot.lean" "$$("$(AENEAS_HOME)/charon" toolchain-path)/lib/rustlib/src/rust/library/core/src"
endif
ifeq ($(PRODUCTION_WIRELESS_ROOT_DECRYPT),1)
	python3 core/model_char_cast.py "$(PROOF_DIR)/ProductionWirelessRoot.lean" --parser-root
endif
	$(CHECK) -Dlinter.style.nameCheck=false -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/ProductionWirelessRoot.olean" "$(PROOF_DIR)/ProductionWirelessRoot.lean"
ifneq ($(filter 1,$(PRODUCTION_WIRELESS_ROOT_BCD_VALUES) $(PRODUCTION_WIRELESS_ROOT_MESSAGE_TOTAL)),)
	sed 's/^import FieldDecode$$/import ProductionWirelessRoot/' application/CalendarWireValues.lean > "$(PROOF_DIR)/CalendarOnWirelessExtent.lean"
	$(call CHECK_FORMAT_MODULE,ProductionWirelessRoot,CalendarOnWirelessExtent)
	sed -e 's/^import CalendarOnProductionFields$$/import CalendarOnWirelessExtent/' \
		-e 's/core.slice.Slice.first, wire/core.slice.Slice.first, TrustedRustStdModel.sliceFirst, wire/g' \
		application/production-field/ProductionCalendarProof.lean > "$(PROOF_DIR)/CalendarProofOnWirelessExtent.lean"
	$(call CHECK_FORMAT_MODULE,ProductionWirelessRoot,CalendarProofOnWirelessExtent)
endif
	set -e; for spec in core/FunctionProof:FunctionOnWireProof wireless/WirelessCrcProof:WirelessOnWireCrc \
		wireless/ProductionTrailingCrcProof:ProductionTrailingCrcProof wireless/ProductionWirelessAddressProof:WirelessAddressOnWireProof \
		core/IdentificationProof:WirelessIdentificationOnWireProof wireless/ProductionWirelessDeviceProof:ProductionWirelessDeviceProof \
		core/ManufacturerSemantics:WirelessManufacturerSemantics wireless/ProductionWirelessProof:ProductionWirelessProof \
		wireless/ProductionRootAssemblyProof:ProductionRootAssemblyProof; do \
		source=$$(printf '%s' "$$spec" | cut -d: -f1); target=$$(printf '%s' "$$spec" | cut -d: -f2); \
		sed -E -e 's/^import FormatA$$/import ProductionWirelessRoot/' \
			-e 's/^import ProductionWireless$$/import ProductionWirelessRoot/' \
			-e 's/^import ProductionRootAssembly$$/import ProductionWirelessRoot/' \
			-e 's/^import ProductionWirelessAddress$$/import ProductionWirelessRoot/' \
			-e 's/^import ManufacturerDirect.Funs$$/import ProductionWirelessRoot/' \
			-e 's/^import (FunctionOnWireProof|WirelessOnWireCrc|ProductionTrailingCrcProof|WirelessAddressOnWireProof|WirelessIdentificationOnWireProof|ProductionWirelessDeviceProof|WirelessManufacturerSemantics)$$/import Root\1/' \
			-e 's/m_bus_application_layer/m_bus_parser/g' \
			-e 's/wireless_mbus_link_layer\.m_bus_core/m_bus_core/g' \
			-e 's/wireless_mbus_link_layer\.core/m_bus_parser.core/g' \
			-e 's/^open Aeneas /open m_bus_parser Aeneas /' \
			"$$source.lean" > "$(PROOF_DIR)/Root$$target.lean"; \
		$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/Root$$target.olean" "$(PROOF_DIR)/Root$$target.lean"; \
	done
	$(CHECK) -R wireless -o "$(PROOF_DIR)/ProductionWirelessRootProof.olean" wireless/ProductionWirelessRootProof.lean
ifeq ($(PRODUCTION_WIRELESS_ROOT_NORMALIZATION),1)
	$(CHECK) -R wireless -o "$(PROOF_DIR)/ProductionWirelessStripProof.olean" wireless/ProductionWirelessStripProof.lean
	$(CHECK) -R wireless -o "$(PROOF_DIR)/ProductionWirelessNormalizationProof.olean" wireless/ProductionWirelessNormalizationProof.lean
	$(CHECK) -R wireless -o "$(PROOF_DIR)/ProductionWirelessChunkProof.olean" wireless/ProductionWirelessChunkProof.lean
	$(CHECK) -R wireless -o "$(PROOF_DIR)/ProductionWirelessHeaderIntegrityProof.olean" wireless/ProductionWirelessHeaderIntegrityProof.lean
	$(CHECK) -R wireless -o "$(PROOF_DIR)/ProductionWirelessNormalizedRootProof.olean" wireless/ProductionWirelessNormalizedRootProof.lean
	$(CHECK) -R wireless -o "$(PROOF_DIR)/FormatAValidationMath.olean" wireless/FormatAValidationMath.lean
	sed -e 's/^import ProductionFormatACrcProof$$/import RootWirelessOnWireCrc/' \
		-e 's/^open Aeneas /open m_bus_parser Aeneas /' \
		-e 's/wireless_mbus_link_layer\.core/m_bus_parser.core/g' \
		wireless/FormatAValidatorCoreProof.lean > "$(PROOF_DIR)/NormalizedFormatAValidatorCoreProof.lean"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/NormalizedFormatAValidatorCoreProof.olean" "$(PROOF_DIR)/NormalizedFormatAValidatorCoreProof.lean"
	$(CHECK) -R wireless -o "$(PROOF_DIR)/ProductionWirelessValidatorProof.olean" wireless/ProductionWirelessValidatorProof.lean
	sed -e 's/^import ProductionFormatA$$/import ProductionWirelessRoot/' \
		-e 's/^open Aeneas /open m_bus_parser Aeneas /' \
		-e 's/wireless_mbus_link_layer\.core/m_bus_parser.core/g' \
		wireless/ProductionFormatAProof.lean > "$(PROOF_DIR)/NormalizedStrictFormatAProof.lean"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/NormalizedStrictFormatAProof.olean" "$(PROOF_DIR)/NormalizedStrictFormatAProof.lean"
	$(CHECK) -R wireless -o "$(PROOF_DIR)/ProductionWirelessStrictValidatorProof.olean" wireless/ProductionWirelessStrictValidatorProof.lean
endif
ifeq ($(PRODUCTION_WIRELESS_ROOT_ELL),1)
	$(call CHECK_ROOT_RECORD_SELECTION,ProductionWirelessRoot,WirelessRootRecordSelection)
	sed 's/^import WirelessDispatchRecordSelection$$/import WirelessRootRecordSelection/' wireless/ProductionWirelessDispatchProof.lean > "$(PROOF_DIR)/RootProductionWirelessDispatchProof.lean"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/RootProductionWirelessDispatchProof.olean" "$(PROOF_DIR)/RootProductionWirelessDispatchProof.lean"
	sed -e 's/^import ApplicationEntry$$/import ProductionWirelessRoot/' \
		-e 's/m_bus_application_layer\.m_bus_core/m_bus_core/g' \
		-e 's/^open Aeneas /open m_bus_parser Aeneas /' \
		application/ExtendedLinkProof.lean > "$(PROOF_DIR)/RootExtendedLinkProof.lean"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/RootExtendedLinkProof.olean" "$(PROOF_DIR)/RootExtendedLinkProof.lean"
	$(CHECK) -R wireless wireless/ProductionWirelessRootDispatchComposition.lean
ifeq ($(PRODUCTION_ROOT_APPLICATION),1)
	sed -e 's/^import ProductionApplicationEntry$$/import ProductionWirelessRoot/' $(WIRELESS_ROOT_RESET_PROOF) \
		-e 's/^open Aeneas /open m_bus_parser Aeneas /' \
		-e 's/ WP m_bus_application_layer/ WP m_bus_parser.m_bus_application_layer/' \
		-e 's/m_bus_application_layer\.m_bus_core/m_bus_parser.m_bus_core/g' \
		-e 's/m_bus_application_layer\.core/m_bus_parser.core/g' \
		application/ProductionApplicationEntryProof.lean > "$(PROOF_DIR)/WirelessProductionApplicationEntryProof.lean"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/WirelessProductionApplicationEntryProof.olean" "$(PROOF_DIR)/WirelessProductionApplicationEntryProof.lean"
	sed -e 's/^import ProductionApplicationEntryProof$$/import WirelessProductionApplicationEntryProof/' \
		-e 's/^open Aeneas /open m_bus_parser Aeneas /' \
		application/ProductionApplicationStrictCompatibilityProof.lean > "$(PROOF_DIR)/WirelessApplicationStrictCompatibilityProof.lean"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/WirelessApplicationStrictCompatibilityProof.olean" "$(PROOF_DIR)/WirelessApplicationStrictCompatibilityProof.lean"
	$(CHECK) -R wireless -o "$(PROOF_DIR)/ProductionWirelessApplicationComposition.olean" wireless/ProductionWirelessApplicationComposition.lean
	$(call CHECK_ROOT_ELL_II,WirelessProductionApplicationEntryProof,RootExtendedLinkProof,WirelessRootEllIi,$(WIRELESS_ROOT_NORMALIZATION_STATUS))
	$(CHECK) -R wireless -o "$(PROOF_DIR)/ProductionApplicationEllIIProof.olean" wireless/ProductionApplicationEllIIProof.lean
ifeq ($(PRODUCTION_WIRELESS_ROOT_NORMALIZATION),1)
	$(CHECK) -R wireless -o "$(PROOF_DIR)/ProductionWirelessWireApplicationProof.olean" wireless/ProductionWirelessWireApplicationProof.lean
	sed -e 's/^import ProductionFormatAProof$$/import NormalizedStrictFormatAProof/' \
	    -e 's/^open Aeneas /open m_bus_parser Aeneas /' \
	    -e 's/wireless_mbus_link_layer\.core\./m_bus_parser.core./g' \
	    wireless/ProductionFormatABlockLayoutProof.lean > "$(PROOF_DIR)/NormalizedFormatABlockLayoutProof.lean"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/NormalizedFormatABlockLayoutProof.olean" "$(PROOF_DIR)/NormalizedFormatABlockLayoutProof.lean"
	$(CHECK) -R wireless -o "$(PROOF_DIR)/ProductionWirelessStrictHandoffProof.olean" wireless/ProductionWirelessStrictHandoffProof.lean
	$(CHECK) -R wireless wireless/ProductionWirelessStrictCompatibilityProof.lean
	sed -e 's/^import ProductionApplicationEntry$$/import WirelessProductionApplicationEntryProof/' \
		-e 's/^open Aeneas /open m_bus_parser Aeneas /' \
		application/ProductionResetSubcodeProof.lean > "$(PROOF_DIR)/WirelessResetSubcode.lean"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/WirelessResetSubcode.olean" "$(PROOF_DIR)/WirelessResetSubcode.lean"
	$(CHECK) -R wireless wireless/ProductionWirelessResetProof.lean
	sed -e '/^def applicableRecognized/,$$d' -e '/^import OmsCiProfile$$/d' \
		-e 's/^import WiredProductionApplicationEntryProof$$/import WirelessProductionApplicationEntryProof/' \
		application/ProductionCiRecognitionProof.lean > "$(PROOF_DIR)/WirelessCiRecognitionProof.lean"
	printf '%s\n' 'end ProductionCiRecognition' >> "$(PROOF_DIR)/WirelessCiRecognitionProof.lean"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/WirelessCiRecognitionProof.olean" "$(PROOF_DIR)/WirelessCiRecognitionProof.lean"
	$(CHECK) -R wireless wireless/ProductionWirelessUnsupportedControlProof.lean
	$(CHECK) -R wireless -o "$(PROOF_DIR)/ProductionWirelessNoTransportProof.olean" wireless/ProductionWirelessNoTransportProof.lean
ifeq ($(PRODUCTION_WIRELESS_ROOT_RECORDS),1)
	sed 's/^import ProductionConsumption$$/import ProductionWirelessRoot/' application/ProductionRecordCursorProof.lean > "$(PROOF_DIR)/WirelessRecordCursorProof.lean"
	$(call QUALIFY_ROOT_FORMAT_MODULE,WirelessRecordCursorProof)
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/WirelessRecordCursorProof.olean" "$(PROOF_DIR)/WirelessRecordCursorProof.lean"
	$(CHECK) -R wireless -o "$(PROOF_DIR)/ProductionWirelessRecordIteratorProof.olean" wireless/ProductionWirelessRecordIteratorProof.lean
ifeq ($(PRODUCTION_WIRELESS_ROOT_DIF),1)
	sed 's/^import ProductionDib$$/import ProductionWirelessRoot/' application/ProductionDibProof.lean > "$(PROOF_DIR)/WirelessDibProof.lean"
	python3 application/project_record_scan.py dif-proof "$(PROOF_DIR)/WirelessDibProof.lean"
	sed 's/^import RecordMetadataIterator$$/import ProductionWirelessRoot/' application/ProductionDifeScanProof.lean > "$(PROOF_DIR)/WirelessDifeScanProof.lean"
	sed -e 's/^import DibOnIterator$$/import WirelessDibProof/' \
	    -e 's/^import ProductionDifeScanProof$$/import WirelessDifeScanProof/' application/ProductionDifeStdProof.lean > "$(PROOF_DIR)/WirelessDifeStdProof.lean"
	sed -e 's/^import WiredRecordCursorProof$$/import WirelessRecordCursorProof/' \
	    -e 's/^import HeaderStdOnFormatMessage$$/import WirelessDifeStdProof/' application/ProductionRecordDifeErrorProof.lean > "$(PROOF_DIR)/WirelessRecordDifeErrorProof.lean"
	set -e; for module in WirelessDibProof WirelessDifeScanProof WirelessDifeStdProof; do \
	    $(call QUALIFY_ROOT_FORMAT_MODULE,$$module); \
	    $(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/$$module.olean" "$(PROOF_DIR)/$$module.lean"; \
	done
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/WirelessRecordDifeErrorProof.olean" "$(PROOF_DIR)/WirelessRecordDifeErrorProof.lean"
	$(CHECK) -R wireless wireless/ProductionWirelessRecordDifeErrorProof.lean
ifeq ($(PRODUCTION_WIRELESS_ROOT_MARKERS),1)
	python3 wireless/rebind_marker_proofs.py "$(PROOF_DIR)" $(if $(filter 1,$(PRODUCTION_WIRELESS_ROOT_INTEGER_VALUES)),--signed) $(if $(filter 1,$(PLAINTEXT_FIRST)),--plaintext-first)
ifeq ($(PRODUCTION_WIRELESS_TYPE_C_TRAVERSAL),1)
	$(call CHECK_TYPE_C_MODULES,ProductionWirelessRoot)
	python3 application/project_contextual_record_run.py marker "$(PROOF_DIR)/WirelessMarkerRecordProof.lean"
endif
	set -e; for module in WirelessMarkerHeaderSizeProof WirelessMarkerConsumptionProof WirelessMarkerStepsProof \
	    WirelessMarkerDifeScanProof WirelessMarkerDifMetadataProof WirelessMarkerVifProof WirelessMarkerProcessedProof \
	    WirelessMarkerAssemblyProof WirelessMarkerRecordProof WirelessMarkerIteratorProof; do \
	    $(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/$$module.olean" "$(PROOF_DIR)/$$module.lean"; \
	done
	$(CHECK) -R wireless wireless/ProductionWirelessMarkerRecordProof.lean
ifeq ($(PRODUCTION_WIRELESS_ROOT_INTEGER_VALUES),1)
	python3 application/project_record_len.py vif-proof "$(PROOF_DIR)/VifOnWirelessInteger.lean"
	python3 application/project_record_scan.py vif-proof "$(PROOF_DIR)/VifOnWirelessInteger.lean"
	set -e; for module in PackingOnWirelessInteger WideOnWirelessInteger NarrowOnWirelessInteger FixedOnWirelessInteger \
	    VifOnWirelessInteger WirelessSignedRecordScan WirelessSignedStd $(WIRELESS_SIGNED_SAMPLES); do \
	    $(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/$$module.olean" "$(PROOF_DIR)/$$module.lean"; \
	done
ifneq ($(PRODUCTION_WIRELESS_TYPE_C_TRAVERSAL),1)
	$(CHECK) -R wireless -o "$(PROOF_DIR)/ProductionWirelessSignedRecordProof.olean" wireless/ProductionWirelessSignedRecordProof.lean
endif
ifeq ($(PRODUCTION_WIRELESS_ROOT_BCD_VALUES),1)
ifeq ($(PRODUCTION_WIRELESS_TYPE_C_TRAVERSAL),1)
	$(call CHECK_ROOT_BCD_FIELD,ProductionWirelessRoot,Wireless)
else
	$(call CHECK_ROOT_BCD,ProductionWirelessRoot,Wireless)
	$(CHECK) -R wireless wireless/ProductionWirelessBcdRecordProof.lean
endif
	$(call CHECK_WIRELESS_HEADER_TOTAL)
	$(call CHECK_ROOT_COMPLETE_RUN,ProductionWirelessRoot,Wireless,WirelessMarkerStepsProof,WirelessMarkerRecordProof,WirelessMarkerAssemblyProof)
	sed -e 's/^import ProductionWiredFieldExtent$$/import FieldExtentOnWireless/' \
		-e 's/^import FixedOnWiredInteger$$/import FixedOnWirelessInteger/' \
		-e 's/^import BcdFastOnWired$$/import BcdFastOnWireless/' \
		-e 's/^import CalendarProofOnWiredExtent$$/import CalendarProofOnWirelessExtent/' \
		wired/ProductionWiredFixedFieldExtentProof.lean > "$(PROOF_DIR)/FixedFieldExtentOnWireless.lean"
	$(call CHECK_FORMAT_MODULE,ProductionWirelessRoot,FixedFieldExtentOnWireless)
	$(CHECK) -R application -o "$(PROOF_DIR)/ProductionFloatWireProof.olean" application/ProductionFloatWireProof.lean
	sed 's/^import ProductionWiredFieldExtent$$/import FieldExtentOnWireless/' wired/ProductionWiredReal32ExtentProof.lean > "$(PROOF_DIR)/Real32ExtentOnWireless.lean"
	$(call CHECK_FORMAT_MODULE,ProductionWirelessRoot,Real32ExtentOnWireless)
	$(CHECK) -R wireless -o "$(PROOF_DIR)/ProductionWirelessCompleteRunProof.olean" wireless/ProductionWirelessCompleteRunProof.lean
	sed -e 's/^import ProductionBcdFastProof$$/import BcdFastOnWireless/' \
		application/production-bcd/ProductionBcdFloatingProof.lean > "$(PROOF_DIR)/BcdFloatingOnWireless.lean"
	$(call CHECK_FORMAT_MODULE,ProductionWirelessRoot,BcdFloatingOnWireless)
	sed -e 's/^import ProductionBcdFloatingProof$$/import BcdFloatingOnWireless/' -e 's/core.slice.Slice.first,/core.slice.Slice.first, TrustedRustStdModel.sliceFirst,/g' \
		application/production-bcd/ProductionBcdVariableOrderProof.lean > "$(PROOF_DIR)/BcdVariableOrderOnWireless.lean"
	$(call CHECK_FORMAT_MODULE,ProductionWirelessRoot,BcdVariableOrderOnWireless)
	sed -e 's/^import ProductionFixedIntegerProof$$/import FixedOnWirelessInteger/' -e 's/core.slice.Slice.first,/core.slice.Slice.first, TrustedRustStdModel.sliceFirst,/g' \
		application/production-integer/ProductionVariableIntegerOrderProof.lean > "$(PROOF_DIR)/VariableIntegerOrderOnWireless.lean"
	$(call CHECK_FORMAT_MODULE,ProductionWirelessRoot,VariableIntegerOrderOnWireless)
	sed -e 's/^import ProjectedBcd[.]Funs$$/import ProductionWirelessRoot/' -e 's/core.slice.Slice.first,/core.slice.Slice.first, TrustedRustStdModel.sliceFirst,/g' \
		application/production-field/ProductionVariableFieldSyntaxProof.lean > "$(PROOF_DIR)/VariableFieldSyntaxOnWireless.lean"
	$(call CHECK_FORMAT_MODULE,ProductionWirelessRoot,VariableFieldSyntaxOnWireless)
	sed -e 's/^import ProductionWiredFieldExtent$$/import FieldExtentOnWireless/' \
		-e 's/^import BcdVariableOrderOnWired$$/import BcdVariableOrderOnWireless/' \
		-e 's/^import VariableIntegerOrderOnWired$$/import VariableIntegerOrderOnWireless/' \
		-e 's/^import VariableFieldSyntaxOnWired$$/import VariableFieldSyntaxOnWireless/' \
		wired/ProductionWiredVariableFieldExtentProof.lean > "$(PROOF_DIR)/VariableFieldExtentOnWireless.lean"
	$(call CHECK_FORMAT_MODULE,ProductionWirelessRoot,VariableFieldExtentOnWireless)
ifeq ($(PRODUCTION_WIRELESS_VARIABLE_INTEGER),1)
	sed 's/^import ProductionFixedIntegerProof$$/import FixedOnWirelessInteger/' application/production-integer/ProductionVariableIntegerBodyProof.lean > "$(PROOF_DIR)/VariableIntegerBodyOnWireless.lean"
	$(call CHECK_FORMAT_MODULE,ProductionWirelessRoot,VariableIntegerBodyOnWireless)
	sed -e 's/^import ProductionWiredVariableFieldExtentProof$$/import VariableFieldExtentOnWireless/' \
		-e 's/^import VariableIntegerBodyOnWired$$/import VariableIntegerBodyOnWireless/' \
		wired/ProductionWiredVariableIntegerExtentProof.lean > "$(PROOF_DIR)/VariableIntegerExtentOnWireless.lean"
	$(call CHECK_FORMAT_MODULE,ProductionWirelessRoot,VariableIntegerExtentOnWireless)
	$(CHECK) -R wireless -o "$(PROOF_DIR)/ProductionWirelessLvarCompleteRunProof.olean" wireless/ProductionWirelessLvarCompleteRunProof.lean
endif
endif
endif
endif
endif
endif
ifeq ($(PRODUCTION_WIRELESS_ROOT_TRANSPORT),1)
	python3 wireless/project_transport_proofs.py "$(PROOF_DIR)"
	set -e; for target in WirelessTransportStatusProof WirelessShortApplicationProof WirelessShortIteratorProof \
		WirelessLongManufacturerOrderProof WirelessLongManufacturerWireProof WirelessLongApplicationProof; do \
		$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/$$target.olean" "$(PROOF_DIR)/$$target.lean"; \
	done
	$(CHECK) -R wireless -o "$(PROOF_DIR)/ProductionWirelessTransportResultProof.olean" wireless/ProductionWirelessTransportResultProof.lean
ifeq ($(PRODUCTION_WIRELESS_ROOT_AFL),1)
	python3 core/reuse_production_afl_proofs.py core/AflControlsProof.lean core/AflHeaderProof.lean "$(PROOF_DIR)"
	python3 wireless/rebind_envelope_proofs.py "$(PROOF_DIR)" $(if $(filter 1,$(PRODUCTION_WIRELESS_ROOT_MESSAGE_TOTAL)),--messages) $(if $(filter 1,$(PRODUCTION_WIRELESS_OMS_GEN5)),--oms-gen5) $(if $(filter 1,$(PRODUCTION_WIRELESS_ROOT_DECRYPT)),--decrypt,$(if $(filter 1,$(PRODUCTION_WIRELESS_ROOT_MODE13)),--retain-afl))
	set -e; for target in ProductionAflControlsProof ProductionAflHeaderProof WirelessAflModeProof \
	    WirelessAuthenticationProof WirelessAflFinishProof WirelessAflNestedProof WirelessSelectApplicationProof \
	    WirelessAflFixedResponseProof WirelessAflFixedCounterProof WirelessAflFixedSemanticProof \
	    NestedEllDispatchOnWireless AflCommandReturnOnWireless AflFixedReturnOnWireless \
	    EnvelopeReturnOnWireless MessageReturnOnWireless; do \
	    $(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/$$target.olean" "$(PROOF_DIR)/$$target.lean"; \
	done
	$(CHECK) -R wireless -o "$(PROOF_DIR)/ProductionWirelessEnvelopeReturnProof.olean" wireless/ProductionWirelessEnvelopeReturnProof.lean
	$(CHECK) -R wireless -o "$(PROOF_DIR)/ProductionWirelessNestedEllProof.olean" wireless/ProductionWirelessNestedEllProof.lean
	$(CHECK) -R wireless wireless/ProductionWirelessAflHeaderErrorProof.lean
ifeq ($(PRODUCTION_WIRELESS_ROOT_MODE13),1)
	set -e; targets=$$(python3 tools/reuse_wired_mode13_proofs.py . "$(PROOF_DIR)" --wireless); \
	for target in WirelessAflShortProof WirelessAflLongProof $$targets; do \
	    $(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/$$target.olean" "$(PROOF_DIR)/$$target.lean"; \
	done
	$(CHECK) -R wireless wireless/ProductionWirelessMode13Proof.lean
endif
ifeq ($(PRODUCTION_WIRELESS_ROOT_DECRYPT),1)
	set -e; workers=$$(python3 tools/reuse_wired_decrypt_proofs.py core "$(PROOF_DIR)" --wireless); \
	for target in WirelessAflShortProof WirelessAflLongProof WirelessProductionTplDecryptProof \
	    WirelessShortTplDispatcherProof $$workers AflWorkerDispatchOnWireless; do \
	    $(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/$$target.olean" "$(PROOF_DIR)/$$target.lean"; \
	done
	$(CHECK) -R wireless wireless/ProductionWirelessAflDecryptProof.lean
	$(CHECK) -R core -o "$(PROOF_DIR)/WireManufacturerEncodeOnWireless.olean" core/WireManufacturerEncodeProof.lean
	$(CHECK) -R core core/Mode10WireIdentityProof.lean
endif
ifeq ($(PRODUCTION_WIRELESS_ROOT_MESSAGE_TOTAL),1)
	set -e; for target in WirelessMessageProof WirelessMessagePublicProof WirelessMessageShortTransportHeader WirelessMessageTransportProof \
	    WirelessFormatSignatureProof WirelessFormatFrameProof WirelessFormatPaddingProof WirelessCompactHeaderProof WirelessSitpProof \
	    WirelessMessageTotalProof WirelessClockProof ProductionWirelessClockProof MessageExactOnWireless; do \
	    $(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/$$target.olean" "$(PROOF_DIR)/$$target.lean"; \
	done
	$(call CHECK_WIRE_CONTROL,Wireless,$(WIRELESS_CLOCK_PROFILE))
	$(CHECK) -R wireless -o "$(PROOF_DIR)/ProductionWirelessMessageExactProof.olean" wireless/ProductionWirelessMessageExactProof.lean
	sed -e 's/^import ProductionWiredMessageExactProof$$/import MessageExactOnWireless/' \
	    -e 's/^import WiredSitpProof$$/import WirelessSitpProof/' \
	    -e 's/^import WiredCompactHeaderProof$$/import WirelessCompactHeaderProof/' \
	    -e 's/ProductionWiredMessageExact/ProductionWirelessMessageExact/g' \
	    application/ProductionTypedMessageProof.lean > "$(PROOF_DIR)/WirelessTypedMessageProof.lean"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/WirelessTypedMessageProof.olean" "$(PROOF_DIR)/WirelessTypedMessageProof.lean"
	$(CHECK) -R wireless wireless/ProductionWirelessTypedMessageProof.lean
ifeq ($(PRODUCTION_WIRELESS_ROOT_BCD_VALUES),1)
	$(call CHECK_FORMAT_WITH_WIRELESS_RECORDS)
else
	$(call CHECK_FORMAT_RAW,ProductionWirelessRoot)
	$(call CHECK_FORMAT_METADATA,ProductionWirelessRoot)
endif
	$(call CHECK_FORMAT_VALIDATION,ProductionWirelessRoot)
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/FormatPayloadReturnOnWireless.olean" "$(PROOF_DIR)/FormatPayloadReturnOnWireless.lean"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/MessageClosureOnWireless.olean" "$(PROOF_DIR)/MessageClosureOnWireless.lean"
	$(CHECK) -R wireless -o "$(PROOF_DIR)/ProductionWirelessAllReturnProof.olean" wireless/ProductionWirelessAllReturnProof.lean
	sed -e 's/^import ProductionWiredAllReturnProof$$/import ProductionWirelessAllReturnProof/' \
	    -e 's/^import WiredApplicationStrictCompatibilityProof$$/import WirelessApplicationStrictCompatibilityProof/' \
	    application/ProductionStrictAdmission.lean > "$(PROOF_DIR)/ProductionStrictAdmission.lean"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/ProductionStrictAdmission.olean" "$(PROOF_DIR)/ProductionStrictAdmission.lean"
	$(CHECK) -R wireless -o "$(PROOF_DIR)/ProductionWirelessStrictAdmission.olean" wireless/ProductionWirelessStrictAdmission.lean
ifeq ($(PRODUCTION_WIRELESS_PARSE_AND_TRAVERSE),1)
	$(CHECK) -R wireless -o "$(PROOF_DIR)/ProductionWirelessParseAndTraverseProof.olean" wireless/ProductionWirelessParseAndTraverseProof.lean
ifneq ($(PRODUCTION_WIRELESS_TYPE_C_TRAVERSAL),1)
	sed -e 's/^import ProductionVariableFieldSyntaxProof$$/import VariableFieldSyntaxOnWireless/' application/production-field/ProductionFieldExtrasProof.lean > "$(PROOF_DIR)/FieldExtrasOnWireless.lean"
	$(call CHECK_FORMAT_MODULE,ProductionWirelessRoot,FieldExtrasOnWireless)
	sed -e 's/^import ProductionVariableIntegerOrderProof$$/import VariableIntegerOrderOnWireless/' \
		-e 's/^import ProductionVariableIntegerBodyProof$$/import VariableIntegerBodyOnWireless/' \
		-e 's/^import ProductionBcdVariableOrderProof$$/import BcdVariableOrderOnWireless/' \
		-e 's/^import ProductionFieldExtrasProof$$/import FieldExtrasOnWireless/' \
		application/production-field/ProductionVariableFieldCoreProof.lean > "$(PROOF_DIR)/VariableFieldCoreOnWireless.lean"
	$(call CHECK_FORMAT_MODULE,ProductionWirelessRoot,VariableFieldCoreOnWireless)
	sed -e 's/^import ProductionVariableFieldCoreProof$$/import VariableFieldCoreOnWireless/' \
		-e 's/^import ProductionBcdFastProof$$/import BcdFastOnWireless/' \
		-e 's/^import ProductionCalendarProof$$/import CalendarProofOnWirelessExtent/' \
		application/production-field/ProductionFieldsCoreProof.lean > "$(PROOF_DIR)/FieldsCoreOnWireless.lean"
	$(call CHECK_FORMAT_MODULE,ProductionWirelessRoot,FieldsCoreOnWireless)
	sed -e 's/^import RecordLabelsOnWiredRecords$$/import RecordLabelsOnWireless/' \
		-e 's/^import HeaderStdOnFormatMessage$$/import WirelessSignedStd/' \
		-e 's/^import TrustedSizeOnWiredRecords$$/import TrustedSizeOnWireless/' \
		wired/ProductionInverseLabelProof.lean > "$(PROOF_DIR)/InverseLabelOnWireless.lean"
	$(call CHECK_FORMAT_MODULE,ProductionWirelessRoot,InverseLabelOnWireless)
	sed -e 's/^import RecordCompleteRunOnWired$$/import RecordCompleteRunOnWireless/' \
		-e 's/^import FieldsCoreOnWired$$/import FieldsCoreOnWireless/' \
		-e 's/^import ProductionInverseLabelProof$$/import InverseLabelOnWireless/' \
		application/ProductionDescriptorRecordCoreProof.lean > "$(PROOF_DIR)/DescriptorRecordCoreOnWireless.lean"
	$(call CHECK_FORMAT_MODULE,ProductionWirelessRoot,DescriptorRecordCoreOnWireless)
	$(CHECK) -R wireless -o "$(PROOF_DIR)/ProductionWirelessDescriptorRecordProof.olean" wireless/ProductionWirelessDescriptorRecordProof.lean
	$(call CHECK_PROCESSED_METADATA,ProductionWirelessRoot,TrustedSizeOnWireless)
	$(call CHECK_RAW_DESCRIPTOR_PREDICTION,ProductionWirelessRoot,WirelessRecordCursorProof)
	sed 's/^import ProductionDescriptorRecordCoreOnWired$$/import DescriptorRecordCoreOnWireless/' application/ProductionRecordRecoveryCoreProof.lean > "$(PROOF_DIR)/RecordRecoveryCoreOnWireless.lean"
	$(call CHECK_FORMAT_MODULE,ProductionWirelessRoot,RecordRecoveryCoreOnWireless)
	$(if $(filter 1,$(PRODUCTION_WILDCARD_READOUT)),$(call CHECK_VIF_CATALOG_CURSOR,RecordRecoveryCoreOnWireless))
	$(CHECK) -R wireless -o "$(PROOF_DIR)/ProductionWirelessRecordRecoveryProof.olean" wireless/ProductionWirelessRecordRecoveryProof.lean
	$(CHECK) -R application -o "$(PROOF_DIR)/OmsAlternateQuantityRows.olean" application/OmsAlternateQuantityRows.lean
endif
endif
endif
endif
ifeq ($(PRODUCTION_WIRELESS_ROOT_RECORDS),1)
	$(CHECK) -R application -o "$(PROOF_DIR)/ProductionTransportPayloadProof.olean" application/ProductionTransportPayloadProof.lean
	$(CHECK) -R wireless -o "$(PROOF_DIR)/ProductionWirelessTransportIteratorProof.olean" wireless/ProductionWirelessTransportIteratorProof.lean
ifneq ($(PRODUCTION_WIRELESS_TYPE_C_TRAVERSAL),1)
ifeq ($(PRODUCTION_WIRELESS_ROOT_INTEGER_VALUES),1)
	$(CHECK) -R application -o "$(PROOF_DIR)/ProductionTransportSignedSelectionProof.olean" application/ProductionTransportSignedSelectionProof.lean
	$(CHECK) -R wireless wireless/ProductionWirelessTransportSignedProof.lean
endif
endif
endif
endif
endif
endif
endif

.PHONY: production-wireless-dispatch
production-wireless-dispatch: tools
	@test -n "$(PRODUCTION_PARSER_ROOT)" || { echo 'Set PRODUCTION_PARSER_ROOT to the production repository'; exit 1; }
	@set -e; projection=$$(mktemp -d "$(PROOF_DIR)/wireless-root-source.XXXXXX"); \
		git -C "$(PRODUCTION_PARSER_ROOT)" archive --output="$$projection/product.tar" HEAD; \
		tar -xf "$$projection/product.tar" -C "$$projection"; \
		python3 tools/project_wireless_root.py "$$projection/src/mbus_data.rs" "$$projection/crates/m-bus-application-layer/src/lib.rs"; \
		cd "$$projection"; \
		$(CHARON) --start-from '{impl core::convert::TryFrom for crate::mbus_data::MbusData}::try_from' \
			--start-from 'crate::mbus_data::_::parse_strict_wireless_afl' --start-from 'crate::mbus_data::_::from_crc_free' \
			--opaque 'crate::mbus_data::{impl core::convert::TryFrom<_> for crate::mbus_data::MbusData<wired_mbus_link_layer::WiredFrame>}::try_from' \
			--opaque m_bus_application_layer --opaque wired_mbus_link_layer --opaque wireless_mbus_link_layer \
			--include wireless_mbus_link_layer::WirelessFrame --include m_bus_application_layer::extended_link_layer::EllFormat \
			--include m_bus_application_layer::UserDataBlock --include m_bus_application_layer::DataRecords \
			--include m_bus_application_layer::LongTplHeader --include m_bus_application_layer::parse_data_records \
			--include 'm_bus_application_layer::_::new' --include 'm_bus_application_layer::_::with_wire_order' \
			$(ROOT_RECORD_FLAGS) --dest-file "$(PROOF_DIR)/projected_wireless_root.llbc" -- --lib --locked
	$(EXTRACT) "$(PROOF_DIR)/projected_wireless_root.llbc"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/ProjectedWirelessRoot.olean" "$(PROOF_DIR)/ProjectedWirelessRoot.lean"
	$(call CHECK_ROOT_RECORD_SELECTION,ProjectedWirelessRoot,WirelessDispatchRecordSelection)
	$(CHECK) -R wireless wireless/ProductionWirelessDispatchProof.lean

.PHONY: production-complete-wired-lowered
production-complete-wired-lowered: tools
	@test -n "$(PRODUCTION_PARSER_ROOT)" || { echo 'Set PRODUCTION_PARSER_ROOT to the production repository'; exit 1; }
	cd "$(PRODUCTION_PARSER_ROOT)" && $(CHARON) \
		--start-from crate::mbus_data::parse_complete_wired_frame \
		--include 'wired_mbus_link_layer::*' --include wired_mbus_link_layer::validate_checksum --include 'm_bus_core::*' \
		--dest-file "$(PROOF_DIR)/production_complete_wired_source.llbc" -- --lib --locked --features std
	python3 tools/lower_slice_metadata.py complete-wired "$(PROOF_DIR)/production_complete_wired_source.llbc" "$(PROOF_DIR)/production_complete_wired_lowered.llbc"
	$(EXTRACT) "$(PROOF_DIR)/production_complete_wired_lowered.llbc"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/ProductionCompleteWiredLowered.olean" "$(PROOF_DIR)/ProductionCompleteWiredLowered.lean"
	set -e; for spec in ProductionWiredChecksumProof:CompleteLegacyChecksumProof ProductionShortFrameProof:CompleteLegacyShortProof ProductionWiredProof:CompleteLegacyWiredProof; do \
		source=$$(printf '%s' "$$spec" | cut -d: -f1); target=$$(printf '%s' "$$spec" | cut -d: -f2); \
		sed -e 's/^import ProductionWired$$/import ProductionCompleteWiredLowered/' \
			-e 's/^import ProductionWiredChecksumProof$$/import CompleteLegacyChecksumProof/' \
			-e 's/^import ProductionShortFrameProof$$/import CompleteLegacyShortProof/' \
			-e 's/wired_mbus_link_layer\.m_bus_core/m_bus_core/g' \
			-e 's/wired_mbus_link_layer\.core/m_bus_parser.core/g' \
			-e 's/^open Aeneas /open m_bus_parser Aeneas /' \
			"wired/$$source.lean" > "$(PROOF_DIR)/$$target.lean"; \
		$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/$$target.olean" "$(PROOF_DIR)/$$target.lean"; \
	done
	$(CHECK) -R wired wired/ProductionCompleteWiredProof.lean

production-format-a: crc-polynomial
	@test -n "$(PRODUCTION_FORMAT_A_CRATE)" || { echo 'Set PRODUCTION_FORMAT_A_CRATE to the production wireless-mbus-link-layer directory'; exit 1; }
	set -e; scratch=$$(mktemp -d "$(PROOF_DIR)/strict-format-a.XXXXXX"); trap 'rm -rf "$$scratch"' EXIT; \
		product=$$(git -C "$(PRODUCTION_FORMAT_A_CRATE)" rev-parse --show-toplevel); \
		git -C "$$product" archive HEAD > "$$scratch/source.tar"; \
		tar -xf "$$scratch/source.tar" -C "$$scratch"; \
		python3 wireless/project_format_a.py "$$scratch/crates/wireless-mbus-link-layer/src/lib.rs"; \
		cd "$$scratch/crates/wireless-mbus-link-layer"; $(CHARON) \
		--start-from crate::FormatAFrame::new_strict --start-from crate::crc16_en13757 \
		--include 'core::option::_::branch' --include 'crc16::*' \
		--dest-file "$(PROOF_DIR)/production_format_a.llbc" -- --lib --locked
	$(EXTRACT) "$(PROOF_DIR)/production_format_a.llbc"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/ProductionFormatA.olean" "$(PROOF_DIR)/ProductionFormatA.lean"
	$(CHECK) -R wireless -o "$(PROOF_DIR)/ProductionFormatAProof.olean" wireless/ProductionFormatAProof.lean
	$(CHECK) -R wireless -o "$(PROOF_DIR)/FormatAValidationMath.olean" wireless/FormatAValidationMath.lean
	$(CHECK) -R wireless -o "$(PROOF_DIR)/ProductionFormatABlockLayoutProof.olean" wireless/ProductionFormatABlockLayoutProof.lean
	sed 's/^import FormatA$$/import ProductionFormatA/' wireless/WirelessCrcProof.lean > "$(PROOF_DIR)/ProductionFormatACrcProof.lean"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/ProductionFormatACrcProof.olean" "$(PROOF_DIR)/ProductionFormatACrcProof.lean"
	$(CHECK) -R wireless -o "$(PROOF_DIR)/ProductionFormatAValidatorSpec.olean" wireless/ProductionFormatAValidatorSpec.lean
	$(CHECK) -R wireless -o "$(PROOF_DIR)/FormatAValidatorCoreProof.olean" wireless/FormatAValidatorCoreProof.lean
	$(CHECK) -R wireless wireless/ActualFormatAValidatorProof.lean

strip-format-a: wireless
	$(CHECK) -R wireless wireless/StripFormatAProof.lean

long-transport: wire-bytes
	cd ../crates/m-bus-application-layer && $(CHARON) \
		--start-from crate::parse_application_layer --start-from crate::parse_application_layer_strict_afl \
		--opaque crate::application_message --include crate::application_message::ApplicationMessage \
		--include crate::extended_link_layer::ExtendedLinkLayer --include crate::extended_link_layer::EllFormat \
		--opaque 'crate::_::parse_authenticated_transport' --opaque crate::parse_extended_nested \
		--opaque crate::parse_ell_application \
		--start-from crate::LongTplHeader::parse --start-from crate::parse_long_user_data --start-from crate::ShortTplHeader::parse \
		--include 'm_bus_core::*' --include 'bitflags::*' \
		--dest-file "$(PROOF_DIR)/long_transport.llbc" -- --lib --locked
	$(EXTRACT) "$(PROOF_DIR)/long_transport.llbc"
	$(LEAN) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/LongTransport.olean" "$(PROOF_DIR)/LongTransport.lean"
	@set -e; for source in core/IdentificationProof core/ManufacturerCodeProof wireless/DeviceTotal; do \
		name=$${source##*/}; \
		sed -e 's/^import FormatA$$/import LongTransport/' -e 's/wireless_mbus_link_layer/m_bus_application_layer/g' "$$source.lean" > "$(PROOF_DIR)/Long$$name.lean"; \
		$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/Long$$name.olean" "$(PROOF_DIR)/Long$$name.lean"; \
	done
	sed 's/^import ApplicationEntry$$/import LongTransport/' application/ShortTransportStatusProof.lean > "$(PROOF_DIR)/LongShortTransportStatus.lean"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/LongShortTransportStatus.olean" "$(PROOF_DIR)/LongShortTransportStatus.lean"
	sed 's/^import ShortTransportStatusProof$$/import LongShortTransportStatus/' application/ShortTransportHeaderProof.lean > "$(PROOF_DIR)/LongShortTransportHeader.lean"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/LongShortTransportHeader.olean" "$(PROOF_DIR)/LongShortTransportHeader.lean"
	$(CHECK) -R application application/LongTplHeaderProof.lean
	$(CHECK) -R application -o "$(PROOF_DIR)/LongTransportProof.olean" application/LongTransportProof.lean
	$(CHECK) -R application -o "$(PROOF_DIR)/LongTransportEntryProof.olean" application/LongTransportEntryProof.lean
	$(CHECK) -R application application/LegacyManufacturerOrderProof.lean
	$(CHECK) -R application application/LongPublicDispatchProof.lean

short-transport: wire-bytes
	cd ../crates/m-bus-application-layer && $(CHARON) \
		--start-from crate::ShortTplHeader::parse --start-from crate::ShortTplHeader::is_encrypted \
		--include m_bus_core::ConfigurationField --include m_bus_core::SecurityMode \
		--include 'm_bus_core::_::from_bytes' --include 'm_bus_core::_::from_bits' \
		--include 'm_bus_core::_::security_mode' --include 'bitflags::*' \
		--dest-file "$(PROOF_DIR)/short_transport.llbc" -- --lib --locked
	$(EXTRACT) "$(PROOF_DIR)/short_transport.llbc"
	$(LEAN) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/ShortTransport.olean" "$(PROOF_DIR)/ShortTransport.lean"
	sed 's/^import ApplicationEntry$$/import ShortTransport/' application/ShortTransportStatusProof.lean > "$(PROOF_DIR)/ShortTransportStatus.lean"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/ShortTransportStatus.olean" "$(PROOF_DIR)/ShortTransportStatus.lean"
	sed 's/^import ShortTransportStatusProof$$/import ShortTransportStatus/' application/ShortTransportHeaderProof.lean > "$(PROOF_DIR)/ShortTransportHeader.lean"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/ShortTransportHeader.olean" "$(PROOF_DIR)/ShortTransportHeader.lean"
	$(CHECK) -R application application/ShortTransportProof.lean

public-record-conversion: tools
	cd ../crates/m-bus-application-layer && $(CHARON) \
		--start-from '{impl core::convert::TryFrom for crate::data_record::DataRecord}::try_from' \
		--opaque 'crate::data_record::_::parse' --opaque crate::data_information::DataType \
		--dest-file "$(PROOF_DIR)/public_record_conversion.llbc" -- --lib --locked $(RECORD_FEATURES)
	$(EXTRACT) "$(PROOF_DIR)/public_record_conversion.llbc"
	$(call QUALIFY_VIF_TYPES,$(PROOF_DIR)/PublicRecordConversion.lean)
	$(LEAN) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/PublicRecordConversion.olean" "$(PROOF_DIR)/PublicRecordConversion.lean"
	$(CHECK) -R application application/PublicRecordConversionProof.lean

record-model: tools
	cd ../crates/m-bus-application-layer && $(CHARON) \
		$(RECORD_EXTRACTION_FLAGS) \
		--dest-file "$(PROOF_DIR)/record_size.llbc" -- --lib --locked $(RECORD_FEATURES)
	$(EXTRACT) "$(PROOF_DIR)/record_size.llbc"
	$(call QUALIFY_VIF_TYPES,$(PROOF_DIR)/RecordSize.lean)
	$(call DECLARE_FLOAT_TYPES,$(PROOF_DIR)/RecordSize.lean)
	$(LEAN) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/RecordSize.olean" "$(PROOF_DIR)/RecordSize.lean"

record-field-width: tools
	$(CHECK) -R application -o "$(PROOF_DIR)/RecordFieldWidth.olean" application/RecordFieldWidth.lean

production-field-size: record-field-width
	@test -n "$(PRODUCTION_APPLICATION_CRATE)" || { echo 'Set PRODUCTION_APPLICATION_CRATE to the production m-bus-application-layer directory'; exit 1; }
	cd "$(PRODUCTION_APPLICATION_CRATE)" && $(CHARON) \
		--start-from crate::data_information::DataFieldCoding::data_size \
		--include 'core::option::_::branch' \
		--dest-file "$(PROOF_DIR)/production_field_size.llbc" -- --lib --locked
	$(EXTRACT) "$(PROOF_DIR)/production_field_size.llbc"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/ProductionFieldSize.olean" "$(PROOF_DIR)/ProductionFieldSize.lean"
	$(CHECK) -R application application/ProductionFieldSizeProof.lean

production-text-order: tools
	@test -n "$(PRODUCTION_APPLICATION_CRATE)" || { echo 'Set PRODUCTION_APPLICATION_CRATE to the production m-bus-application-layer directory'; exit 1; }
	cd "$(PRODUCTION_APPLICATION_CRATE)" && $(CHARON) \
		--start-from crate::data_information::TextUnit::new \
		--start-from '{impl core::cmp::PartialEq for crate::data_information::TextUnit}::eq' \
		--dest-file "$(PROOF_DIR)/production_text.llbc" -- --lib --locked --no-default-features
	"$(AENEAS_HOME)/aeneas" -backend lean -filter-trait-methods -dest "$(PROOF_DIR)" "$(PROOF_DIR)/production_text.llbc"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/ProductionText.olean" "$(PROOF_DIR)/ProductionText.lean"
	$(CHECK) -R application application/ProductionTextProof.lean

.PHONY: production-text-render
production-text-render: tools
	@test -n "$(PRODUCTION_APPLICATION_CRATE)" || { echo 'Set PRODUCTION_APPLICATION_CRATE to the production m-bus-application-layer directory'; exit 1; }
	cd "$(PRODUCTION_APPLICATION_CRATE)" && $(CHARON) \
		--start-from '{impl core::convert::From for alloc::string::String}::from' \
		--dest-file "$(PROOF_DIR)/TextString.llbc" -- --lib --locked --features std
	"$(AENEAS_HOME)/aeneas" -backend lean -filter-trait-methods -dest "$(PROOF_DIR)" "$(PROOF_DIR)/TextString.llbc"
	awk '{ fixes += gsub(/Std[.]U8 → Result Char → Std[.]U8/, "(Std.U8 → Result Char) → Std.U8"); print } \
		END { if (fixes != 2) exit 1 }' "$(PROOF_DIR)/TextString.lean" > "$(PROOF_DIR)/TextString.lean.tmp"
	mv "$(PROOF_DIR)/TextString.lean.tmp" "$(PROOF_DIR)/TextString.lean"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/TextString.olean" "$(PROOF_DIR)/TextString.lean"
	$(CHECK) -R application application/ProductionTextStringProof.lean

production-field-size-trusted: record-field-width trusted-rust-std-model
	@test -n "$(PRODUCTION_APPLICATION_CRATE)" || { echo 'Set PRODUCTION_APPLICATION_CRATE to the production m-bus-application-layer directory'; exit 1; }
	cd "$(PRODUCTION_APPLICATION_CRATE)" && $(CHARON) \
		--start-from crate::data_information::DataFieldCoding::data_size \
		--include 'core::option::_::branch' --include 'core::option::_::from_residual' \
		--dest-file "$(PROOF_DIR)/trusted_production_field_size.llbc" -- --lib --locked
	mkdir -p "$(PROOF_DIR)/TrustedProductionFieldSize"
	"$(AENEAS_HOME)/aeneas" -backend lean -split-files -dest "$(PROOF_DIR)/TrustedProductionFieldSize" "$(PROOF_DIR)/trusted_production_field_size.llbc"
	cp application/TrustedProductionFieldSizeExternals.lean "$(PROOF_DIR)/TrustedProductionFieldSize/FunsExternal.lean"
	for model in Types FunsExternal Funs; do \
		$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/TrustedProductionFieldSize/$$model.olean" "$(PROOF_DIR)/TrustedProductionFieldSize/$$model.lean" || exit 1; \
	done
	sed 's/^import ProductionFieldSize$$/import TrustedProductionFieldSize.Funs/' application/ProductionFieldSizeProof.lean > "$(PROOF_DIR)/TrustedProductionFieldSizeConditional.lean"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/TrustedProductionFieldSizeConditional.olean" "$(PROOF_DIR)/TrustedProductionFieldSizeConditional.lean"
	$(CHECK) -R application application/TrustedProductionFieldSizeProof.lean

record-size-plaintext-first:
	LEAN_PATH="$(PROOF_DIR)/plaintext-first:$$LEAN_PATH" $(MAKE) record-size PROOF_DIR="$(PROOF_DIR)/plaintext-first" \
		PLAINTEXT_FIRST=1

record-size: record-model record-field-width integer-wire-math
	sed 's/^import BcdDecode$$/import RecordSize/' application/BcdDecodeProof.lean > "$(PROOF_DIR)/RecordBcdDecode.lean"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/RecordBcdDecode.olean" "$(PROOF_DIR)/RecordBcdDecode.lean"
	sed 's/^import FieldDecodeBcd$$/import RecordBcdDecode/' application/BcdFieldProof.lean > "$(PROOF_DIR)/RecordBcdFieldProof.lean"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/RecordBcdFieldProof.olean" "$(PROOF_DIR)/RecordBcdFieldProof.lean"
	sed 's/^import BinaryInteger$$/import RecordSize/' application/BinaryIntegerProof.lean > "$(PROOF_DIR)/RecordBinaryInteger.lean"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/RecordBinaryInteger.olean" "$(PROOF_DIR)/RecordBinaryInteger.lean"
	sed 's/^import FieldDecodeInteger$$/import RecordBinaryInteger/' application/IntegerFieldProof.lean > "$(PROOF_DIR)/RecordIntegerFieldProof.lean"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/RecordIntegerFieldProof.olean" "$(PROOF_DIR)/RecordIntegerFieldProof.lean"
	sed 's/^import FieldDecode$$/import RecordSize/' application/CalendarWireValues.lean > "$(PROOF_DIR)/CalendarOnRecordSize.lean"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/CalendarOnRecordSize.olean" "$(PROOF_DIR)/CalendarOnRecordSize.lean"
	sed 's/^import CalendarWireValues$$/import CalendarOnRecordSize/' application/CalendarFieldProof.lean > "$(PROOF_DIR)/RecordCalendarFieldProof.lean"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/RecordCalendarFieldProof.olean" "$(PROOF_DIR)/RecordCalendarFieldProof.lean"
	$(CHECK) -R application -o "$(PROOF_DIR)/DataFieldProof.olean" application/DataFieldProof.lean
	$(CHECK) -R application -o "$(PROOF_DIR)/RecordSizeProof.olean" application/RecordSizeProof.lean
	$(CHECK) -R application -o "$(PROOF_DIR)/RecordRecoveryProof.olean" application/RecordRecoveryProof.lean
	$(CHECK) -R application -o "$(PROOF_DIR)/RecordAssemblyProof.olean" application/RecordAssemblyProof.lean
	$(CHECK) -R application -o "$(PROOF_DIR)/RecordHeaderSizeProof.olean" application/RecordHeaderSizeProof.lean
	sed 's/^import ValueExtensions$$/import RecordSize/' application/ValueExtensionsProof.lean > "$(PROOF_DIR)/RecordValueExtensions.lean"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/RecordValueExtensions.olean" "$(PROOF_DIR)/RecordValueExtensions.lean"
	$(CHECK) -R application -o "$(PROOF_DIR)/PlaintextVifeProof.olean" application/PlaintextVifeProof.lean
	$(CHECK) -R application -o "$(PROOF_DIR)/PlaintextVifSpec.olean" application/PlaintextVifSpec.lean
	cp "application/$(VIF_LAYOUT_PROOF).lean" "$(PROOF_DIR)/OrderedPlaintextProof.lean"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/OrderedPlaintextProof.olean" "$(PROOF_DIR)/OrderedPlaintextProof.lean"
	$(CHECK) -R application -o "$(PROOF_DIR)/RecordValueHeaderProof.olean" application/RecordValueHeaderProof.lean
	$(CHECK) -R application -o "$(PROOF_DIR)/RecordParseConsumptionProof.olean" application/RecordParseConsumptionProof.lean
	$(CHECK) -R application -o "$(PROOF_DIR)/RecordIteratorProof.olean" application/RecordIteratorProof.lean
	$(CHECK) -R application -o "$(PROOF_DIR)/RecordCalendarProof.olean" application/RecordCalendarProof.lean
	sed 's/^import DateTimeCoding$$/import RecordSize/' application/DateTimeCodingProof.lean > "$(PROOF_DIR)/RecordDateTimeCoding.lean"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/RecordDateTimeCoding.olean" "$(PROOF_DIR)/RecordDateTimeCoding.lean"
	sed 's/^import PublicRecordConversion$$/import RecordSize/' application/PublicRecordConversionProof.lean > "$(PROOF_DIR)/RecordPublicConversion.lean"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/RecordPublicConversion.olean" "$(PROOF_DIR)/RecordPublicConversion.lean"
	$(CHECK) -R application -o "$(PROOF_DIR)/RecordHeaderProof.olean" application/RecordHeaderProof.lean
	$(CHECK) -R application -o "$(PROOF_DIR)/PublicRecordHeaderProof.olean" application/PublicRecordHeaderProof.lean
	$(CHECK) -R application application/PublicCalendarProof.lean
	$(CHECK) -R application application/PublicIntegerRecordProof.lean
	sed 's/^import FieldDecode$$/import RecordSize/' application/TextFieldProof.lean > "$(PROOF_DIR)/RecordTextFieldProof.lean"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/RecordTextFieldProof.olean" "$(PROOF_DIR)/RecordTextFieldProof.lean"
	$(CHECK) -R application application/PublicTextRecordProof.lean
	$(CHECK) -R application application/PublicBcdRecordProof.lean
	$(CHECK) -R application -o "$(PROOF_DIR)/UnsignedBcdReversalProof.olean" application/UnsignedBcdReversalProof.lean
	$(CHECK) -R application -o "$(PROOF_DIR)/SignedBcdOrderProof.olean" application/SignedBcdOrderProof.lean
	$(CHECK) -R application -o "$(PROOF_DIR)/FourDigitBcdCoreProof.olean" application/FourDigitBcdCoreProof.lean
	$(CHECK) -R application -o "$(PROOF_DIR)/UnsignedBcdRecordCoreProof.olean" application/UnsignedBcdRecordCoreProof.lean
	$(CHECK) -R application application/FourDigitBcdProof.lean
	$(CHECK) -R application -o "$(PROOF_DIR)/SignedBcdRecordCoreProof.olean" application/SignedBcdRecordCoreProof.lean
	$(CHECK) -R application application/SignedBcdRecordProof.lean
	$(CHECK) -R application application/SignedBcdRunProof.lean
	$(CHECK) -R application -o "$(PROOF_DIR)/SpecialDifRecordProof.olean" application/SpecialDifRecordProof.lean
	$(CHECK) -R application application/SpecialDifStreamProof.lean
	$(CHECK) -R application application/RecordCalendarIteratorProof.lean

compact-signature: crc-polynomial
	cd ../crates/m-bus-application-layer && $(CHARON) \
		--start-from crate::compact::format_signature \
		--dest-file "$(PROOF_DIR)/compact_signature.llbc" -- --lib --locked
	$(EXTRACT) "$(PROOF_DIR)/compact_signature.llbc"
	$(LEAN) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/CompactSignature.olean" "$(PROOF_DIR)/CompactSignature.lean"
	$(CHECK) -R application -o "$(PROOF_DIR)/CompactSignatureProof.olean" application/CompactSignatureProof.lean

.PHONY: production-compact-signature
production-compact-signature: crc-polynomial
	@test -n "$(PRODUCTION_APPLICATION_CRATE)" || { echo 'Set PRODUCTION_APPLICATION_CRATE to the production m-bus-application-layer directory'; exit 1; }
	cd "$(PRODUCTION_APPLICATION_CRATE)" && $(CHARON) \
		--start-from crate::compact::format_signature \
		--dest-file "$(PROOF_DIR)/production_compact_signature.llbc" -- --lib --locked --no-default-features
	$(EXTRACT) "$(PROOF_DIR)/production_compact_signature.llbc"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/ProductionCompactSignature.olean" "$(PROOF_DIR)/ProductionCompactSignature.lean"
	sed 's/^import CompactSignature$$/import ProductionCompactSignature/' application/CompactSignatureProof.lean > "$(PROOF_DIR)/ProductionCompactSignatureProof.lean"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/ProductionCompactSignatureProof.olean" "$(PROOF_DIR)/ProductionCompactSignatureProof.lean"

.PHONY: production-wireless-crc production-crc-agreement
production-wireless-crc: crc-polynomial
	@test -n "$(PRODUCTION_WIRELESS_CRATE)" || { echo 'Set PRODUCTION_WIRELESS_CRATE to the production wireless-mbus-link-layer directory'; exit 1; }
	cd "$(PRODUCTION_WIRELESS_CRATE)" && $(CHARON) \
		--start-from crate::crc16_en13757 --include 'crc16::*' \
		--dest-file "$(PROOF_DIR)/production_wireless_crc.llbc" -- --lib --locked --no-default-features
	$(EXTRACT) "$(PROOF_DIR)/production_wireless_crc.llbc"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/ProductionWirelessCrc.olean" "$(PROOF_DIR)/ProductionWirelessCrc.lean"
	sed 's/^import FormatA$$/import ProductionWirelessCrc/' wireless/WirelessCrcProof.lean > "$(PROOF_DIR)/ProductionWirelessCrcProof.lean"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/ProductionWirelessCrcProof.olean" "$(PROOF_DIR)/ProductionWirelessCrcProof.lean"

production-crc-agreement: production-compact-signature production-wireless-crc
	sed -e 's/^import CompactSignatureProof$$/import ProductionCompactSignatureProof/' \
		-e 's/^import WirelessCrcProof$$/import ProductionWirelessCrcProof/' \
		core/CrcAgreement.lean > "$(PROOF_DIR)/ProductionCrcAgreement.lean"
	$(CHECK) -R "$(PROOF_DIR)" "$(PROOF_DIR)/ProductionCrcAgreement.lean"

crc-agreement: compact-signature wireless
	$(CHECK) -R core core/CrcAgreement.lean

.PHONY: production-compact-header-lowered
production-compact-header-lowered: wire-bytes
	@test -n "$(PRODUCTION_APPLICATION_CRATE)" || { echo 'Set PRODUCTION_APPLICATION_CRATE to the production m-bus-application-layer directory'; exit 1; }
	cd "$(PRODUCTION_APPLICATION_CRATE)" && $(CHARON) \
		--start-from crate::compact::CompactFrame::parse --start-from crate::data_information::DataFieldCoding::data_size \
		--include m_bus_core::ApplicationLayerError \
		--dest-file "$(PROOF_DIR)/production_compact_header_source.llbc" -- --lib --locked --no-default-features
	python3 tools/lower_slice_metadata.py compact-header "$(PROOF_DIR)/production_compact_header_source.llbc" "$(PROOF_DIR)/production_compact_header_lowered.llbc"
	$(EXTRACT) "$(PROOF_DIR)/production_compact_header_lowered.llbc"
	$(CHECK) -R application -o "$(PROOF_DIR)/TrustedCompactMetadata.olean" application/TrustedCompactMetadata.lean
	awk '{ print } /^public import Aeneas$$/ { print "public import TrustedCompactMetadata"; imports++ } END { if (imports != 1) exit 1 }' \
		"$(PROOF_DIR)/ProductionCompactHeaderLowered.lean" > "$(PROOF_DIR)/ProductionCompactHeaderLowered.lean.tmp"
	mv "$(PROOF_DIR)/ProductionCompactHeaderLowered.lean.tmp" "$(PROOF_DIR)/ProductionCompactHeaderLowered.lean"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/ProductionCompactHeaderLowered.olean" "$(PROOF_DIR)/ProductionCompactHeaderLowered.lean"
	$(CHECK) -R application application/ProductionCompactHeaderProof.lean

compact-header: wire-bytes
	cd ../crates/m-bus-application-layer && $(CHARON) \
		--start-from crate::compact::CompactFrame::parse --include m_bus_core::ApplicationLayerError \
		--dest-file "$(PROOF_DIR)/compact_header.llbc" -- --lib --locked
	$(EXTRACT) "$(PROOF_DIR)/compact_header.llbc"
	$(LEAN) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/CompactHeader.olean" "$(PROOF_DIR)/CompactHeader.lean"
	$(CHECK) -R application application/CompactHeaderProof.lean

.PHONY: oms-direction-table production-ci-direction
.PHONY: oms-ci-profile
oms-ci-profile: tools
	$(CHECK) -R application -o "$(PROOF_DIR)/OmsCiProfile.olean" application/OmsCiProfile.lean

.PHONY: oms-ci-service
oms-ci-service: oms-ci-profile
	$(CHECK) -R application -o "$(PROOF_DIR)/OmsCiService.olean" application/OmsCiService.lean

oms-direction-table: tools
	$(CHECK) -R application -o "$(PROOF_DIR)/OmsDirection.olean" application/OmsDirection.lean

.PHONY: production-oms-reading-direction
production-oms-reading-direction: oms-direction-table trusted-rust-std-model
	@test -n "$(PRODUCTION_PARSER_ROOT)" || { echo 'Set PRODUCTION_PARSER_ROOT to the production repository'; exit 1; }
	@set -e; scratch=$$(mktemp -d "$(PROOF_DIR)/direction.XXXXXX"); trap 'rm -rf "$$scratch"' EXIT; \
		git -C "$(PRODUCTION_PARSER_ROOT)" archive --output="$$scratch/product.tar" HEAD; \
		tar -xf "$$scratch/product.tar" -C "$$scratch"; \
		python3 application/expand_direction_ranges.py "$$scratch/crates/m-bus-oms-rules/src/layers.rs"; \
		cd "$$scratch/crates/m-bus-oms-rules"; $(CHARON) \
			--start-from crate::layers::uplink_ci --start-from 'crate::layers::_::readings_possible' \
			--include 'core::option::_::or' --include 'core::option::_::and_then' \
			--include 'core::option::_::ne' --include 'core::option::_::eq' --include 'core::cmp::_::eq' \
			--dest-file "$(PROOF_DIR)/oms_reading_direction.llbc" -- --lib --locked
	$(EXTRACT) -filter-trait-methods "$(PROOF_DIR)/oms_reading_direction.llbc"
	sed 's/^public import Aeneas$$/public import TrustedRustStdModel/' "$(PROOF_DIR)/OmsReadingDirection.lean" > "$(PROOF_DIR)/OmsReadingDirection.linked"
	mv "$(PROOF_DIR)/OmsReadingDirection.linked" "$(PROOF_DIR)/OmsReadingDirection.lean"
	$(CHECK) -Dlinter.style.nameCheck=false -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/OmsReadingDirection.olean" "$(PROOF_DIR)/OmsReadingDirection.lean"
	$(CHECK) -R application application/ProductionOmsReadingDirectionProof.lean

PRODUCTION_CI_DIRECTION_OMS_GEN5 ?= 1

production-ci-direction: oms-direction-table
	@test -n "$(PRODUCTION_APPLICATION_CRATE)" || { echo 'Set PRODUCTION_APPLICATION_CRATE to the production m-bus-application-layer directory'; exit 1; }
	cd "$(PRODUCTION_APPLICATION_CRATE)" && $(CHARON) \
		--start-from crate::ControlInformation::from \
		--start-from '{impl core::convert::From for crate::Direction}::from' \
		--include m_bus_core::ApplicationLayerError \
		--dest-file "$(PROOF_DIR)/production_direction.llbc" -- --lib --locked $(if $(filter 1,$(PRODUCTION_CI_DIRECTION_OMS_GEN5)),--features oms-gen5)
	"$(AENEAS_HOME)/aeneas" -backend lean -filter-trait-methods -dest "$(PROOF_DIR)" "$(PROOF_DIR)/production_direction.llbc"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/ProductionDirection.olean" "$(PROOF_DIR)/ProductionDirection.lean"
	sed 's/^def generationFive := true$$/def generationFive := $(if $(filter 1,$(PRODUCTION_CI_DIRECTION_OMS_GEN5)),true,false)/' \
	    application/ProductionCiDirectionProof.lean > "$(PROOF_DIR)/ProductionCiDirectionProof.lean"
	$(CHECK) -R "$(PROOF_DIR)" "$(PROOF_DIR)/ProductionCiDirectionProof.lean

transport-direction: oms-direction-table oms-ci-profile
	cd ../crates/m-bus-application-layer && $(CHARON) \
		--start-from crate::ControlInformation::from --start-from crate::ShortTplHeader::direction \
		--include m_bus_core::ApplicationLayerError --include m_bus_core::ConfigurationField \
		--dest-file "$(PROOF_DIR)/control_information.llbc" -- --lib --locked --features decryption-mode-13
	$(EXTRACT) "$(PROOF_DIR)/control_information.llbc"
	$(LEAN) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/ControlInformation.olean" "$(PROOF_DIR)/ControlInformation.lean"
	$(CHECK) -R application -o "$(PROOF_DIR)/ControlCodeProof.olean" application/ControlCodeProof.lean
	$(CHECK) -R application application/TransportDirectionProof.lean
	$(CHECK) -R application application/OmsCiTableProof.lean

extended-link: wire-bytes application-entry-model
	$(CHECK) -R application -o "$(PROOF_DIR)/ExtendedLinkProof.olean" application/ExtendedLinkProof.lean

afl-controls: application-entry-model
	$(CHECK) -R core -o "$(PROOF_DIR)/AflControlsProof.olean" core/AflControlsProof.lean

afl: afl-controls
	$(CHECK) -R core -o "$(PROOF_DIR)/AflHeaderProof.olean" core/AflHeaderProof.lean

.PHONY: production-dib
production-dib: tools
	@test -n "$(PRODUCTION_APPLICATION_CRATE)" || { echo 'Set PRODUCTION_APPLICATION_CRATE to the production m-bus-application-layer directory'; exit 1; }
	cd "$(PRODUCTION_APPLICATION_CRATE)" && $(CHARON) \
		--start-from '{impl core::convert::TryFrom for crate::data_information::DataInformationBlock}::try_from' \
		--dest-file "$(PROOF_DIR)/production_dib.llbc" -- --lib --locked
	"$(AENEAS_HOME)/aeneas" -backend lean -filter-trait-methods -dest "$(PROOF_DIR)" "$(PROOF_DIR)/production_dib.llbc"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/ProductionDib.olean" "$(PROOF_DIR)/ProductionDib.lean"
	$(CHECK) -R application application/ProductionDibProof.lean

.PHONY: dife-iterator
dife-iterator: tools
	cd ../crates/m-bus-application-layer && $(CHARON) \
		--start-from '{impl core::iter::traits::iterator::Iterator for crate::data_information::DataInformationFieldExtensions}::next' \
		--start-from '{impl core::iter::traits::iterator::Iterator for crate::data_information::DataInformationFieldExtensions}::size_hint' \
		--start-from '{impl core::iter::traits::double_ended::DoubleEndedIterator for crate::data_information::DataInformationFieldExtensions}::next_back' \
		--include 'core::option::_::branch' \
		--dest-file "$(PROOF_DIR)/dife_iterator.llbc" -- --lib --locked
	$(EXTRACT) "$(PROOF_DIR)/dife_iterator.llbc"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/DifeIterator.olean" "$(PROOF_DIR)/DifeIterator.lean"
	$(CHECK) -R application application/DifeIteratorProof.lean

value-extensions: tools
	cd ../crates/m-bus-application-layer && $(CHARON) \
		--start-from 'crate::value_information::ValueInformationFieldExtensions::new' \
		--dest-file "$(PROOF_DIR)/value_extensions.llbc" -- --lib --locked
	$(EXTRACT) "$(PROOF_DIR)/value_extensions.llbc"
	$(LEAN) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/ValueExtensions.olean" "$(PROOF_DIR)/ValueExtensions.lean"
	$(CHECK) -R application application/ValueExtensionsProof.lean

strict-afl-policy: tools
	cd "$(STRICT_AFL_CORE)" && $(CHARON) \
		--start-from 'crate::authentication::_::parse_strict' --opaque 'crate::authentication::_::parse' \
		--dest-file "$(PROOF_DIR)/strict_afl.llbc" -- --lib --locked
	$(EXTRACT) "$(PROOF_DIR)/strict_afl.llbc"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/StrictAfl.olean" "$(PROOF_DIR)/StrictAfl.lean"
	$(CHECK) -R core core/StrictAflPolicyProof.lean

mode13-record-iterator: tools
	cd ../crates/m-bus-core && $(CHARON) \
		--start-from crate::decryption::mode13::Mode13Payload::records \
		--start-from crate::decryption::mode13::Mode13Payload::encoded_records \
		--start-from crate::decryption::mode13::Mode13Payload::is_channel_request \
		--start-from crate::decryption::mode13::TlsCipherSuite::key_len \
		--start-from '{impl core::iter::traits::iterator::Iterator for crate::decryption::mode13::TlsRecords}::next' \
		--include 'core::option::_::branch' --opaque crate::decryption::mode13::parse_record \
		--dest-file "$(PROOF_DIR)/mode13_record_iterator.llbc" -- --lib --locked --features decryption-mode-13
	$(EXTRACT) "$(PROOF_DIR)/mode13_record_iterator.llbc"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/Mode13RecordIterator.olean" "$(PROOF_DIR)/Mode13RecordIterator.lean"
	$(CHECK) -R core core/Mode13RecordIteratorProof.lean

mode7-length: tools
	cd ../crates/m-bus-core && $(CHARON) \
		--start-from crate::decryption::mode7::encrypted_length --include crate::decryption::DecryptionError \
		--dest-file "$(PROOF_DIR)/mode7_length.llbc" -- --lib --locked --features decryption-mode-7
	$(EXTRACT) "$(PROOF_DIR)/mode7_length.llbc"
	$(LEAN) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/Mode7Length.olean" "$(PROOF_DIR)/Mode7Length.lean"
	$(CHECK) -R core core/Mode7LengthProof.lean

mode13-dispatch: tools
	cd ../crates/m-bus-application-layer && $(CHARON) \
		--start-from crate::UserDataBlock::mode13_payload --opaque 'crate::_::transport_payload' \
		--opaque 'm_bus_core::decryption::mode13::_::parse' \
		--include m_bus_core::decryption::mode13::Mode13Payload --include m_bus_core::decryption::mode13::Mode13Error \
		--include 'm_bus_core::decryption::mode13::_::is_channel_request' \
		--include m_bus_core::ConfigurationField --include m_bus_core::SecurityMode \
		--include 'm_bus_core::_::security_mode' --include 'm_bus_core::_::from_bits' --include 'm_bus_core::_::eq' \
		--dest-file "$(PROOF_DIR)/mode13_dispatch.llbc" -- --lib --locked --features decryption-mode-13
	$(EXTRACT) "$(PROOF_DIR)/mode13_dispatch.llbc"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/Mode13Dispatch.olean" "$(PROOF_DIR)/Mode13Dispatch.lean"
	$(CHECK) -R application application/Mode13DispatchProof.lean

.PHONY: production-application-entry
production-application-entry: wire-bytes trusted-rust-std-model
	@test -n "$(PRODUCTION_APPLICATION_CRATE)" || { echo 'Set PRODUCTION_APPLICATION_CRATE to the production m-bus-application-layer directory'; exit 1; }
	set -e; scratch=$$(mktemp -d "$(PROOF_DIR)/application-entry.XXXXXX"); trap 'rm -rf "$$scratch"' EXIT; \
		product=$$(git -C "$(PRODUCTION_APPLICATION_CRATE)" rev-parse --show-toplevel); \
		git -C "$$product" archive --output="$$scratch/product.tar" HEAD; \
		tar -xf "$$scratch/product.tar" -C "$$scratch"; \
		python3 application/outline_production_application.py "$$scratch/crates/m-bus-application-layer/src/lib.rs" --transport-helpers; \
		python3 core/outline_manufacturer_char.py "$$scratch/crates/m-bus-core/src/lib.rs"; \
		cd "$$scratch/crates/m-bus-application-layer"; \
		$(CHARON) --start-from crate::parse_application_layer --start-from crate::parse_application_layer_strict_afl \
			--opaque 'crate::_::parse_authenticated' --opaque crate::application_message \
			--include crate::application_message::ApplicationMessage --include crate::application_message::TransportHeader \
			--include crate::application_message::ApplicationProtocol --include 'crate::extended_link_layer::*' \
			--start-from crate::LongTplHeader::manufacturer_from_wire --include 'm_bus_core::_::from_id' \
			--include 'm_bus_core::_::CODE_MASK' --opaque 'm_bus_core::proof_char_from_byte' \
			--include '{impl core::convert::From<u8> for m_bus_core::DeviceType}::from' \
			--start-from crate::proof_oms_device_type --include m_bus_core::OmsDeviceType --include 'm_bus_core::_::oms_type' \
			--include '{impl core::convert::From<m_bus_core::DeviceType> for u8}::from' \
			--include '{impl core::convert::From<m_bus_core::OmsDeviceType> for u8}::from' \
			--include m_bus_core::IdentificationNumber --include m_bus_core::ManufacturerCode --include m_bus_core::DeviceType \
			--include m_bus_core::bcd_hex_digits_to_u32 --include 'm_bus_core::_::from_bcd_hex_digits' \
			--opaque 'crate::_::proof_dispatch_message' --opaque 'crate::_::proof_dispatch_nested_ell' \
			--include m_bus_core::ApplicationLayerError --include m_bus_core::ConfigurationField \
			--include 'm_bus_core::_::from_bytes' --include 'bitflags::*' --include 'core::option::_::eq' \
			--include 'core::iter::adapters::skip::Skip' --include 'core::iter::adapters::skip::_::next' \
			--include 'core::iter::adapters::skip::_::new' --include 'core::iter::traits::iterator::Iterator::skip' \
			--include core::mem::take \
			--dest-file "$(PROOF_DIR)/production_application_entry.llbc" -- --lib --locked --no-default-features
	$(EXTRACT) -filter-trait-methods "$(PROOF_DIR)/production_application_entry.llbc"
	sed 's/^public import ManufacturerDirect.Types$$/public import Aeneas/' \
		core/ManufacturerExternals.lean > "$(PROOF_DIR)/LongManufacturerExternals.lean"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/LongManufacturerExternals.olean" "$(PROOF_DIR)/LongManufacturerExternals.lean"
	python3 wireless/link_manufacturer_model.py "$(PROOF_DIR)/ProductionApplicationEntry.lean" \
		"$(PROOF_DIR)/ProductionApplicationEntry.lean" LongManufacturerExternals
	python3 application/model_application_slice_first.py "$(PROOF_DIR)/ProductionApplicationEntry.lean"
	python3 application/model_application_skip.py "$(PROOF_DIR)/ProductionApplicationEntry.lean"
	python3 application/model_fixed_chunks.py "$(PROOF_DIR)/ProductionApplicationEntry.lean"
	$(CHECK) -Dlinter.style.nameCheck=false -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/ProductionApplicationEntry.olean" "$(PROOF_DIR)/ProductionApplicationEntry.lean"
	$(CHECK) -R application -o "$(PROOF_DIR)/ProductionApplicationEntryProof.olean" application/ProductionApplicationEntryProof.lean
	sed 's/^import ApplicationEntry$$/import ProductionApplicationEntry/' application/ShortTransportStatusProof.lean > "$(PROOF_DIR)/ProductionShortTransportStatus.lean"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/ProductionShortTransportStatus.olean" "$(PROOF_DIR)/ProductionShortTransportStatus.lean"
	$(CHECK) -R application -o "$(PROOF_DIR)/ProductionShortApplicationProof.olean" application/ProductionShortApplicationProof.lean
	$(CHECK) -R application -o "$(PROOF_DIR)/ProductionPublicDispatchProof.olean" application/ProductionPublicDispatchProof.lean
	$(CHECK) -R application application/ProductionSelectProof.lean
	$(CHECK) -R application -o "$(PROOF_DIR)/ProductionShortIteratorProof.olean" application/ProductionShortIteratorProof.lean
	sed -e 's/^import FormatA$$/import ProductionApplicationEntry/' -e 's/wireless_mbus_link_layer/m_bus_application_layer/g' core/IdentificationProof.lean > "$(PROOF_DIR)/ProductionLongIdentification.lean"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/ProductionLongIdentification.olean" "$(PROOF_DIR)/ProductionLongIdentification.lean"
	sed 's/^import ProductManufacturer$$/import ProductionApplicationEntry/' application/WireManufacturerOrderProof.lean > "$(PROOF_DIR)/LongManufacturerOrder.lean"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/LongManufacturerOrder.olean" "$(PROOF_DIR)/LongManufacturerOrder.lean"
	sed 's/^import ManufacturerDirect[.]Funs$$/import ProductionApplicationEntry/' core/ManufacturerSemantics.lean > "$(PROOF_DIR)/LongManufacturerSemantics.lean"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/LongManufacturerSemantics.olean" "$(PROOF_DIR)/LongManufacturerSemantics.lean"
	sed -e 's/^import OrderOnManufacturer$$/import LongManufacturerOrder/' -e 's/^import ManufacturerSemantics$$/import LongManufacturerSemantics/' \
		core/ManufacturerOnWire.lean > "$(PROOF_DIR)/LongManufacturerOnWire.lean"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/LongManufacturerOnWire.olean" "$(PROOF_DIR)/LongManufacturerOnWire.lean"
	sed -e 's/^import ProductionWireless$$/import ProductionApplicationEntry/' -e 's/wireless_mbus_link_layer/m_bus_application_layer/g' \
		-e 's/ProductionWirelessDevice/ProductionLongDevice/g' wireless/ProductionWirelessDeviceProof.lean > "$(PROOF_DIR)/ProductionLongDeviceTotal.lean"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/ProductionLongDeviceTotal.olean" "$(PROOF_DIR)/ProductionLongDeviceTotal.lean"
	$(CHECK) -R application -o "$(PROOF_DIR)/ProductionLongDeviceMapProof.olean" application/ProductionLongDeviceMapProof.lean
	$(CHECK) -R application application/ProductionLongApplicationProof.lean
	$(CHECK) -R application -o "$(PROOF_DIR)/ProductionFixedResponseProof.olean" application/ProductionFixedResponseProof.lean
	$(CHECK) -R application -o "$(PROOF_DIR)/ProductionFixedCounterProof.olean" application/ProductionFixedCounterProof.lean
	$(CHECK) -R application application/ProductionFixedSemanticProof.lean

ifeq ($(PRODUCTION_AFL_HEADER),1)
PRODUCTION_AFL_PROJECT = python3 core/project_production_afl.py "$$scratch/crates/m-bus-core/src/authentication.rs";
PRODUCTION_AFL_FLAGS = --include 'm_bus_core::authentication::*'
else
PRODUCTION_AFL_PROJECT =
PRODUCTION_AFL_FLAGS = --include m_bus_core::AuthenticationHeader --include 'm_bus_core::authentication::_::parse_strict' --opaque 'm_bus_core::authentication::_::parse'
endif

ifeq ($(PRODUCTION_AFL_FINISH),1)
PRODUCTION_AFL_FINISH_PROJECT = --finish
PRODUCTION_AFL_FINISH_FLAGS = --include 'core::option::_::eq' --include crate::application_message::ApplicationMessage \
	--include crate::application_message::TransportHeader --include 'crate::application_message::_::short_header' \
	--include 'm_bus_core::_::security_mode' --include 'm_bus_core::_::to_bits' \
	--include 'm_bus_core::_::from_bits' --include m_bus_core::SecurityMode --include m_bus_core::ConfigurationField
else
PRODUCTION_AFL_FINISH_PROJECT =
PRODUCTION_AFL_FINISH_FLAGS = --opaque 'crate::_::proof_finish_authentication'
endif

ifeq ($(PRODUCTION_AFL_HEADER)$(PRODUCTION_AFL_FINISH),11)
PRODUCTION_AFL_LONG_PROJECT = --transport-helpers
PRODUCTION_AFL_MANUFACTURER_PROJECT = python3 core/outline_manufacturer_char.py "$$scratch/crates/m-bus-core/src/lib.rs";
PRODUCTION_AFL_LONG_FLAGS = --include 'm_bus_core::_::from_id' --include 'm_bus_core::_::CODE_MASK' --opaque 'm_bus_core::proof_char_from_byte' \
	--include '{impl core::convert::From<u8> for m_bus_core::DeviceType}::from' \
	--include m_bus_core::bcd_hex_digits_to_u32 --include 'm_bus_core::_::from_bcd_hex_digits'
PRODUCTION_AFL_SHORT_FLAGS = --include 'm_bus_core::_::from_bytes' --include 'bitflags::*' \
	--include 'core::iter::adapters::skip::Skip' --include 'core::iter::adapters::skip::_::next' \
	--include 'core::iter::adapters::skip::_::new' --include 'core::iter::traits::iterator::Iterator::skip' --include core::mem::take
else
PRODUCTION_AFL_LONG_FLAGS = --opaque 'crate::_::proof_dispatch_long'
PRODUCTION_AFL_SHORT_FLAGS = --opaque 'crate::_::proof_dispatch_short'
endif

.PHONY: production-authentication-entry
production-authentication-entry: tools $(if $(filter 11,$(PRODUCTION_AFL_HEADER)$(PRODUCTION_AFL_FINISH)),wire-bytes)
	@test -n "$(PRODUCTION_APPLICATION_CRATE)" || { echo 'Set PRODUCTION_APPLICATION_CRATE to the production m-bus-application-layer directory'; exit 1; }
	set -e; scratch=$$(mktemp -d "$(PROOF_DIR)/authentication-entry.XXXXXX"); trap 'rm -rf "$$scratch"' EXIT; \
		product=$$(git -C "$(PRODUCTION_APPLICATION_CRATE)" rev-parse --show-toplevel); \
		git -C "$$product" archive --output="$$scratch/product.tar" HEAD; \
		tar -xf "$$scratch/product.tar" -C "$$scratch"; \
		python3 application/outline_production_application.py "$$scratch/crates/m-bus-application-layer/src/lib.rs" $(PRODUCTION_AFL_LONG_PROJECT); \
		$(PRODUCTION_AFL_MANUFACTURER_PROJECT) \
		python3 application/outline_production_authentication.py "$$scratch/crates/m-bus-application-layer/src/lib.rs" $(PRODUCTION_AFL_FINISH_PROJECT); \
		$(PRODUCTION_AFL_PROJECT) \
		cd "$$scratch/crates/m-bus-application-layer"; \
		$(CHARON) --start-from crate::parse_application_layer --start-from crate::parse_application_layer_strict_afl \
			$(PRODUCTION_AFL_FINISH_FLAGS) --opaque crate::application_message \
			--include crate::application_message::ApplicationMessage --include crate::application_message::TransportHeader \
			--include crate::application_message::ApplicationProtocol --include 'crate::extended_link_layer::*' \
			--opaque 'crate::_::proof_dispatch_select' $(PRODUCTION_AFL_LONG_FLAGS) \
			--opaque 'crate::_::proof_dispatch_fixed' $(PRODUCTION_AFL_SHORT_FLAGS) \
			--opaque 'crate::_::proof_dispatch_message' --opaque 'crate::_::proof_dispatch_nested_ell' \
			$(PRODUCTION_AFL_FLAGS) --include m_bus_core::ApplicationLayerError \
			--dest-file "$(PROOF_DIR)/production_auth_entry.llbc" -- --lib --locked --no-default-features
	$(EXTRACT) -filter-trait-methods "$(PROOF_DIR)/production_auth_entry.llbc"
ifeq ($(PRODUCTION_AFL_FINISH),1)
	$(CHECK) -R core -o "$(PROOF_DIR)/TrustedRustStdModel.olean" core/TrustedRustStdModel.lean
ifeq ($(PRODUCTION_AFL_HEADER),1)
	sed 's/^public import ManufacturerDirect.Types$$/public import Aeneas/' core/ManufacturerExternals.lean > "$(PROOF_DIR)/AflManufacturerExternals.lean"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/AflManufacturerExternals.olean" "$(PROOF_DIR)/AflManufacturerExternals.lean"
	python3 wireless/link_manufacturer_model.py "$(PROOF_DIR)/ProductionAuthEntry.lean" "$(PROOF_DIR)/ProductionAuthEntry.lean" AflManufacturerExternals
endif
	python3 application/model_application_slice_first.py "$(PROOF_DIR)/ProductionAuthEntry.lean"
ifeq ($(PRODUCTION_AFL_HEADER),1)
	python3 application/model_application_skip.py "$(PROOF_DIR)/ProductionAuthEntry.lean"
endif
endif
	$(CHECK) -Dlinter.style.nameCheck=false -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/ProductionAuthEntry.olean" "$(PROOF_DIR)/ProductionAuthEntry.lean"
	sed 's/^import ProductionApplicationEntry$$/import ProductionAuthEntry/' application/ProductionApplicationEntryProof.lean > "$(PROOF_DIR)/ProductionAuthApplicationDispatchProof.lean"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/ProductionAuthApplicationDispatchProof.olean" "$(PROOF_DIR)/ProductionAuthApplicationDispatchProof.lean"
	$(CHECK) -R application -o "$(PROOF_DIR)/ProductionAuthenticationProof.olean" application/ProductionAuthenticationProof.lean

ifeq ($(PRODUCTION_AFL_HEADER),1)
	python3 core/reuse_production_afl_proofs.py core/AflControlsProof.lean core/AflHeaderProof.lean "$(PROOF_DIR)"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/ProductionAflControlsProof.olean" "$(PROOF_DIR)/ProductionAflControlsProof.lean"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/ProductionAflHeaderProof.olean" "$(PROOF_DIR)/ProductionAflHeaderProof.lean"
	$(CHECK) -R core core/ProductionAflSourceMasks.lean
	$(CHECK) -R application application/ProductionAflApplicationProof.lean
endif

ifeq ($(PRODUCTION_AFL_FINISH),1)
	sed 's/^import ProductionApplicationEntryProof$$/import ProductionAuthApplicationDispatchProof/' application/ProductionPublicDispatchProof.lean > "$(PROOF_DIR)/ProductionAuthPublicDispatchProof.lean"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/ProductionAuthPublicDispatchProof.olean" "$(PROOF_DIR)/ProductionAuthPublicDispatchProof.lean"
	sed -e 's/^import Configuration$$/import ProductionAuthEntry/' \
		-e 's/Result WP m_bus_core/Result WP m_bus_application_layer m_bus_core/' \
		core/ConfigurationModeProof.lean > "$(PROOF_DIR)/ProductionAflModeProof.lean"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/ProductionAflModeProof.olean" "$(PROOF_DIR)/ProductionAflModeProof.lean"
	$(CHECK) -R application -o "$(PROOF_DIR)/ProductionAflFinishProof.olean" application/ProductionAflFinishProof.lean
ifeq ($(PRODUCTION_AFL_HEADER),1)
	$(CHECK) -R application -o "$(PROOF_DIR)/ProductionAflNestedProof.olean" application/ProductionAflNestedProof.lean
	sed 's/^import ApplicationEntry$$/import ProductionAuthEntry/' application/ShortTransportStatusProof.lean > "$(PROOF_DIR)/ProductionShortTransportStatus.lean"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/ProductionShortTransportStatus.olean" "$(PROOF_DIR)/ProductionShortTransportStatus.lean"
	sed 's/^import ProductionApplicationEntryProof$$/import ProductionAuthApplicationDispatchProof/' application/ProductionShortApplicationProof.lean > "$(PROOF_DIR)/AflShortApplicationProof.lean"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/AflShortApplicationProof.olean" "$(PROOF_DIR)/AflShortApplicationProof.lean"
	sed -e 's/^import ProductionShortApplicationProof$$/import AflShortApplicationProof/' -e 's/^import ProductionPublicDispatchProof$$/import ProductionAuthPublicDispatchProof/' application/ProductionShortIteratorProof.lean > "$(PROOF_DIR)/AflShortIteratorProof.lean"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/AflShortIteratorProof.olean" "$(PROOF_DIR)/AflShortIteratorProof.lean"
	$(CHECK) -R application -o "$(PROOF_DIR)/ProductionAflShortProof.olean" application/ProductionAflShortProof.lean
	sed -e 's/^import FormatA$$/import ProductionAuthEntry/' -e 's/wireless_mbus_link_layer/m_bus_application_layer/g' core/IdentificationProof.lean > "$(PROOF_DIR)/AflLongIdentification.lean"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/AflLongIdentification.olean" "$(PROOF_DIR)/AflLongIdentification.lean"
	sed 's/^import ProductManufacturer$$/import ProductionAuthEntry/' application/WireManufacturerOrderProof.lean > "$(PROOF_DIR)/AflManufacturerOrder.lean"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/AflManufacturerOrder.olean" "$(PROOF_DIR)/AflManufacturerOrder.lean"
	sed 's/^import ManufacturerDirect[.]Funs$$/import ProductionAuthEntry/' core/ManufacturerSemantics.lean > "$(PROOF_DIR)/AflManufacturerSemantics.lean"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/AflManufacturerSemantics.olean" "$(PROOF_DIR)/AflManufacturerSemantics.lean"
	sed -e 's/^import OrderOnManufacturer$$/import AflManufacturerOrder/' -e 's/^import ManufacturerSemantics$$/import AflManufacturerSemantics/' core/ManufacturerOnWire.lean > "$(PROOF_DIR)/AflManufacturerOnWire.lean"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/AflManufacturerOnWire.olean" "$(PROOF_DIR)/AflManufacturerOnWire.lean"
	sed -e 's/^import ProductionWireless$$/import ProductionAuthEntry/' -e 's/wireless_mbus_link_layer/m_bus_application_layer/g' -e 's/ProductionWirelessDevice/ProductionLongDevice/g' wireless/ProductionWirelessDeviceProof.lean > "$(PROOF_DIR)/AflLongDeviceTotal.lean"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/AflLongDeviceTotal.olean" "$(PROOF_DIR)/AflLongDeviceTotal.lean"
	sed -e 's/^import ProductionShortIteratorProof$$/import AflShortIteratorProof/' \
	    -e 's/^import ProductionLongIdentification$$/import AflLongIdentification/' \
	    -e 's/^import LongManufacturerOnWire$$/import AflManufacturerOnWire/' \
	    -e 's/^import ProductionLongDeviceTotal$$/import AflLongDeviceTotal/' \
	    application/ProductionLongApplicationProof.lean > "$(PROOF_DIR)/AflLongApplicationProof.lean"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/AflLongApplicationProof.olean" "$(PROOF_DIR)/AflLongApplicationProof.lean"
	$(CHECK) -R application -o "$(PROOF_DIR)/ProductionAflLongProof.olean" application/ProductionAflLongProof.lean
endif
endif

ifeq ($(PRODUCTION_MESSAGE_CLOCK),1)
PRODUCTION_CLOCK_PROJECTION = python3 application/outline_clock.py "$$scratch/crates/m-bus-application-layer/src/application_message.rs";
PRODUCTION_CLOCK_FLAGS = --start-from crate::application_message::parse_sitp_clock \
	--opaque crate::application_message::proof_parse_clock_field --opaque crate::application_message::proof_other_reserved_bytes
else
PRODUCTION_CLOCK_PROJECTION =
PRODUCTION_CLOCK_FLAGS = --opaque crate::application_message::parse_clock
endif

ifeq ($(PRODUCTION_MESSAGE_SITP),1)
PRODUCTION_SITP_PROJECTION = python3 application/outline_sitp.py "$$scratch/crates/m-bus-application-layer/src/sitp.rs" "$$scratch/crates/m-bus-application-layer/src/application_message.rs";
PRODUCTION_SITP_FLAGS =
else
PRODUCTION_SITP_PROJECTION =
PRODUCTION_SITP_FLAGS = --opaque crate::application_message::parse_sitp
endif

ifeq ($(PRODUCTION_MESSAGE_COMPACT),1)
PRODUCTION_COMPACT_PROJECTION = python3 application/outline_compact_message.py "$$scratch/crates/m-bus-application-layer/src/application_message.rs";
PRODUCTION_COMPACT_FLAGS =
else
PRODUCTION_COMPACT_PROJECTION =
PRODUCTION_COMPACT_FLAGS = --opaque 'crate::application_message::_::proof_compact_payload'
endif

ifneq ($(filter 1,$(PRODUCTION_MESSAGE_FORMAT) $(PRODUCTION_WIRELESS_ROOT_MARKERS)),)
ifeq ($(PRODUCTION_MESSAGE_FORMAT_METADATA),1)
PRODUCTION_FORMAT_SPLIT_MODE = source
PRODUCTION_FORMAT_VIF_PROJECTION = python3 application/project_label_iterator.py "$$scratch/crates/m-bus-application-layer/src/value_information.rs"; \
	python3 application/project_label_any.py "$$scratch/crates/m-bus-application-layer/src/value_information.rs" "$$("$(AENEAS_HOME)/charon" toolchain-path)/lib/rustlib/src/rust/library/core/src"; \
	python3 application/project_vife_transform.py "$$scratch/crates/m-bus-application-layer/src/value_information.rs"; \
	python3 application/project_vife_rows.py "$$scratch/crates/m-bus-application-layer/src/value_information.rs"; \
	python3 application/project_primary_vif.py "$$scratch/crates/m-bus-application-layer/src/value_information.rs"; \
	python3 application/project_vif_extension_heads.py "$$scratch/crates/m-bus-application-layer/src/value_information.rs"; \
	python3 application/project_vif_head_rows.py "$$scratch/crates/m-bus-application-layer/src/value_information.rs";
PRODUCTION_FORMAT_PROCESSED_PROJECTION = python3 application/project_processed_header.py "$$scratch/crates/m-bus-application-layer/src/data_record.rs"; \
	python3 application/project_dif_metadata.py "$$scratch/crates/m-bus-application-layer/src/data_information.rs";
FORMAT_METADATA_OPTIONS = \
	--include 'core::option::_::is_some_and' --include 'core::option::_::copied' --include 'core::option::_::map' \
	--include 'core::option::_::is_none' --include 'core::option::_::is_some' \
	--include 'core::option::_::and_then' --include 'core::option::_::filter' --include 'core::option::_::unwrap_or' \
	--include 'core::option::_::map_or' --include 'core::option::_::clone' --include 'core::ops::bit::_::shr'
PRODUCTION_FORMAT_METADATA_FLAGS = $(FORMAT_METADATA_OPTIONS) \
	--start-from '{impl core::convert::From for crate::value_information::ValueInformationCoding}::from'
else
PRODUCTION_FORMAT_SPLIT_MODE = source-raw
PRODUCTION_FORMAT_METADATA_FLAGS = --opaque '{impl core::convert::TryFrom<_> for crate::data_record::ProcessedDataRecordHeader}::try_from'
endif
PRODUCTION_FORMAT_PROJECTION = python3 application/outline_format_message.py "$$scratch/crates/m-bus-application-layer/src/application_message.rs"; \
	python3 application/project_descriptor.py "$$scratch/crates/m-bus-application-layer/src/compact.rs" --direct-next; \
	python3 application/outline_format_check.py "$$scratch/crates/m-bus-application-layer/src/compact.rs" --recursive; \
	$(PRODUCTION_RECORD_METADATA_PROJECTION)
PRODUCTION_RECORD_METADATA_PROJECTION = python3 application/project_header_sizing.py "$$scratch/crates/m-bus-application-layer/src"; \
	python3 application/project_record_len.py source "$$scratch/crates/m-bus-application-layer/src" "$$("$(AENEAS_HOME)/charon" toolchain-path)/lib/rustlib/src/rust/library/core/src"; \
	$(PRODUCTION_FORMAT_VIF_PROJECTION) \
	python3 application/project_record_split.py $(PRODUCTION_FORMAT_SPLIT_MODE) "$$scratch/crates/m-bus-application-layer/src" "$$("$(AENEAS_HOME)/charon" toolchain-path)/lib/rustlib/src/rust/library/core/src"; \
	python3 application/project_record_scan.py source "$$scratch/crates/m-bus-application-layer/src" "$$("$(AENEAS_HOME)/charon" toolchain-path)/lib/rustlib/src/rust/library/core/src"; \
	$(PRODUCTION_FORMAT_PROCESSED_PROJECTION)
PRODUCTION_FORMAT_FLAGS = \
	$(PRODUCTION_FORMAT_METADATA_FLAGS) \
	--include 'core::option::_::as_ref' --include 'core::option::_::branch' \
	--include 'core::option::_::from_residual' --include 'core::ops::bit::_::bitand' \
	--start-from crate::value_information::proof_vife_len
else
PRODUCTION_FORMAT_PROJECTION =
PRODUCTION_FORMAT_FLAGS = --opaque 'crate::application_message::_::proof_format_payload'
endif

ifneq ($(filter 1,$(PRODUCTION_MESSAGE_COMPACT) $(PRODUCTION_MESSAGE_FORMAT)),)
PRODUCTION_MESSAGE_LLBC = production_message_public_source.llbc
PRODUCTION_MESSAGE_HEADER_FLAGS = --start-from crate::data_information::DataFieldCoding::data_size
ifeq ($(PRODUCTION_MESSAGE_COMPACT)$(PRODUCTION_MESSAGE_FORMAT),11)
PRODUCTION_MESSAGE_LOWERING = compact-and-format
else
PRODUCTION_MESSAGE_LOWERING = compact-header
endif
else
PRODUCTION_MESSAGE_LLBC = production_message_public.llbc
PRODUCTION_MESSAGE_HEADER_FLAGS = --opaque crate::compact
endif

.PHONY: production-application-message
production-application-message: tools wire-bytes $(if $(filter 1,$(PRODUCTION_MESSAGE_FORMAT)),crc-polynomial)
	@test -n "$(PRODUCTION_APPLICATION_CRATE)" || { echo 'Set PRODUCTION_APPLICATION_CRATE to the production m-bus-application-layer directory'; exit 1; }
	set -e; scratch=$$(mktemp -d "$(PROOF_DIR)/application-message.XXXXXX"); trap 'rm -rf "$$scratch"' EXIT; \
		product=$$(git -C "$(PRODUCTION_APPLICATION_CRATE)" rev-parse --show-toplevel); \
		git -C "$$product" archive --output="$$scratch/product.tar" HEAD; \
		tar -xf "$$scratch/product.tar" -C "$$scratch"; \
		python3 application/outline_production_application.py "$$scratch/crates/m-bus-application-layer/src/lib.rs"; \
		python3 application/project_message_transport_headers.py "$$scratch/crates/m-bus-application-layer/src/lib.rs"; \
		python3 core/outline_manufacturer_char.py "$$scratch/crates/m-bus-core/src/lib.rs"; \
		python3 application/outline_application_message.py "$$scratch/crates/m-bus-application-layer/src/application_message.rs" "$$scratch/crates/m-bus-application-layer/src/lib.rs"; \
		$(PRODUCTION_CLOCK_PROJECTION) $(PRODUCTION_SITP_PROJECTION) $(PRODUCTION_COMPACT_PROJECTION) $(PRODUCTION_FORMAT_PROJECTION) \
		cd "$$scratch/crates/m-bus-application-layer"; \
		$(CHARON) --start-from crate::parse_application_layer --start-from crate::parse_application_layer_strict_afl \
			--start-from 'crate::application_message::_::decode_payload' --start-from 'crate::application_message::_::decode' \
			--opaque 'crate::_::parse_authenticated' --opaque 'crate::_::proof_dispatch_select' --opaque 'crate::_::proof_dispatch_long' \
			--opaque 'crate::_::proof_dispatch_fixed' --opaque 'crate::_::proof_dispatch_short' --opaque 'crate::_::proof_dispatch_nested_ell' \
			$(PRODUCTION_FORMAT_FLAGS) $(PRODUCTION_COMPACT_FLAGS) $(PRODUCTION_MESSAGE_HEADER_FLAGS) \
			$(PRODUCTION_SITP_FLAGS) $(PRODUCTION_CLOCK_FLAGS) \
			--opaque crate::data_information::DataType --include 'crate::extended_link_layer::*' \
			--include m_bus_core::ApplicationLayerError --include 'core::option::_::eq' \
			--include 'bitflags::*' --include m_bus_core::ConfigurationField --include m_bus_core::SecurityMode \
			--include 'm_bus_core::_::from_bytes' --include 'm_bus_core::_::from_bits' --include 'm_bus_core::_::is_encrypted' \
			--include 'm_bus_core::_::security_mode' --include 'm_bus_core::_::mode_specific_lower' \
			--include 'm_bus_core::_::from_id' --include 'm_bus_core::_::CODE_MASK' --opaque 'm_bus_core::proof_char_from_byte' \
			--include '{impl core::convert::From<u8> for m_bus_core::DeviceType}::from' \
			--include m_bus_core::bcd_hex_digits_to_u32 --include 'm_bus_core::_::from_bcd_hex_digits' \
			--dest-file "$(PROOF_DIR)/$(PRODUCTION_MESSAGE_LLBC)" -- --lib --locked --no-default-features $(RECORD_FEATURES)
ifneq ($(PRODUCTION_MESSAGE_LOWERING),)
	python3 tools/lower_slice_metadata.py "$(PRODUCTION_MESSAGE_LOWERING)" "$(PROOF_DIR)/$(PRODUCTION_MESSAGE_LLBC)" "$(PROOF_DIR)/production_message_public.llbc"
endif
	$(EXTRACT) -filter-trait-methods "$(PROOF_DIR)/production_message_public.llbc"
	$(CHECK) -R core -o "$(PROOF_DIR)/TrustedRustStdModel.olean" core/TrustedRustStdModel.lean
	sed 's/^public import ManufacturerDirect.Types$$/public import Aeneas/' core/ManufacturerExternals.lean > "$(PROOF_DIR)/MessageManufacturerExternals.lean"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/MessageManufacturerExternals.olean" "$(PROOF_DIR)/MessageManufacturerExternals.lean"
	python3 wireless/link_manufacturer_model.py "$(PROOF_DIR)/ProductionMessagePublic.lean" "$(PROOF_DIR)/ProductionMessagePublic.lean" MessageManufacturerExternals
	python3 application/model_application_slice_first.py "$(PROOF_DIR)/ProductionMessagePublic.lean"
ifneq ($(PRODUCTION_MESSAGE_LOWERING),)
	$(CHECK) -R application -o "$(PROOF_DIR)/TrustedCompactMetadata.olean" application/TrustedCompactMetadata.lean
	awk '{ print } /^public import TrustedRustStdModel$$/ { print "public import TrustedCompactMetadata"; imports++ } END { if (imports != 1) exit 1 }' \
		"$(PROOF_DIR)/ProductionMessagePublic.lean" > "$(PROOF_DIR)/ProductionMessagePublic.lean.tmp"
	mv "$(PROOF_DIR)/ProductionMessagePublic.lean.tmp" "$(PROOF_DIR)/ProductionMessagePublic.lean"
endif
ifeq ($(PRODUCTION_MESSAGE_FORMAT),1)
	$(call QUALIFY_VIF_TYPES,$(PROOF_DIR)/ProductionMessagePublic.lean)
	python3 application/project_record_split.py model "$(PROOF_DIR)/ProductionMessagePublic.lean"
	python3 application/model_slice_ascii.py "$(PROOF_DIR)/ProductionMessagePublic.lean" "$$("$(AENEAS_HOME)/charon" toolchain-path)/lib/rustlib/src/rust/library/core/src"
ifeq ($(PRODUCTION_MESSAGE_FORMAT_METADATA),1)
	python3 application/link_field_externals.py --assume-only "$(PROOF_DIR)/ProductionMessagePublic.lean" application/production-bcd/BcdExternals.lean
	sed -E -e 's/^(def value_information[.](ValueInformationFieldExtensions[.]new[.]closure|proof_main_head_3[.]closure|nested_main_vife_info[.]closure|orthogonal_chain[.]closure) := )Unit$$/\1_root_.Unit/' -e 's/(ok |Result |^[[:blank:]]+)value_information[.]ValueInformationCoding/\1_root_.m_bus_application_layer.value_information.ValueInformationCoding/g' "$(PROOF_DIR)/ProductionMessagePublic.lean" > "$(PROOF_DIR)/ProductionMessagePublic.tmp"
else
	sed -E 's/^(def value_information[.]ValueInformationFieldExtensions[.]new[.]closure := )Unit$$/\1_root_.Unit/' "$(PROOF_DIR)/ProductionMessagePublic.lean" > "$(PROOF_DIR)/ProductionMessagePublic.tmp"
endif
	mv "$(PROOF_DIR)/ProductionMessagePublic.tmp" "$(PROOF_DIR)/ProductionMessagePublic.lean"
	python3 application/model_format_padding.py "$(PROOF_DIR)/ProductionMessagePublic.lean" "$$("$(AENEAS_HOME)/charon" toolchain-path)/lib/rustlib/src/rust/library/core/src"
endif
	$(CHECK) -Dlinter.style.nameCheck=false -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/ProductionMessagePublic.olean" "$(PROOF_DIR)/ProductionMessagePublic.lean"
	sed 's/^import ProductionApplicationEntry$$/import ProductionMessagePublic/' application/ProductionApplicationEntryProof.lean > "$(PROOF_DIR)/ProductionMessageDispatchProof.lean"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/ProductionMessageDispatchProof.olean" "$(PROOF_DIR)/ProductionMessageDispatchProof.lean"
	sed 's/^import ProductionApplicationEntryProof$$/import ProductionMessageDispatchProof/' application/ProductionPublicDispatchProof.lean > "$(PROOF_DIR)/ProductionMessageStdProof.lean"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/ProductionMessageStdProof.olean" "$(PROOF_DIR)/ProductionMessageStdProof.lean"
	$(CHECK) -R application -o "$(PROOF_DIR)/ProductionMessageProof.olean" application/ProductionMessageProof.lean
	$(CHECK) -R application -o "$(PROOF_DIR)/ProductionMessagePublicProof.olean" application/ProductionMessagePublicProof.lean
	sed 's/^import ApplicationEntry$$/import ProductionMessagePublic/' application/ShortTransportStatusProof.lean > "$(PROOF_DIR)/MessageShortTransportStatus.lean"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/MessageShortTransportStatus.olean" "$(PROOF_DIR)/MessageShortTransportStatus.lean"
	sed 's/^import ShortTransportStatusProof$$/import MessageShortTransportStatus/' application/ShortTransportHeaderProof.lean > "$(PROOF_DIR)/MessageShortTransportHeader.lean"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/MessageShortTransportHeader.olean" "$(PROOF_DIR)/MessageShortTransportHeader.lean"
	sed -e 's/^import RootConfiguration$$/import ProductionMessagePublic/' -e 's/WP m_bus_parser m_bus_core/WP m_bus_application_layer m_bus_application_layer.m_bus_core/' application/ProductionConfigurationProtectionProof.lean > "$(PROOF_DIR)/MessageConfigurationProtection.lean"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/MessageConfigurationProtection.olean" "$(PROOF_DIR)/MessageConfigurationProtection.lean"
	sed -e 's/^import FormatA$$/import ProductionMessagePublic/' -e 's/wireless_mbus_link_layer/m_bus_application_layer/g' core/IdentificationProof.lean > "$(PROOF_DIR)/MessageIdentificationProof.lean"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/MessageIdentificationProof.olean" "$(PROOF_DIR)/MessageIdentificationProof.lean"
	sed 's/^import ManufacturerDirect[.]Funs$$/import ProductionMessagePublic/' core/ManufacturerSemantics.lean > "$(PROOF_DIR)/MessageManufacturerProof.lean"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/MessageManufacturerProof.olean" "$(PROOF_DIR)/MessageManufacturerProof.lean"
	sed -e 's/^import ProductionWireless$$/import ProductionMessagePublic/' -e 's/wireless_mbus_link_layer/m_bus_application_layer/g' wireless/ProductionWirelessDeviceProof.lean > "$(PROOF_DIR)/MessageDeviceProof.lean"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/MessageDeviceProof.olean" "$(PROOF_DIR)/MessageDeviceProof.lean"
	$(CHECK) -R application -o "$(PROOF_DIR)/ProductionMessageTransportProof.olean" application/ProductionMessageTransportProof.lean

ifeq ($(PRODUCTION_MESSAGE_CLOCK),1)
	$(CHECK) -R application -o "$(PROOF_DIR)/ProductionClockCoreProof.olean" application/ProductionClockCoreProof.lean
	$(CHECK) -R application application/ProductionClockProof.lean
endif

ifeq ($(PRODUCTION_MESSAGE_SITP),1)
	$(CHECK) -R application -o "$(PROOF_DIR)/ProductionSitpProof.olean" application/ProductionSitpProof.lean
	$(CHECK) -R application application/ProductionSitpMessageProof.lean
endif

ifeq ($(PRODUCTION_MESSAGE_COMPACT),1)
	sed 's/^import ProductionCompactHeaderLowered$$/import ProductionMessagePublic/' application/ProductionCompactHeaderProof.lean > "$(PROOF_DIR)/ProductionCompactHeaderInMessageProof.lean"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/ProductionCompactHeaderInMessageProof.olean" "$(PROOF_DIR)/ProductionCompactHeaderInMessageProof.lean"
	$(CHECK) -R application application/ProductionCompactMessageProof.lean
endif

ifeq ($(PRODUCTION_MESSAGE_FORMAT),1)
	$(call CHECK_FORMAT_RAW,ProductionMessagePublic)
ifeq ($(PRODUCTION_MESSAGE_FORMAT_METADATA),1)
	$(call CHECK_FORMAT_METADATA,ProductionMessagePublic)
endif
	$(call CHECK_FORMAT_VALIDATION,ProductionMessagePublic)
	sed 's/^import CompactSignature$$/import ProductionMessagePublic/' application/CompactSignatureProof.lean > "$(PROOF_DIR)/FormatMessageSignatureOnWire.lean"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/FormatMessageSignatureOnWire.olean" "$(PROOF_DIR)/FormatMessageSignatureOnWire.lean"
	sed 's/^import FormatSignatureOnWire$$/import FormatMessageSignatureOnWire/' application/ProductionFormatFrameProof.lean > "$(PROOF_DIR)/ProductionFormatHeaderInMessageProof.lean"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/ProductionFormatHeaderInMessageProof.olean" "$(PROOF_DIR)/ProductionFormatHeaderInMessageProof.lean"
	$(CHECK) -R application -o "$(PROOF_DIR)/ProductionFormatPaddingProof.olean" application/ProductionFormatPaddingProof.lean
	$(CHECK) -R application -o "$(PROOF_DIR)/ProductionFormatMessageProof.olean" application/ProductionFormatMessageProof.lean
ifeq ($(PRODUCTION_MESSAGE_FORMAT_METADATA),1)
	$(CHECK) -R application application/ProductionFormatWireProof.lean
endif
endif

application-entry-model: oms-ci-profile
	cd ../crates/m-bus-application-layer && $(CHARON) \
		--start-from crate::parse_application_layer --start-from crate::parse_application_layer_strict_afl \
		--start-from '{impl core::convert::TryFrom for crate::UserDataBlock}::try_from' \
		--include m_bus_core::ApplicationLayerError --include m_bus_core::IdentificationNumber \
		--include m_bus_core::bcd_hex_digits_to_u32 --include 'm_bus_core::_::from_bcd_hex_digits' \
		--include m_bus_core::ManufacturerCode --include m_bus_core::DeviceType \
		--include m_bus_core::ConfigurationField --include 'm_bus_core::authentication::*' \
		--include 'm_bus_core::_::from_bytes' --include 'bitflags::*' \
		--opaque crate::application_message --include crate::application_message::ApplicationMessage \
		--include crate::extended_link_layer::ExtendedLinkLayer \
		--include crate::extended_link_layer::EllFormat \
		--opaque 'crate::_::parse_authenticated_transport' --opaque crate::parse_long_user_data \
		--include crate::parse_status_field \
		--dest-file "$(PROOF_DIR)/application_entry.llbc" -- --lib --locked
	$(EXTRACT) "$(PROOF_DIR)/application_entry.llbc"
	$(LEAN) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/ApplicationEntry.olean" "$(PROOF_DIR)/ApplicationEntry.lean"

application-entry: afl extended-link
	$(CHECK) -R application -o "$(PROOF_DIR)/ShortTransportStatusProof.olean" application/ShortTransportStatusProof.lean
	$(CHECK) -R application -o "$(PROOF_DIR)/ShortTransportHeaderProof.olean" application/ShortTransportHeaderProof.lean
	sed 's/^import ControlInformation$$/import ApplicationEntry/' application/ControlCodeProof.lean > "$(PROOF_DIR)/ApplicationControlCode.lean"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/ApplicationControlCode.olean" "$(PROOF_DIR)/ApplicationControlCode.lean"
	$(CHECK) -R application application/ApplicationCompatibilityProof.lean
	$(CHECK) -R application -o "$(PROOF_DIR)/AflApplicationProof.olean" application/AflApplicationProof.lean
	$(CHECK) -R application -o "$(PROOF_DIR)/ApplicationEntryProof.olean" application/ApplicationEntryProof.lean
	sed 's/^import ControlCodeProof$$/import ApplicationControlCode/' application/OmsCiTableProof.lean > "$(PROOF_DIR)/ApplicationOmsCiTableProof.lean"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/ApplicationOmsCiTableProof.olean" "$(PROOF_DIR)/ApplicationOmsCiTableProof.lean"
	sed 's/^import OmsCiTableProof$$/import ApplicationOmsCiTableProof/' application/OmsCiEntryProof.lean > "$(PROOF_DIR)/ApplicationOmsCiEntryProof.lean"
	$(CHECK) -R "$(PROOF_DIR)" "$(PROOF_DIR)/ApplicationOmsCiEntryProof.lean"
	$(CHECK) -R application application/AflPublicEntryProof.lean
	$(CHECK) -R application -o "$(PROOF_DIR)/EllFormatTwoEntryProof.olean" application/EllFormatTwoEntryProof.lean
	$(CHECK) -R application application/EllFormatTwoPublicProof.lean
	$(CHECK) -R application application/ShortTransportEntryProof.lean
	sed -e 's/^import FormatA$$/import ApplicationEntry/' -e 's/wireless_mbus_link_layer/m_bus_application_layer/g' core/IdentificationProof.lean > "$(PROOF_DIR)/FixedDataIdentificationProof.lean"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/FixedDataIdentificationProof.olean" "$(PROOF_DIR)/FixedDataIdentificationProof.lean"
	$(CHECK) -R application -o "$(PROOF_DIR)/FixedDataEntryProof.olean" application/FixedDataEntryProof.lean
	$(CHECK) -R application -o "$(PROOF_DIR)/FixedDataCompleteProof.olean" application/FixedDataCompleteProof.lean
	$(CHECK) -R application application/FixedDataPublicProof.lean

mode5-iv: tools
	cd ../crates/m-bus-core && $(CHARON) \
		--start-from crate::decryption::EncryptedPayload::_derive_iv \
		--start-from '{impl core::convert::From for crate::DeviceType}::from' \
		--start-from crate::decryption::decimal_to_bcd --opaque 'crate::_::to_id' \
		--start-from crate::bcd_hex_digits_to_u32 \
		--dest-file "$(PROOF_DIR)/mode5_iv.llbc" -- --lib --locked --features decryption-mode-5
	$(EXTRACT) "$(PROOF_DIR)/mode5_iv.llbc"
	$(LEAN) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/Mode5Iv.olean" "$(PROOF_DIR)/Mode5Iv.lean"
	$(CHECK) -R core -o "$(PROOF_DIR)/DeviceRoundTripProof.olean" core/DeviceRoundTripProof.lean
	$(CHECK) -R core -o "$(PROOF_DIR)/DecimalBcdProof.olean" core/DecimalBcdProof.lean
	sed -e 's/^import FormatA$$/import Mode5Iv/' -e 's/^open wireless_mbus_link_layer wireless_mbus_link_layer.m_bus_core$$/open m_bus_core/' core/IdentificationProof.lean > "$(PROOF_DIR)/Mode5IdentificationProof.lean"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/Mode5IdentificationProof.olean" "$(PROOF_DIR)/Mode5IdentificationProof.lean"
	$(CHECK) -R core -o "$(PROOF_DIR)/Mode5IvAssemblyProof.olean" core/Mode5IvAssemblyProof.lean
	$(CHECK) -R core core/Mode5IvProof.lean

.PHONY: production-vif
production-vif: tools
	@test -n "$(PRODUCTION_APPLICATION_CRATE)" || { echo 'Set PRODUCTION_APPLICATION_CRATE to the production m-bus-application-layer directory'; exit 1; }
	cd "$(PRODUCTION_APPLICATION_CRATE)" && $(CHARON) \
		--start-from '{impl core::convert::From for crate::value_information::ValueInformationCoding}::from' \
		--start-from crate::value_information::ValueInformationField::has_extension \
		--start-from crate::value_information::ValueInformationField::value_information_contains_ascii \
		--start-from crate::data_record::date_time_coding \
		--dest-file "$(PROOF_DIR)/product_vif.llbc" -- --lib --locked
	$(EXTRACT) "$(PROOF_DIR)/product_vif.llbc"
	sed -E 's/(ok |Result |^[[:blank:]]+)value_information[.]ValueInformationCoding/\1_root_.m_bus_application_layer.value_information.ValueInformationCoding/g' "$(PROOF_DIR)/ProductVif.lean" > "$(PROOF_DIR)/ProductVif.tmp"
	mv "$(PROOF_DIR)/ProductVif.tmp" "$(PROOF_DIR)/ProductVif.lean"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/ProductVif.olean" "$(PROOF_DIR)/ProductVif.lean"
	$(CHECK) -R application application/ProductVifProof.lean

.PHONY: production-record-consumption
production-record-consumption: tools trusted-rust-std-model
	@test -n "$(PRODUCTION_APPLICATION_CRATE)" || { echo 'Set PRODUCTION_APPLICATION_CRATE to the production m-bus-application-layer directory'; exit 1; }
	set -e; scratch=$$(mktemp -d "$(PROOF_DIR)/consumption.XXXXXX"); trap 'rm -rf "$$scratch"' EXIT; \
		product=$$(git -C "$(PRODUCTION_APPLICATION_CRATE)" rev-parse --show-toplevel); \
		git -C "$$product" archive HEAD > "$$scratch/source.tar"; \
		tar -xf "$$scratch/source.tar" -C "$$scratch"; \
		python3 application/project_descriptor.py "$$scratch/crates/m-bus-application-layer/src/compact.rs"; \
		python3 application/project_relabel.py "$$scratch/crates/m-bus-application-layer/src/data_record.rs"; \
		python3 application/project_header_sizing.py "$$scratch/crates/m-bus-application-layer/src"; \
		python3 application/project_record_retry.py "$$scratch/crates/m-bus-application-layer/src/lib.rs"; \
		cd "$$scratch/crates/m-bus-application-layer"; \
		$(CHARON) --start-from 'crate::data_record::_::parse' \
			--start-from '{impl core::iter::traits::iterator::Iterator for crate::DataRecords}::next' \
			--start-from crate::parse_data_records --start-from crate::parse_data_records_with_header \
			--start-from '{impl core::iter::traits::iterator::Iterator for crate::compact::FormatRecords}::next' \
			--start-from 'crate::compact::FormatFrame::records' --start-from 'crate::compact::read_descriptor' \
			--opaque 'crate::compact::_::next::_::call_mut' --include 'core::result::_::is_err' \
			--opaque '{impl core::convert::TryFrom<_> for crate::data_record::ProcessedDataRecordHeader}::try_from' \
			--opaque 'crate::data_record::_::assemble' \
			--opaque 'crate::data_record::_::proof_relabel_data' \
			--opaque 'crate::data_information::_::parse_with_order' \
			--opaque 'crate::data_information::_::data_size' \
			--include 'core::option::_::as_ref' --include 'core::option::_::map_or' \
			--include 'core::option::_::and_then' --include 'core::option::_::filter' \
			--include 'core::option::_::unwrap_or' --include 'core::option::_::branch' \
			--dest-file "$(PROOF_DIR)/production_consumption.llbc" -- --lib --locked $(RECORD_FEATURES)
	$(EXTRACT) -filter-trait-methods "$(PROOF_DIR)/production_consumption.llbc"
	$(call QUALIFY_VIF_TYPES,$(PROOF_DIR)/ProductionConsumption.lean)
	sed -E 's/^(def value_information[.]ValueInformationFieldExtensions[.]new[.]closure := )Unit$$/\1_root_.Unit/' "$(PROOF_DIR)/ProductionConsumption.lean" > "$(PROOF_DIR)/ProductionConsumption.tmp"
	mv "$(PROOF_DIR)/ProductionConsumption.tmp" "$(PROOF_DIR)/ProductionConsumption.lean"
	sed 's/^public import Aeneas$$/public import TrustedRustStdModel/' "$(PROOF_DIR)/ProductionConsumption.lean" > "$(PROOF_DIR)/ProductionConsumption.tmp"
	mv "$(PROOF_DIR)/ProductionConsumption.tmp" "$(PROOF_DIR)/ProductionConsumption.lean"
	$(call DECLARE_FLOAT_TYPES,$(PROOF_DIR)/ProductionConsumption.lean)
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/ProductionConsumption.olean" "$(PROOF_DIR)/ProductionConsumption.lean"
	$(CHECK) -R application -o "$(PROOF_DIR)/ProductionHeaderSizeProof.olean" application/ProductionHeaderSizeProof.lean
	$(CHECK) -R application -o "$(PROOF_DIR)/ProductionConsumptionProof.olean" application/ProductionConsumptionProof.lean
	$(CHECK) -R application -o "$(PROOF_DIR)/ProductionRawHeaderProof.olean" application/ProductionRawHeaderProof.lean
	$(CHECK) -R application application/ProductionHeaderExtensionProof.lean
	$(CHECK) -R application -o "$(PROOF_DIR)/ProductionDescriptorReadProof.olean" application/ProductionDescriptorReadProof.lean
	$(CHECK) -R application application/ProductionDescriptorProof.lean
	$(CHECK) -R application -o "$(PROOF_DIR)/ProductionRecordCursorProof.olean" application/ProductionRecordCursorProof.lean
	$(CHECK) -R application -o "$(PROOF_DIR)/ProductionRecordStepsProof.olean" application/ProductionRecordStepsProof.lean
	$(CHECK) -R application application/ProductionRecordIteratorProof.lean

.PHONY: production-record-metadata-iterator
production-record-metadata-iterator: integer-wire-math record-field-width trusted-rust-std-model
	@test -n "$(PRODUCTION_APPLICATION_CRATE)" || { echo 'Set PRODUCTION_APPLICATION_CRATE to the production m-bus-application-layer directory'; exit 1; }
	set -e; scratch=$$(mktemp -d "$(PROOF_DIR)/metadata-iterator.XXXXXX"); trap 'rm -rf "$$scratch"' EXIT; \
		product=$$(git -C "$(PRODUCTION_APPLICATION_CRATE)" rev-parse --show-toplevel); \
		git -C "$$product" archive HEAD > "$$scratch/source.tar"; \
		tar -xf "$$scratch/source.tar" -C "$$scratch"; \
		$(if $(filter 1,$(PRODUCTION_SENSOR_OMS)),python3 application/project_vif_extension_heads.py --sensor-table-check "$$scratch/crates/m-bus-application-layer/src/value_information.rs";) \
		python3 application/project_relabel.py "$$scratch/crates/m-bus-application-layer/src/data_record.rs"; \
		python3 application/production-bcd/project.py "$$scratch/crates/m-bus-application-layer/src/data_information.rs"; \
		python3 application/production-bcd/outline_bcd_entry.py "$$scratch/crates/m-bus-application-layer/src/data_information.rs"; \
		python3 application/production-bcd/outline_bcd_slow.py "$$scratch/crates/m-bus-application-layer/src/data_information.rs"; \
		python3 application/production-integer/outline.py "$$scratch/crates/m-bus-application-layer/src/data_information.rs"; \
		python3 application/production-field/outline.py "$$scratch/crates/m-bus-application-layer/src/data_information.rs"; \
		python3 application/project_label_iterator.py "$$scratch/crates/m-bus-application-layer/src/value_information.rs"; \
		rust_source=$$("$(AENEAS_HOME)/charon" toolchain-path)/lib/rustlib/src/rust/library/core/src; \
		python3 application/project_label_any.py "$$scratch/crates/m-bus-application-layer/src/value_information.rs" "$$rust_source"; \
		python3 application/project_vife_transform.py "$$scratch/crates/m-bus-application-layer/src/value_information.rs"; \
		python3 application/project_vife_rows.py "$$scratch/crates/m-bus-application-layer/src/value_information.rs"; \
		python3 application/project_primary_vif.py "$$scratch/crates/m-bus-application-layer/src/value_information.rs"; \
		python3 application/project_vif_extension_heads.py "$$scratch/crates/m-bus-application-layer/src/value_information.rs"; \
		python3 application/project_vif_head_rows.py "$$scratch/crates/m-bus-application-layer/src/value_information.rs"; \
		python3 application/project_header_sizing.py "$$scratch/crates/m-bus-application-layer/src"; \
		python3 application/project_record_retry.py "$$scratch/crates/m-bus-application-layer/src/lib.rs"; \
		python3 application/project_user_data_records.py "$$scratch/crates/m-bus-application-layer/src/lib.rs"; \
		python3 application/project_processed_header.py "$$scratch/crates/m-bus-application-layer/src/data_record.rs"; \
		python3 application/project_dif_metadata.py "$$scratch/crates/m-bus-application-layer/src/data_information.rs"; \
		python3 application/project_record_split.py source "$$scratch/crates/m-bus-application-layer/src" "$$rust_source"; \
		python3 application/project_record_len.py source "$$scratch/crates/m-bus-application-layer/src" "$$rust_source"; \
		python3 application/project_record_scan.py source "$$scratch/crates/m-bus-application-layer/src" "$$rust_source"; \
		cd "$$scratch/crates/m-bus-application-layer"; \
		$(CHARON) --start-from crate::UserDataBlock::data_records \
			--start-from crate::value_information::proof_vife_len \
			--include 'core::iter::traits::iterator::_::size_hint' \
			--start-from '{impl core::iter::traits::iterator::Iterator for crate::DataRecords}::next' \
			--start-from crate::parse_data_records_with_header \
			--start-from '{impl core::convert::From for crate::value_information::ValueInformationCoding}::from' \
			--start-from 'crate::value_information::_::has_label' \
			--start-from crate::data_information::DataFieldCoding::parse \
			--opaque crate::data_information::proof_bcd_signed_number --opaque crate::data_information::proof_bcd_float_sign \
			--opaque crate::data_information::proof_float_zero --opaque crate::data_information::proof_wide_step \
			--opaque crate::data_information::proof_wide_sign --opaque crate::data_information::proof_narrow_float \
			--opaque crate::data_information::proof_bcd_start --opaque crate::data_information::proof_bcd_accumulate \
			--include '{impl core::convert::From<u8> for i64}::from' \
			--include 'core::ops::bit::_::bitand' --include 'core::ops::bit::_::shr' \
			--include 'core::option::_::is_some_and' --include 'core::option::_::copied' \
			--include 'core::option::_::map' --include 'core::option::_::is_none' --include 'core::option::_::is_some' \
			--include 'core::option::_::clone' --include 'core::option::_::map_or' --include 'core::option::_::and_then' \
			--include 'core::option::_::filter' --include 'core::option::_::unwrap_or' --include 'core::option::_::branch' \
			--include 'core::option::_::as_ref' --include 'core::option::_::from_residual' --include 'm_bus_core::*' \
			--include 'core::convert::num::{core::convert::From<isize, u8>}::from' \
			--dest-file "$(PROOF_DIR)/record_metadata_iterator.llbc" -- --lib --locked --no-default-features $(RECORD_FEATURES) $(PRODUCTION_SENSOR_FEATURES)
	$(EXTRACT) -filter-trait-methods "$(PROOF_DIR)/record_metadata_iterator.llbc"
	$(call QUALIFY_VIF_TYPES,$(PROOF_DIR)/RecordMetadataIterator.lean)
	sed -E 's/^(def value_information[.](ValueInformationFieldExtensions[.]new[.]closure|proof_main_head_3[.]closure|nested_main_vife_info[.]closure|orthogonal_chain[.]closure) := )Unit$$/\1_root_.Unit/' "$(PROOF_DIR)/RecordMetadataIterator.lean" > "$(PROOF_DIR)/RecordMetadataIterator.tmp"
	mv "$(PROOF_DIR)/RecordMetadataIterator.tmp" "$(PROOF_DIR)/RecordMetadataIterator.lean"
	sed -E -e 's/^public import Aeneas$$/public import TrustedRustStdModel/' \
		-e 's/=> extended_link_layer[.]ExtendedLinkLayer[.]is_encrypted ell/=> _root_.m_bus_application_layer.extended_link_layer.ExtendedLinkLayer.is_encrypted ell/' \
		-e 's/(ok |Result |^[[:blank:]]+)value_information[.]ValueInformationCoding/\1_root_.m_bus_application_layer.value_information.ValueInformationCoding/g' "$(PROOF_DIR)/RecordMetadataIterator.lean" > "$(PROOF_DIR)/RecordMetadataIterator.tmp"
	mv "$(PROOF_DIR)/RecordMetadataIterator.tmp" "$(PROOF_DIR)/RecordMetadataIterator.lean"
	awk '{print} $$0 == "namespace m_bus_application_layer" {print "abbrev F32 := Float32"; print "abbrev F64 := Float"; n++} END {if (n != 1) exit 1}' "$(PROOF_DIR)/RecordMetadataIterator.lean" > "$(PROOF_DIR)/RecordMetadataIterator.tmp"
	mv "$(PROOF_DIR)/RecordMetadataIterator.tmp" "$(PROOF_DIR)/RecordMetadataIterator.lean"
	python3 application/link_field_externals.py "$(PROOF_DIR)/RecordMetadataIterator.lean" \
		application/production-bcd/BcdExternals.lean application/production-integer/IntegerExternals.lean \
		application/production-field/FloatExternals.lean
	python3 application/project_record_split.py model "$(PROOF_DIR)/RecordMetadataIterator.lean"
	python3 application/model_slice_ascii.py "$(PROOF_DIR)/RecordMetadataIterator.lean" "$$("$(AENEAS_HOME)/charon" toolchain-path)/lib/rustlib/src/rust/library/core/src"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/RecordMetadataIterator.olean" "$(PROOF_DIR)/RecordMetadataIterator.lean"
	sed 's/^import ProductionConsumption$$/import RecordMetadataIterator/' application/ProductionHeaderSizeProof.lean > "$(PROOF_DIR)/HeaderSizeOnIterator.lean"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/HeaderSizeOnIterator.olean" "$(PROOF_DIR)/HeaderSizeOnIterator.lean"
	sed 's/^import ProductionHeaderSizeProof$$/import HeaderSizeOnIterator/' application/ProductionConsumptionProof.lean > "$(PROOF_DIR)/ConsumptionOnIterator.lean"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/ConsumptionOnIterator.olean" "$(PROOF_DIR)/ConsumptionOnIterator.lean"
	sed 's/^import ProductionConsumption$$/import RecordMetadataIterator/' application/ProductionRecordCursorProof.lean > "$(PROOF_DIR)/CursorOnMetadata.lean"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/CursorOnMetadata.olean" "$(PROOF_DIR)/CursorOnMetadata.lean"
	sed -e 's/^import ProductionConsumptionProof$$/import ConsumptionOnIterator/' -e 's/^import ProductionRecordCursorProof$$/import CursorOnMetadata/' application/ProductionRecordStepsProof.lean > "$(PROOF_DIR)/StepsOnMetadata.lean"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/StepsOnMetadata.olean" "$(PROOF_DIR)/StepsOnMetadata.lean"
	sed 's/^import ProductionRecordStepsProof$$/import StepsOnMetadata/' application/ProductionRecordIteratorProof.lean > "$(PROOF_DIR)/IteratorOnMetadata.lean"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/IteratorOnMetadata.olean" "$(PROOF_DIR)/IteratorOnMetadata.lean"
	sed 's/^import ProductionDif$$/import RecordMetadataIterator/' application/DifeScanProof.lean > "$(PROOF_DIR)/DifeOnRecordMetadata.lean"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/DifeOnRecordMetadata.olean" "$(PROOF_DIR)/DifeOnRecordMetadata.lean"
	sed 's/^import DifeScanProof$$/import DifeOnRecordMetadata/' application/ProductionDifMetadataProof.lean > "$(PROOF_DIR)/DifOnRecordMetadata.lean"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/DifOnRecordMetadata.olean" "$(PROOF_DIR)/DifOnRecordMetadata.lean"
	sed 's/^import ProductVif$$/import RecordMetadataIterator/' application/ProductVifProof.lean > "$(PROOF_DIR)/CalendarOnRecordMetadata.lean"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/CalendarOnRecordMetadata.olean" "$(PROOF_DIR)/CalendarOnRecordMetadata.lean"
	sed -e 's/^import DifOnMetadata$$/import DifOnRecordMetadata/' \
		-e 's/^import CalendarOnMetadata$$/import CalendarOnRecordMetadata/' \
		application/ProductionProcessedHeaderProof.lean > "$(PROOF_DIR)/ProcessedOnRecordMetadata.lean"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/ProcessedOnRecordMetadata.olean" "$(PROOF_DIR)/ProcessedOnRecordMetadata.lean"
	sed -e 's/^import ProjectedWirelessRoot$$/import RecordMetadataIterator/' \
		-e 's/m_bus_parser m_bus_parser[.]m_bus_application_layer[.]extended_link_layer/m_bus_application_layer m_bus_application_layer.extended_link_layer/' \
		application/ProductionEllEncryptionProof.lean > "$(PROOF_DIR)/EllEncryptionOnIterator.lean"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/EllEncryptionOnIterator.olean" "$(PROOF_DIR)/EllEncryptionOnIterator.lean"
	$(CHECK) -R application -o "$(PROOF_DIR)/ProductionProcessedRecordProof.olean" application/ProductionProcessedRecordProof.lean
	$(CHECK) -R application -o "$(PROOF_DIR)/ProductionMetadataIteratorProof.olean" application/ProductionMetadataIteratorProof.lean
	sed 's/^import RecordSize$$/import RecordMetadataIterator/' application/RecordAssemblyProof.lean > "$(PROOF_DIR)/AssemblyOnRecordMetadata.lean"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/AssemblyOnRecordMetadata.olean" "$(PROOF_DIR)/AssemblyOnRecordMetadata.lean"
	$(CHECK) -R application -o "$(PROOF_DIR)/RecordRelabelProof.olean" application/RecordRelabelProof.lean
	sed 's/^import ProductionPrimaryVif$$/import RecordMetadataIterator/' application/ProductionPrimaryVifProof.lean > "$(PROOF_DIR)/PrimaryOnNumeric.lean"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/PrimaryOnNumeric.olean" "$(PROOF_DIR)/PrimaryOnNumeric.lean"
	sed -e 's/^import ProductionPrimaryVif$$/import RecordMetadataIterator/' \
		-e 's/^def plaintextFirst : Bool := false$$/def plaintextFirst : Bool := $(if $(filter 1,$(PLAINTEXT_FIRST)),true,false)/' \
		application/ProductionVifWireProof.lean > "$(PROOF_DIR)/VifOnNumeric.lean"
	sed 's/^import ProductionConsumption$$/import RecordMetadataIterator/' application/ProductionRawHeaderProof.lean > "$(PROOF_DIR)/RawHeaderOnIterator.lean"
	sed 's/^import ProductionDib$$/import RecordMetadataIterator/' application/ProductionDibProof.lean > "$(PROOF_DIR)/DibOnIterator.lean"
	python3 application/project_record_scan.py proof "$(PROOF_DIR)/DibOnIterator.lean" "$(PROOF_DIR)/VifOnNumeric.lean"
	python3 application/project_record_len.py proof "$(PROOF_DIR)/RawHeaderOnIterator.lean" "$(PROOF_DIR)/VifOnNumeric.lean"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/VifOnNumeric.olean" "$(PROOF_DIR)/VifOnNumeric.lean"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/RawHeaderOnIterator.olean" "$(PROOF_DIR)/RawHeaderOnIterator.lean"
	$(call CHECK_PRODUCTION_FIELDS,RecordMetadataIterator)
	$(CHECK) -R application -o "$(PROOF_DIR)/ProductionRecordFieldResultProof.olean" application/ProductionRecordFieldResultProof.lean
	$(CHECK) -R application -o "$(PROOF_DIR)/WholeFieldRecord.olean" application/WholeFieldRecord.lean
	$(CHECK) -R application application/ProductionConcreteRecordProof.lean
	sed 's/^import VifeCatalog$$/import RecordMetadataIterator/' application/ProductionVifeTransformsProof.lean > "$(PROOF_DIR)/VifeTransformOnIterator.lean"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/VifeTransformOnIterator.olean" "$(PROOF_DIR)/VifeTransformOnIterator.lean"
	sed 's/^import ProductionVifeTransformsProof$$/import VifeTransformOnIterator/' application/ProductionVifeRowsProof.lean > "$(PROOF_DIR)/VifeRowsOnIterator.lean"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/VifeRowsOnIterator.olean" "$(PROOF_DIR)/VifeRowsOnIterator.lean"
	sed 's/^import ProductionVifeTransformsProof$$/import VifeTransformOnIterator/' application/ProductionNonmetricRowsProof.lean > "$(PROOF_DIR)/NonmetricOnIterator.lean"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/NonmetricOnIterator.olean" "$(PROOF_DIR)/NonmetricOnIterator.lean"
	sed -e 's/^import ProductionVifeRowsProof$$/import VifeRowsOnIterator/' \
		-e 's/^import ProductionNonmetricRowsProof$$/import NonmetricOnIterator/' \
		application/ProductionVifWithTransformsProof.lean > "$(PROOF_DIR)/VifMetadataOnIterator.lean"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/VifMetadataOnIterator.olean" "$(PROOF_DIR)/VifMetadataOnIterator.lean"
ifeq ($(PRODUCTION_SENSOR_OMS),1)
	sed 's/^import SensorTable$$/import RecordMetadataIterator/' application/ProductionSensorTableProof.lean > "$(PROOF_DIR)/SensorTableOnIterator.lean"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/SensorTableOnIterator.olean" "$(PROOF_DIR)/SensorTableOnIterator.lean"
	sed 's/^import ProductionSensorTableProof$$/import SensorTableOnIterator/' application/ProductionOmsSensorRowsProof.lean > "$(PROOF_DIR)/OmsRowsOnIterator.lean"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/OmsRowsOnIterator.olean" "$(PROOF_DIR)/OmsRowsOnIterator.lean"
	{ printf 'import OmsRowsOnIterator\n'; \
		sed 's/^import ProductionVifWithTransformsProof$$/import VifMetadataOnIterator/' application/ProductionVifHeadProof.lean; } > "$(PROOF_DIR)/VifHeadOnIterator.lean"
else
	sed 's/^import ProductionVifWithTransformsProof$$/import VifMetadataOnIterator/' application/ProductionVifHeadProof.lean > "$(PROOF_DIR)/VifHeadOnIterator.lean"
endif
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/VifHeadOnIterator.olean" "$(PROOF_DIR)/VifHeadOnIterator.lean"
	sed 's/^import ProductionRawHeaderProof$$/import RawHeaderOnIterator/' application/ProductionHeaderExtensionProof.lean > "$(PROOF_DIR)/HeaderExtensionOnIterator.lean"
	python3 application/project_record_scan.py header "$(PROOF_DIR)/HeaderExtensionOnIterator.lean"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/HeaderExtensionOnIterator.olean" "$(PROOF_DIR)/HeaderExtensionOnIterator.lean"
	$(CHECK) -R application -o "$(PROOF_DIR)/ProductionRecordLabelsProof.olean" application/ProductionRecordLabelsProof.lean
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/DibOnIterator.olean" "$(PROOF_DIR)/DibOnIterator.lean"
	sed -e 's/^import DibOnExpand$$/import DibOnIterator/' \
		-e 's/^import HeaderExtensionOnExpand$$/import HeaderExtensionOnIterator/' \
		application/CompactRawHeaderProof.lean > "$(PROOF_DIR)/RawParseOnIterator.lean"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/RawParseOnIterator.olean" "$(PROOF_DIR)/RawParseOnIterator.lean"
	$(CHECK) -R application -o "$(PROOF_DIR)/ProductionRecordVifProof.olean" application/ProductionRecordVifProof.lean
	$(CHECK) -R application -o "$(PROOF_DIR)/ProductionOrdinaryRecordProof.olean" application/ProductionOrdinaryRecordProof.lean
	$(CHECK) -R application -o "$(PROOF_DIR)/ProductionMarkerRecordProof.olean" application/ProductionMarkerRecordProof.lean
	$(CHECK) -R application -o "$(PROOF_DIR)/ProductionDifeScanProof.olean" application/ProductionDifeScanProof.lean
	$(CHECK) -R application -o "$(PROOF_DIR)/ProductionRecordScanProof.olean" application/ProductionRecordScanProof.lean
	{ printf 'import ProductionDifeScanProof\n'; cat application/ProductionIteratorClosureProof.lean; } > "$(PROOF_DIR)/ProductionIteratorClosureProof.lean"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/ProductionIteratorClosureProof.olean" "$(PROOF_DIR)/ProductionIteratorClosureProof.lean"
	$(CHECK) -R application -o "$(PROOF_DIR)/ProductionIteratorTotalProof.olean" application/ProductionIteratorTotalProof.lean
	$(CHECK) -R application -o "$(PROOF_DIR)/ProductionIteratorRunCore.olean" application/ProductionIteratorRunCore.lean
	$(CHECK) -R application -o "$(PROOF_DIR)/ProductionIteratorRunProof.olean" application/ProductionIteratorRunProof.lean
	$(CHECK) -R application -o "$(PROOF_DIR)/ProductionDifeLengthProof.olean" application/ProductionDifeLengthProof.lean
	$(CHECK) -R application -o "$(PROOF_DIR)/ProductionDifeStdProof.olean" application/ProductionDifeStdProof.lean
	$(CHECK) -R application -o "$(PROOF_DIR)/ProductionHeaderStdProof.olean" application/ProductionHeaderStdProof.lean
	$(CHECK) -R application -o "$(PROOF_DIR)/ProductionIteratorStdProof.olean" application/ProductionIteratorStdProof.lean
	$(CHECK) -R application -o "$(PROOF_DIR)/ProductionSignedSampleProof.olean" application/ProductionSignedSampleProof.lean
	$(CHECK) -R application -o "$(PROOF_DIR)/ProductionPrimaryFieldProof.olean" application/ProductionPrimaryFieldProof.lean
	$(CHECK) -R application -o "$(PROOF_DIR)/ProductionSignedRecordProof.olean" application/ProductionSignedRecordProof.lean
	$(CHECK) -R application -o "$(PROOF_DIR)/ProductionRecordObservationProof.olean" application/ProductionRecordObservationProof.lean
	$(CHECK) -R application -o "$(PROOF_DIR)/ProductionBcdRecordProof.olean" application/ProductionBcdRecordProof.lean
	$(CHECK) -R application -o "$(PROOF_DIR)/ProductionVariableBcdCoreProof.olean" application/ProductionVariableBcdCoreProof.lean
	$(CHECK) -R application application/ProductionVariableBcdProof.lean
	$(CHECK) -R application -o "$(PROOF_DIR)/ProductionVariableIntegerCoreProof.olean" application/ProductionVariableIntegerCoreProof.lean
	$(CHECK) -R application application/ProductionVariableIntegerRecordProof.lean
	$(CHECK) -R application -o "$(PROOF_DIR)/ProductionFloatWireProof.olean" application/ProductionFloatWireProof.lean
	$(CHECK) -R application application/ProductionFloatRecordProof.lean
	$(CHECK) -R application -o "$(PROOF_DIR)/ProductionTextRecordCoreProof.olean" application/ProductionTextRecordCoreProof.lean
	$(CHECK) -R application application/ProductionTextRecordProof.lean
	$(CHECK) -R application -o "$(PROOF_DIR)/ProductionExtendedPrimaryRecordProof.olean" application/ProductionExtendedPrimaryRecordProof.lean
	$(CHECK) -R application -o "$(PROOF_DIR)/ProductionDifeRecordProof.olean" application/ProductionDifeRecordProof.lean
	$(CHECK) -R application -o "$(PROOF_DIR)/ProductionExtensionTableRecordProof.olean" application/ProductionExtensionTableRecordProof.lean
	$(CHECK) -R application -o "$(PROOF_DIR)/ProductionAllExtensionTablesProof.olean" application/ProductionAllExtensionTablesProof.lean
ifeq ($(PRODUCTION_SENSOR_OMS),1)
	$(CHECK) -R application application/ProductionOmsExtensionRecordProof.lean
else
	$(CHECK) -R application application/ProductionLegacyExtensionRecordProof.lean
endif

.PHONY: production-wireless-link
production-wireless-link: crc-polynomial trusted-rust-std-model
	@test -n "$(PRODUCTION_WIRELESS_CRATE)" || { echo 'Set PRODUCTION_WIRELESS_CRATE to the production wireless-mbus-link-layer directory'; exit 1; }
	set -e; scratch=$$(mktemp -d "$(PROOF_DIR)/wireless-address.XXXXXX"); trap 'rm -rf "$$scratch"' EXIT; \
		product=$$(git -C "$(PRODUCTION_WIRELESS_CRATE)" rev-parse --show-toplevel); \
		git -C "$$product" archive HEAD > "$$scratch/source.tar"; \
		tar -xf "$$scratch/source.tar" -C "$$scratch"; \
		python3 core/outline_manufacturer_char.py "$$scratch/crates/m-bus-core/src/lib.rs"; \
		cd "$$scratch/crates/wireless-mbus-link-layer"; \
		$(CHARON) --no-dedup-serialized-ast \
		--start-from 'crate::WirelessFrame::from_crc_free' \
		--start-from '{impl core::convert::TryFrom for crate::WirelessFrame}::try_from' \
		--opaque 'm_bus_core::proof_char_from_byte' \
		--include 'm_bus_core::*' \
		--include 'core::ops::range::RangeInclusive' --include 'core::ops::range::_::contains' \
		--include 'core::ops::range::_::start_bound' --include 'core::ops::range::_::end_bound' \
		--include 'core::option::_::branch' --include 'core::option::_::from_residual' --include 'crc16::*' \
		--dest-file "$(PROOF_DIR)/wireless_link_source.llbc" -- --lib --locked
	python3 wireless/split_wireless_mode.py "$(PROOF_DIR)/wireless_link_source.llbc" "$(PROOF_DIR)/wireless_mode_split.llbc"
	python3 wireless/distribute_wireless_device_branch.py "$(PROOF_DIR)/wireless_mode_split.llbc" "$(PROOF_DIR)/production_wireless.llbc"
	$(EXTRACT) -filter-trait-methods "$(PROOF_DIR)/production_wireless.llbc"
	sed -e 's/^public import ManufacturerDirect.Types$$/public import Aeneas/' \
		-e 's/m_bus_application_layer/wireless_mbus_link_layer/g' \
		core/ManufacturerExternals.lean > "$(PROOF_DIR)/WirelessManufacturerExternals.lean"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/WirelessManufacturerExternals.olean" "$(PROOF_DIR)/WirelessManufacturerExternals.lean"
	python3 wireless/link_manufacturer_model.py "$(PROOF_DIR)/ProductionWireless.lean" "$(PROOF_DIR)/ProductionWireless.lean.tmp"
	mv "$(PROOF_DIR)/ProductionWireless.lean.tmp" "$(PROOF_DIR)/ProductionWireless.lean"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/ProductionWireless.olean" "$(PROOF_DIR)/ProductionWireless.lean"
	sed 's/^import FormatA$$/import ProductionWireless/' core/FunctionProof.lean > "$(PROOF_DIR)/FunctionOnWireProof.lean"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/FunctionOnWireProof.olean" "$(PROOF_DIR)/FunctionOnWireProof.lean"
	sed 's/^import FormatA$$/import ProductionWireless/' wireless/WirelessCrcProof.lean > "$(PROOF_DIR)/WirelessOnWireCrc.lean"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/WirelessOnWireCrc.olean" "$(PROOF_DIR)/WirelessOnWireCrc.lean"
	$(CHECK) -R wireless -o "$(PROOF_DIR)/ProductionTrailingCrcProof.olean" wireless/ProductionTrailingCrcProof.lean
	sed 's/^import ProductionWirelessAddress$$/import ProductionWireless/' wireless/ProductionWirelessAddressProof.lean > "$(PROOF_DIR)/WirelessAddressOnWireProof.lean"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/WirelessAddressOnWireProof.olean" "$(PROOF_DIR)/WirelessAddressOnWireProof.lean"
	sed 's/^import FormatA$$/import ProductionWireless/' core/IdentificationProof.lean > "$(PROOF_DIR)/WirelessIdentificationOnWireProof.lean"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/WirelessIdentificationOnWireProof.olean" "$(PROOF_DIR)/WirelessIdentificationOnWireProof.lean"
	$(CHECK) -R wireless -o "$(PROOF_DIR)/ProductionWirelessDeviceProof.olean" wireless/ProductionWirelessDeviceProof.lean
	sed -e 's/^import ManufacturerDirect.Funs$$/import ProductionWireless/' \
		-e 's/m_bus_application_layer/wireless_mbus_link_layer/g' \
		core/ManufacturerSemantics.lean > "$(PROOF_DIR)/WirelessManufacturerSemantics.lean"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/WirelessManufacturerSemantics.olean" "$(PROOF_DIR)/WirelessManufacturerSemantics.lean"
	$(CHECK) -R wireless wireless/ProductionWirelessProof.lean

.PHONY: production-format-frame
production-format-frame: wire-bytes crc-polynomial
	@test -n "$(PRODUCTION_APPLICATION_CRATE)" || { echo 'Set PRODUCTION_APPLICATION_CRATE to the production m-bus-application-layer directory'; exit 1; }
	set -e; scratch=$$(mktemp -d "$(PROOF_DIR)/format.XXXXXX"); trap 'rm -rf "$$scratch"' EXIT; \
		product=$$(git -C "$(PRODUCTION_APPLICATION_CRATE)" rev-parse --show-toplevel); \
		git -C "$$product" archive HEAD > "$$scratch/source.tar"; \
		tar -xf "$$scratch/source.tar" -C "$$scratch"; \
		python3 application/project_descriptor.py "$$scratch/crates/m-bus-application-layer/src/compact.rs" --direct-next; \
	python3 application/outline_format_check.py "$$scratch/crates/m-bus-application-layer/src/compact.rs" --recursive; \
		cd "$$scratch/crates/m-bus-application-layer"; \
		$(CHARON) --start-from 'crate::compact::FormatFrame::parse' --start-from crate::data_information::DataFieldCoding::data_size \
			--opaque 'crate::compact::check_descriptors' --include m_bus_core::ApplicationLayerError \
			--dest-file "$(PROOF_DIR)/format_frame_source.llbc" -- --lib --locked --no-default-features
	python3 tools/lower_slice_metadata.py compact-header "$(PROOF_DIR)/format_frame_source.llbc" "$(PROOF_DIR)/production_format_frame.llbc"
	$(EXTRACT) -filter-trait-methods "$(PROOF_DIR)/production_format_frame.llbc"
	$(CHECK) -R application -o "$(PROOF_DIR)/TrustedCompactMetadata.olean" application/TrustedCompactMetadata.lean
	awk '/^public import Aeneas$$/ { print "public import TrustedCompactMetadata"; found++; next } { print } END { if (found != 1) exit 1 }' \
		"$(PROOF_DIR)/ProductionFormatFrame.lean" > "$(PROOF_DIR)/ProductionFormatFrame.tmp"
	mv "$(PROOF_DIR)/ProductionFormatFrame.tmp" "$(PROOF_DIR)/ProductionFormatFrame.lean"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/ProductionFormatFrame.olean" "$(PROOF_DIR)/ProductionFormatFrame.lean"
	sed 's/^import CompactSignature$$/import ProductionFormatFrame/' application/CompactSignatureProof.lean > "$(PROOF_DIR)/FormatSignatureOnWire.lean"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/FormatSignatureOnWire.olean" "$(PROOF_DIR)/FormatSignatureOnWire.lean"
	$(CHECK) -R application application/ProductionFormatFrameProof.lean

.PHONY: production-compact-expand
production-compact-expand: crc-polynomial record-field-width trusted-rust-std-model
	@test -n "$(PRODUCTION_APPLICATION_CRATE)" || { echo 'Set PRODUCTION_APPLICATION_CRATE to the production m-bus-application-layer directory'; exit 1; }
	set -e; scratch=$$(mktemp -d "$(PROOF_DIR)/format.XXXXXX"); trap 'rm -rf "$$scratch"' EXIT; \
		product=$$(git -C "$(PRODUCTION_APPLICATION_CRATE)" rev-parse --show-toplevel); \
		git -C "$$product" archive HEAD > "$$scratch/source.tar"; \
		tar -xf "$$scratch/source.tar" -C "$$scratch"; \
		python3 application/outline_compact_writer.py "$$scratch/crates/m-bus-application-layer/src/compact.rs"; \
		python3 application/project_compact_writer.py "$$scratch/crates/m-bus-application-layer/src/compact.rs"; \
		python3 application/project_compact_padding.py "$$scratch/crates/m-bus-application-layer/src/compact.rs"; \
		python3 application/project_descriptor.py "$$scratch/crates/m-bus-application-layer/src/compact.rs" --direct-next; \
		python3 application/project_relabel.py "$$scratch/crates/m-bus-application-layer/src/data_record.rs"; \
		python3 application/project_header_sizing.py "$$scratch/crates/m-bus-application-layer/src"; \
		python3 application/project_processed_header.py "$$scratch/crates/m-bus-application-layer/src/data_record.rs"; \
		python3 application/project_dif_metadata.py "$$scratch/crates/m-bus-application-layer/src/data_information.rs"; \
		python3 application/project_vife_transform.py "$$scratch/crates/m-bus-application-layer/src/value_information.rs"; \
		python3 application/project_vife_rows.py "$$scratch/crates/m-bus-application-layer/src/value_information.rs"; \
		python3 application/project_primary_vif.py "$$scratch/crates/m-bus-application-layer/src/value_information.rs"; \
		python3 application/project_vif_extension_heads.py "$$scratch/crates/m-bus-application-layer/src/value_information.rs"; \
		python3 application/project_vif_head_rows.py "$$scratch/crates/m-bus-application-layer/src/value_information.rs"; \
		cd "$$scratch/crates/m-bus-application-layer"; \
		$(CHARON) --start-from 'crate::compact::CompactFrame::expand' \
			--start-from 'crate::data_record::_::parse' \
			--start-from '{impl core::convert::From for crate::value_information::ValueInformationCoding}::from' \
			--include 'core::option::_::clone' --include 'core::option::_::map' --include 'core::option::_::is_none' --include 'core::option::_::is_some' --include 'core::option::_::is_some_and' \
			--opaque 'crate::data_record::_::assemble' --opaque 'crate::data_record::_::proof_relabel_data' \
			--opaque 'crate::data_information::_::parse_with_order' \
			--include 'core::option::_::map_or' --include 'core::option::_::and_then' \
			--include 'core::option::_::filter' --include 'core::option::_::unwrap_or' \
			--include 'core::option::_::branch' \
			--include 'core::option::_::as_ref' --include m_bus_core::ApplicationLayerError \
			--dest-file "$(PROOF_DIR)/production_expand.llbc" -- --lib --locked --no-default-features $(RECORD_FEATURES)
	$(EXTRACT) -filter-trait-methods "$(PROOF_DIR)/production_expand.llbc"
	$(call QUALIFY_VIF_TYPES,$(PROOF_DIR)/ProductionExpand.lean)
	sed -E -e 's/^(def value_information[.](ValueInformationFieldExtensions[.]new[.]closure|proof_main_head_3[.]closure|nested_main_vife_info[.]closure|orthogonal_chain[.]closure) := )Unit$$/\1_root_.Unit/' \
		-e 's/(ok |Result |^[[:blank:]]+)value_information[.]ValueInformationCoding/\1_root_.m_bus_application_layer.value_information.ValueInformationCoding/g' \
		-e 's/^public import Aeneas$$/public import TrustedRustStdModel/' \
		"$(PROOF_DIR)/ProductionExpand.lean" > "$(PROOF_DIR)/ProductionExpand.tmp"
	mv "$(PROOF_DIR)/ProductionExpand.tmp" "$(PROOF_DIR)/ProductionExpand.lean"
	$(call DECLARE_FLOAT_TYPES,$(PROOF_DIR)/ProductionExpand.lean)
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/ProductionExpand.olean" "$(PROOF_DIR)/ProductionExpand.lean"
	sed 's/^import CompactSignature$$/import ProductionExpand/' application/CompactSignatureProof.lean > "$(PROOF_DIR)/SignatureOnExpand.lean"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/SignatureOnExpand.olean" "$(PROOF_DIR)/SignatureOnExpand.lean"
	sed 's/^import ProductionFieldSize$$/import ProductionExpand/' application/ProductionFieldSizeProof.lean > "$(PROOF_DIR)/SizeOnExpand.lean"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/SizeOnExpand.olean" "$(PROOF_DIR)/SizeOnExpand.lean"
	$(CHECK) -R application -o "$(PROOF_DIR)/CompactWriterProof.olean" application/CompactWriterProof.lean
	$(CHECK) -R application -o "$(PROOF_DIR)/CompactWriterRunProof.olean" application/CompactWriterRunProof.lean
	$(CHECK) -R application -o "$(PROOF_DIR)/CompactPaddingProof.olean" application/CompactPaddingProof.lean
	sed 's/^import ProductionConsumption$$/import ProductionExpand/' application/ProductionHeaderSizeProof.lean > "$(PROOF_DIR)/HeaderSizeOnExpand.lean"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/HeaderSizeOnExpand.olean" "$(PROOF_DIR)/HeaderSizeOnExpand.lean"
	sed 's/^import ProductionHeaderSizeProof$$/import HeaderSizeOnExpand/' application/ProductionConsumptionProof.lean > "$(PROOF_DIR)/ConsumptionOnExpand.lean"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/ConsumptionOnExpand.olean" "$(PROOF_DIR)/ConsumptionOnExpand.lean"
	sed -e 's/^import ProductionConsumption$$/import ProductionExpand/' \
		-e 's/^import ProductionHeaderSizeProof$$/import HeaderSizeOnExpand/' \
		application/ProductionDescriptorReadProof.lean > "$(PROOF_DIR)/DescriptorReadOnExpand.lean"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/DescriptorReadOnExpand.olean" "$(PROOF_DIR)/DescriptorReadOnExpand.lean"
	$(CHECK) -R application -o "$(PROOF_DIR)/CompactTraversalProof.olean" application/CompactTraversalProof.lean
	sed 's/^import ProductionConsumption$$/import ProductionExpand/' application/ProductionRawHeaderProof.lean > "$(PROOF_DIR)/RawHeaderOnExpand.lean"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/RawHeaderOnExpand.olean" "$(PROOF_DIR)/RawHeaderOnExpand.lean"
	sed 's/^import ProductionRawHeaderProof$$/import RawHeaderOnExpand/' application/ProductionHeaderExtensionProof.lean > "$(PROOF_DIR)/HeaderExtensionOnExpand.lean"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/HeaderExtensionOnExpand.olean" "$(PROOF_DIR)/HeaderExtensionOnExpand.lean"
	sed 's/^import ProductionDib$$/import ProductionExpand/' application/ProductionDibProof.lean > "$(PROOF_DIR)/DibOnExpand.lean"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/DibOnExpand.olean" "$(PROOF_DIR)/DibOnExpand.lean"
	$(CHECK) -R application -o "$(PROOF_DIR)/CompactRawHeaderProof.olean" application/CompactRawHeaderProof.lean
	sed 's/^import ProductionDif$$/import ProductionExpand/' application/DifeScanProof.lean > "$(PROOF_DIR)/DifeOnMetadata.lean"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/DifeOnMetadata.olean" "$(PROOF_DIR)/DifeOnMetadata.lean"
	sed 's/^import DifeScanProof$$/import DifeOnMetadata/' application/ProductionDifMetadataProof.lean > "$(PROOF_DIR)/DifOnMetadata.lean"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/DifOnMetadata.olean" "$(PROOF_DIR)/DifOnMetadata.lean"
	sed 's/^import ProductVif$$/import ProductionExpand/' application/ProductVifProof.lean > "$(PROOF_DIR)/CalendarOnMetadata.lean"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/CalendarOnMetadata.olean" "$(PROOF_DIR)/CalendarOnMetadata.lean"
	$(CHECK) -R application -o "$(PROOF_DIR)/ProductionProcessedHeaderProof.olean" application/ProductionProcessedHeaderProof.lean
	sed -e 's/^import ProductionPrimaryVif$$/import ProductionExpand/' \
		-e 's/^def plaintextFirst : Bool := false$$/def plaintextFirst : Bool := $(if $(filter 1,$(PLAINTEXT_FIRST)),true,false)/' \
		application/ProductionVifWireProof.lean > "$(PROOF_DIR)/VifOnExpand.lean"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/VifOnExpand.olean" "$(PROOF_DIR)/VifOnExpand.lean"
	sed 's/^import VifeCatalog$$/import ProductionExpand/' application/ProductionVifeTransformsProof.lean > "$(PROOF_DIR)/VifeTransformOnExpand.lean"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/VifeTransformOnExpand.olean" "$(PROOF_DIR)/VifeTransformOnExpand.lean"
	sed 's/^import ProductionVifeTransformsProof$$/import VifeTransformOnExpand/' application/ProductionVifeRowsProof.lean > "$(PROOF_DIR)/VifeRowsOnExpand.lean"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/VifeRowsOnExpand.olean" "$(PROOF_DIR)/VifeRowsOnExpand.lean"
	sed 's/^import ProductionVifeTransformsProof$$/import VifeTransformOnExpand/' application/ProductionNonmetricRowsProof.lean > "$(PROOF_DIR)/NonmetricOnExpand.lean"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/NonmetricOnExpand.olean" "$(PROOF_DIR)/NonmetricOnExpand.lean"
	sed -e 's/^import ProductionVifeRowsProof$$/import VifeRowsOnExpand/' \
		-e 's/^import ProductionNonmetricRowsProof$$/import NonmetricOnExpand/' \
		application/ProductionVifWithTransformsProof.lean > "$(PROOF_DIR)/VifMetadataOnExpand.lean"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/VifMetadataOnExpand.olean" "$(PROOF_DIR)/VifMetadataOnExpand.lean"
	sed 's/^import ProductionVifWithTransformsProof$$/import VifMetadataOnExpand/' application/ProductionVifHeadProof.lean > "$(PROOF_DIR)/VifHeadOnExpand.lean"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/VifHeadOnExpand.olean" "$(PROOF_DIR)/VifHeadOnExpand.lean"
	$(CHECK) -R application application/ProductionExpandProof.lean

.PHONY: production-dif-metadata
production-dif-metadata: tools
	@test -n "$(PRODUCTION_APPLICATION_CRATE)" || { echo 'Set PRODUCTION_APPLICATION_CRATE to the production m-bus-application-layer directory'; exit 1; }
	set -e; scratch=$$(mktemp -d "$(PROOF_DIR)/dif-metadata.XXXXXX"); trap 'rm -rf "$$scratch"' EXIT; \
		product=$$(git -C "$(PRODUCTION_APPLICATION_CRATE)" rev-parse --show-toplevel); \
		git -C "$$product" archive HEAD > "$$scratch/source.tar"; \
		tar -xf "$$scratch/source.tar" -C "$$scratch"; \
		python3 application/project_dif_metadata.py "$$scratch/crates/m-bus-application-layer/src/data_information.rs"; \
		cd "$$scratch/crates/m-bus-application-layer"; \
		$(CHARON) --start-from '{impl core::convert::TryFrom for crate::data_information::DataInformation}::try_from' \
			--include 'core::option::_::as_ref' --include 'core::option::_::branch' --include 'core::option::_::clone' \
			--dest-file "$(PROOF_DIR)/production_dif.llbc" -- --lib --locked
	$(EXTRACT) -filter-trait-methods "$(PROOF_DIR)/production_dif.llbc"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/ProductionDif.olean" "$(PROOF_DIR)/ProductionDif.lean"
	$(CHECK) -R application -o "$(PROOF_DIR)/DifeScanProof.olean" application/DifeScanProof.lean
	$(CHECK) -R application application/ProductionDifMetadataProof.lean

.PHONY: production-manufacturer-decoder
production-manufacturer-decoder: wire-bytes
	@test -n "$(PRODUCTION_APPLICATION_CRATE)" || { echo 'Set PRODUCTION_APPLICATION_CRATE to the production m-bus-application-layer directory'; exit 1; }
	set -e; scratch=$$(mktemp -d "$(PROOF_DIR)/manufacturer.XXXXXX"); trap 'rm -rf "$$scratch"' EXIT; \
		product=$$(git -C "$(PRODUCTION_APPLICATION_CRATE)" rev-parse --show-toplevel); \
		git -C "$$product" archive HEAD > "$$scratch/source.tar"; \
		tar -xf "$$scratch/source.tar" -C "$$scratch"; \
		python3 core/outline_manufacturer_char.py "$$scratch/crates/m-bus-core/src/lib.rs"; \
		cd "$$scratch/crates/m-bus-application-layer"; \
		$(CHARON) --start-from crate::LongTplHeader::manufacturer_from_wire --include 'm_bus_core::_::from_id' \
			--include 'm_bus_core::_::CODE_MASK' --opaque 'm_bus_core::proof_char_from_byte' \
			--include m_bus_core::ManufacturerCode --include m_bus_core::ApplicationLayerError \
			--dest-file "$(PROOF_DIR)/manufacturer_direct.llbc" -- --lib --locked --no-default-features
	mkdir -p "$(PROOF_DIR)/ManufacturerDirect"
	"$(AENEAS_HOME)/aeneas" -backend lean -split-files -filter-trait-methods -dest "$(PROOF_DIR)/ManufacturerDirect" "$(PROOF_DIR)/manufacturer_direct.llbc"
	cp core/ManufacturerExternals.lean "$(PROOF_DIR)/ManufacturerDirect/FunsExternal.lean"
	for model in Types FunsExternal Funs; do \
		$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/ManufacturerDirect/$$model.olean" "$(PROOF_DIR)/ManufacturerDirect/$$model.lean" || exit 1; \
	done
	$(CHECK) -R core -o "$(PROOF_DIR)/ManufacturerSemantics.olean" core/ManufacturerSemantics.lean
	sed 's/^import ProductManufacturer$$/import ManufacturerDirect.Funs/' application/WireManufacturerOrderProof.lean > "$(PROOF_DIR)/OrderOnManufacturer.lean"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/OrderOnManufacturer.olean" "$(PROOF_DIR)/OrderOnManufacturer.lean"
	$(CHECK) -R core core/ManufacturerOnWire.lean

.PHONY: production-primary-vif
production-primary-vif: tools
	@test -n "$(PRODUCTION_APPLICATION_CRATE)" || { echo 'Set PRODUCTION_APPLICATION_CRATE to the production m-bus-application-layer directory'; exit 1; }
	set -e; scratch=$$(mktemp -d "$(PROOF_DIR)/primary-vif.XXXXXX"); trap 'rm -rf "$$scratch"' EXIT; \
		product=$$(git -C "$(PRODUCTION_APPLICATION_CRATE)" rev-parse --show-toplevel); \
		git -C "$$product" archive HEAD > "$$scratch/source.tar"; \
		tar -xf "$$scratch/source.tar" -C "$$scratch"; \
		python3 application/project_primary_vif.py "$$scratch/crates/m-bus-application-layer/src/value_information.rs"; \
		cd "$$scratch/crates/m-bus-application-layer"; \
		$(CHARON) --start-from '{impl core::convert::TryFrom for crate::value_information::ValueInformation}::try_from' \
			--start-from '{impl core::convert::TryFrom for crate::value_information::ValueInformationBlock}::try_from' \
			--opaque crate::value_information::proof_nonprimary_vif --opaque crate::value_information::proof_extended_metadata \
			--include 'core::option::_::is_none' --include 'core::option::_::is_some' --include 'core::option::_::is_some_and' --include 'core::option::_::unwrap_or' \
			--include 'core::option::_::clone' \
			--dest-file "$(PROOF_DIR)/production_primary_vif.llbc" -- --lib --locked $(RECORD_FEATURES)
	$(EXTRACT) -filter-trait-methods "$(PROOF_DIR)/production_primary_vif.llbc"
	$(call QUALIFY_VIF_TYPES,$(PROOF_DIR)/ProductionPrimaryVif.lean)
	sed -E 's/(ok |Result |^[[:blank:]]+)value_information[.]ValueInformationCoding/\1_root_.m_bus_application_layer.value_information.ValueInformationCoding/g; s/^(def value_information[.](ValueInformationFieldExtensions[.]new[.]closure|orthogonal_chain[.]closure) := )Unit$$/\1_root_.Unit/' "$(PROOF_DIR)/ProductionPrimaryVif.lean" > "$(PROOF_DIR)/ProductionPrimaryVif.tmp"
	mv "$(PROOF_DIR)/ProductionPrimaryVif.tmp" "$(PROOF_DIR)/ProductionPrimaryVif.lean"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/ProductionPrimaryVif.olean" "$(PROOF_DIR)/ProductionPrimaryVif.lean"
	$(CHECK) -R application -o "$(PROOF_DIR)/ProductionPrimaryVifProof.olean" application/ProductionPrimaryVifProof.lean
	$(CHECK) -R application -o "$(PROOF_DIR)/ProductionVifRowInfo.olean" application/ProductionVifRowInfo.lean
	$(CHECK) -R application -o "$(PROOF_DIR)/ProductionPrimaryHeadTotalProof.olean" application/ProductionPrimaryHeadTotalProof.lean
	sed 's/^def plaintextFirst : Bool := false$$/def plaintextFirst : Bool := $(if $(filter 1,$(PLAINTEXT_FIRST)),true,false)/' application/ProductionVifWireProof.lean > "$(PROOF_DIR)/ProductionVifWireProof.lean"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/ProductionVifWireProof.olean" "$(PROOF_DIR)/ProductionVifWireProof.lean"
	$(CHECK) -R application application/ProductionPrimaryVifEntryProof.lean

.PHONY: production-vif-metadata-path
production-vif-metadata-path: tools
	@test -n "$(PRODUCTION_APPLICATION_CRATE)" || { echo 'Set PRODUCTION_APPLICATION_CRATE to the production m-bus-application-layer directory'; exit 1; }
	set -e; scratch=$$(mktemp -d "$(PROOF_DIR)/vif-metadata.XXXXXX"); trap 'rm -rf "$$scratch"' EXIT; \
		product=$$(git -C "$(PRODUCTION_APPLICATION_CRATE)" rev-parse --show-toplevel); \
		git -C "$$product" archive HEAD > "$$scratch/source.tar"; \
		tar -xf "$$scratch/source.tar" -C "$$scratch"; \
		python3 application/project_primary_vif.py "$$scratch/crates/m-bus-application-layer/src/value_information.rs"; \
		python3 application/project_vif_extension_heads.py "$$scratch/crates/m-bus-application-layer/src/value_information.rs"; \
		cd "$$scratch/crates/m-bus-application-layer"; \
		$(CHARON) --start-from '{impl core::convert::TryFrom for crate::value_information::ValueInformation}::try_from' \
			--opaque crate::value_information::proof_main_head \
			--opaque crate::value_information::proof_alternate_head \
			--opaque '{impl core::iter::traits::iterator::Iterator for crate::value_information::OrthogonalVifes}::next' \
			--opaque crate::value_information::non_metric_units \
			--include 'core::option::_::is_none' --include 'core::option::_::is_some' --include 'core::option::_::is_some_and' \
			--include 'core::option::_::unwrap_or' --include 'core::option::_::clone' \
			--dest-file "$(PROOF_DIR)/vif_metadata_path.llbc" -- --lib --locked $(RECORD_FEATURES)
	$(EXTRACT) -filter-trait-methods "$(PROOF_DIR)/vif_metadata_path.llbc"
	$(call QUALIFY_VIF_TYPES,$(PROOF_DIR)/VifMetadataPath.lean)
	sed -E -e 's/(ok |Result |^[[:blank:]]+)value_information[.]ValueInformationCoding/\1_root_.m_bus_application_layer.value_information.ValueInformationCoding/g' \
		-e 's/^(def value_information[.](proof_extended_metadata|orthogonal_chain)[.]closure := )Unit$$/\1_root_.Unit/' \
		"$(PROOF_DIR)/VifMetadataPath.lean" > "$(PROOF_DIR)/VifMetadataPath.tmp"
	mv "$(PROOF_DIR)/VifMetadataPath.tmp" "$(PROOF_DIR)/VifMetadataPath.lean"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/VifMetadataPath.olean" "$(PROOF_DIR)/VifMetadataPath.lean"
	$(CHECK) -R application application/ProductionVifMetadataPathProof.lean

.PHONY: production-wildcard-readout
production-wildcard-readout: production-vif-metadata-path
	$(CHECK) -R application application/ProductionWildcardReadoutProof.lean

.PHONY: production-vife-transforms
production-vife-transforms: tools
	@test -n "$(PRODUCTION_APPLICATION_CRATE)" || { echo 'Set PRODUCTION_APPLICATION_CRATE to the production m-bus-application-layer directory'; exit 1; }
	set -e; scratch=$$(mktemp -d "$(PROOF_DIR)/vife.XXXXXX"); trap 'rm -rf "$$scratch"' EXIT; \
		product=$$(git -C "$(PRODUCTION_APPLICATION_CRATE)" rev-parse --show-toplevel); \
		git -C "$$product" archive HEAD > "$$scratch/source.tar"; \
		tar -xf "$$scratch/source.tar" -C "$$scratch"; \
		python3 application/project_vife_transform.py "$$scratch/crates/m-bus-application-layer/src/value_information.rs"; \
		python3 application/project_vife_rows.py "$$scratch/crates/m-bus-application-layer/src/value_information.rs"; \
		cd "$$scratch/crates/m-bus-application-layer"; \
		$(CHARON) --start-from 'crate::value_information::non_metric_units' \
			--start-from 'crate::value_information::proof_vife_fold' \
			--dest-file "$(PROOF_DIR)/vife_catalog.llbc" -- --lib --locked $(RECORD_FEATURES)
	$(EXTRACT) -filter-trait-methods "$(PROOF_DIR)/vife_catalog.llbc"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/VifeCatalog.olean" "$(PROOF_DIR)/VifeCatalog.lean"
	$(CHECK) -R application -o "$(PROOF_DIR)/ProductionVifeTransformsProof.olean" application/ProductionVifeTransformsProof.lean
	$(CHECK) -R application application/ProductionVifeRowsProof.lean
	$(CHECK) -R application application/ProductionOrthogonalVifeProof.lean
	$(CHECK) -R application application/ProductionNonmetricRowsProof.lean

.PHONY: production-vif-bounded-metadata
production-vif-bounded-metadata: tools
	@test -n "$(PRODUCTION_APPLICATION_CRATE)" || { echo 'Set PRODUCTION_APPLICATION_CRATE to the production m-bus-application-layer directory'; exit 1; }
	set -e; scratch=$$(mktemp -d "$(PROOF_DIR)/vif-metadata.XXXXXX"); trap 'rm -rf "$$scratch"' EXIT; \
		product=$$(git -C "$(PRODUCTION_APPLICATION_CRATE)" rev-parse --show-toplevel); \
		git -C "$$product" archive HEAD > "$$scratch/source.tar"; \
		tar -xf "$$scratch/source.tar" -C "$$scratch"; \
		python3 application/project_vife_transform.py "$$scratch/crates/m-bus-application-layer/src/value_information.rs"; \
		python3 application/project_vife_rows.py "$$scratch/crates/m-bus-application-layer/src/value_information.rs"; \
		python3 application/project_primary_vif.py "$$scratch/crates/m-bus-application-layer/src/value_information.rs"; \
		python3 application/project_vif_extension_heads.py "$$scratch/crates/m-bus-application-layer/src/value_information.rs"; \
		python3 application/project_vif_head_rows.py "$$scratch/crates/m-bus-application-layer/src/value_information.rs"; \
		cd "$$scratch/crates/m-bus-application-layer"; \
		$(CHARON) --start-from '{impl core::convert::TryFrom for crate::value_information::ValueInformation}::try_from' \
			--include 'core::option::_::is_none' --include 'core::option::_::is_some' --include 'core::option::_::is_some_and' --include 'core::option::_::map' \
			--include 'core::option::_::unwrap_or' --include 'core::option::_::clone' \
			--dest-file "$(PROOF_DIR)/vife_catalog.llbc" -- --lib --locked $(RECORD_FEATURES)
	$(EXTRACT) -filter-trait-methods "$(PROOF_DIR)/vife_catalog.llbc"
	$(call QUALIFY_VIF_TYPES,$(PROOF_DIR)/VifeCatalog.lean)
	sed -E -e 's/(ok |Result |^[[:blank:]]+)value_information[.]ValueInformationCoding/\1_root_.m_bus_application_layer.value_information.ValueInformationCoding/g' \
		-e 's/^(def value_information[.](proof_main_head_3|nested_main_vife_info|orthogonal_chain)[.]closure := )Unit$$/\1_root_.Unit/' \
		"$(PROOF_DIR)/VifeCatalog.lean" > "$(PROOF_DIR)/VifeCatalog.tmp"
	mv "$(PROOF_DIR)/VifeCatalog.tmp" "$(PROOF_DIR)/VifeCatalog.lean"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/VifeCatalog.olean" "$(PROOF_DIR)/VifeCatalog.lean"
	$(CHECK) -R application -o "$(PROOF_DIR)/ProductionVifeTransformsProof.olean" application/ProductionVifeTransformsProof.lean
	$(CHECK) -R application -o "$(PROOF_DIR)/ProductionVifeRowsProof.olean" application/ProductionVifeRowsProof.lean
	$(CHECK) -R application -o "$(PROOF_DIR)/ProductionNonmetricRowsProof.olean" application/ProductionNonmetricRowsProof.lean
	$(CHECK) -R application -o "$(PROOF_DIR)/ProductionVifWithTransformsProof.olean" application/ProductionVifWithTransformsProof.lean
	$(CHECK) -R application application/ProductionVifHeadProof.lean

.PHONY: production-wireless-diagnostics
production-wireless-diagnostics: trusted-rust-std-model
	@test -n "$(PRODUCTION_WIRELESS_CRATE)" || { echo 'Set PRODUCTION_WIRELESS_CRATE to the production wireless-mbus-link-layer directory'; exit 1; }
	set -e; scratch=$$(mktemp -d "$(PROOF_DIR)/wireless-diagnostics.XXXXXX"); trap 'rm -rf "$$scratch"' EXIT; \
		product=$$(git -C "$(PRODUCTION_WIRELESS_CRATE)" rev-parse --show-toplevel); \
		git -C "$$product" archive HEAD > "$$scratch/source.tar"; \
		tar -xf "$$scratch/source.tar" -C "$$scratch"; \
		python3 wireless/outline_diagnostic_chunk.py "$$scratch/crates/wireless-mbus-link-layer/src/lib.rs"; \
		python3 core/outline_manufacturer_char.py "$$scratch/crates/m-bus-core/src/lib.rs"; \
		cd "$$scratch/crates/wireless-mbus-link-layer"; \
		$(CHARON) --no-dedup-serialized-ast --start-from crate::ManufacturerId::parse_detailed \
			--start-from '{impl core::convert::From for crate::FrameError}::from' \
			--opaque 'm_bus_core::proof_char_from_byte' --include 'm_bus_core::*' \
			--include 'core::ops::range::RangeInclusive' --include 'core::ops::range::_::contains' \
			--include 'core::ops::range::_::start_bound' --include 'core::ops::range::_::end_bound' \
			--include 'core::result::_::map_err' --include 'core::result::_::is_err' \
			--dest-file "$(PROOF_DIR)/wireless_diagnostic_source.llbc" -- --lib --locked --no-default-features
	python3 wireless/distribute_wireless_device_branch.py "$(PROOF_DIR)/wireless_diagnostic_source.llbc" "$(PROOF_DIR)/wireless_diagnostics.llbc"
	$(EXTRACT) -filter-trait-methods "$(PROOF_DIR)/wireless_diagnostics.llbc"
	sed -e 's/^public import ManufacturerDirect.Types$$/public import Aeneas/' \
		-e 's/m_bus_application_layer/wireless_mbus_link_layer/g' \
		core/ManufacturerExternals.lean > "$(PROOF_DIR)/WirelessDiagnosticManufacturerExternals.lean"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/WirelessDiagnosticManufacturerExternals.olean" "$(PROOF_DIR)/WirelessDiagnosticManufacturerExternals.lean"
	python3 wireless/link_manufacturer_model.py "$(PROOF_DIR)/WirelessDiagnostics.lean" \
		"$(PROOF_DIR)/WirelessDiagnostics.lean" WirelessDiagnosticManufacturerExternals
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/WirelessDiagnostics.olean" "$(PROOF_DIR)/WirelessDiagnostics.lean"
	sed 's/^import FormatA$$/import WirelessDiagnostics/' core/IdentificationProof.lean > "$(PROOF_DIR)/IdentificationOnWirelessDiagnostics.lean"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/IdentificationOnWirelessDiagnostics.olean" "$(PROOF_DIR)/IdentificationOnWirelessDiagnostics.lean"
	sed 's/^import ProductionWirelessAddress$$/import WirelessDiagnostics/' wireless/ProductionWirelessAddressProof.lean > "$(PROOF_DIR)/WirelessAddressOnDiagnostics.lean"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/WirelessAddressOnDiagnostics.olean" "$(PROOF_DIR)/WirelessAddressOnDiagnostics.lean"
	$(CHECK) -R wireless -o "$(PROOF_DIR)/ProductionWirelessDiagnosticsProof.olean" wireless/ProductionWirelessDiagnosticsProof.lean

.PHONY: production-ell-ii-dispatch
production-ell-ii-dispatch: wire-bytes trusted-rust-std-model
	@test -n "$(PRODUCTION_APPLICATION_CRATE)" || { echo 'Set PRODUCTION_APPLICATION_CRATE to the production m-bus-application-layer directory'; exit 1; }
	set -e; scratch=$$(mktemp -d "$(PROOF_DIR)/ell-ii-dispatch.XXXXXX"); trap 'rm -rf "$$scratch"' EXIT; \
		product=$$(git -C "$(PRODUCTION_APPLICATION_CRATE)" rev-parse --show-toplevel); \
		git -C "$$product" archive --output="$$scratch/product.tar" HEAD; \
		tar -xf "$$scratch/product.tar" -C "$$scratch"; \
		python3 application/outline_production_application.py "$$scratch/crates/m-bus-application-layer/src/lib.rs"; \
		cd "$$scratch/crates/m-bus-application-layer"; \
		$(CHARON) --start-from crate::parse_application_layer --start-from crate::parse_application_layer_strict_afl \
			--include 'crate::extended_link_layer::*' --include 'core::option::_::eq' \
			--opaque 'crate::_::parse_authenticated' --opaque 'crate::_::proof_dispatch_select' \
			--opaque 'crate::_::proof_dispatch_long' --opaque 'crate::_::proof_dispatch_fixed' \
			--opaque 'crate::_::proof_dispatch_short' --opaque 'crate::_::proof_dispatch_message' \
			--opaque 'crate::_::proof_dispatch_nested_ell' --opaque 'crate::application_message::*' \
			--include crate::application_message::ApplicationMessage --include crate::application_message::TransportHeader \
			--include crate::application_message::ApplicationProtocol --opaque 'crate::extended_link_layer::_::is_encrypted' \
			--include m_bus_core::ApplicationLayerError \
			--dest-file "$(PROOF_DIR)/production_ell_ii_dispatch.llbc" -- --lib --locked --no-default-features
	$(EXTRACT) -filter-trait-methods "$(PROOF_DIR)/production_ell_ii_dispatch.llbc"
	python3 application/model_application_slice_first.py "$(PROOF_DIR)/ProductionEllIiDispatch.lean"
	$(CHECK) -Dlinter.style.nameCheck=false -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/ProductionEllIiDispatch.olean" "$(PROOF_DIR)/ProductionEllIiDispatch.lean"
	sed 's/^import ProductionApplicationEntry$$/import ProductionEllIiDispatch/' \
		application/ProductionApplicationEntryProof.lean > "$(PROOF_DIR)/ProductionEllIiEntryProof.lean"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/ProductionEllIiEntryProof.olean" "$(PROOF_DIR)/ProductionEllIiEntryProof.lean"
	sed 's/^import ProductionApplicationEntryProof$$/import ProductionEllIiEntryProof/' \
		application/ProductionPublicDispatchProof.lean > "$(PROOF_DIR)/ProductionEllIiPublicProof.lean"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/ProductionEllIiPublicProof.olean" "$(PROOF_DIR)/ProductionEllIiPublicProof.lean"
	sed 's/^import ApplicationEntry$$/import ProductionEllIiDispatch/' \
		application/ExtendedLinkProof.lean > "$(PROOF_DIR)/ProductionEllIiHeaderProof.lean"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/ProductionEllIiHeaderProof.olean" "$(PROOF_DIR)/ProductionEllIiHeaderProof.lean"
	$(CHECK) -R application -o "$(PROOF_DIR)/ProductionEllIiInnerProof.olean" application/ProductionEllIiInnerProof.lean

.PHONY: production-mode13-record
production-mode13-record: wire-bytes
	@test -n "$(PRODUCTION_APPLICATION_CRATE)" || { echo 'Set PRODUCTION_APPLICATION_CRATE to the production m-bus-application-layer directory'; exit 1; }
	@set -e; source=$$(mktemp -d "$(PROOF_DIR)/mode13-record-source.XXXXXX"); \
		product=$$(git -C "$(PRODUCTION_APPLICATION_CRATE)" rev-parse --show-toplevel); \
		git -C "$$product" archive --output="$$source/product.tar" HEAD; \
		tar -xf "$$source/product.tar" -C "$$source"; \
		python3 core/project_mode13_record_header.py "$$source/crates/m-bus-core/src/decryption/mode13.rs"; \
		cd "$$source/crates/m-bus-core"; \
		$(CHARON) --start-from crate::decryption::mode13::parse_record \
			--dest-file "$(PROOF_DIR)/production_tls_record.llbc" -- \
			--lib --locked --no-default-features --features decryption-mode-13
	$(EXTRACT) "$(PROOF_DIR)/production_tls_record.llbc"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/ProductionTlsRecord.olean" "$(PROOF_DIR)/ProductionTlsRecord.lean"
	$(CHECK) -R core core/ProductionTlsRecordProof.lean

ifeq ($(PRODUCTION_MODE13_CHAIN),1)
MODE13_ACCESS_PROJECT = for step in decrypt wipe record_cipher; do \
    python3 "core/project_mode13_$$step.py" "$$source/crates/m-bus-core/src/decryption/mode13.rs"; \
    done; python3 core/outline_mode13_gcm.py "$$source/crates/m-bus-core/src/decryption/mode13.rs";
MODE13_ACCESS_FORWARD = --with-decryption
MODE13_ACCESS_CIPHER = --start-from 'crate::proof_mode13_decrypt' --opaque 'm_bus_core::decryption::mode13::proof_open_aes_gcm'
else
MODE13_ACCESS_CIPHER = --opaque 'm_bus_core::decryption::mode13::_::decrypt_into' --opaque m_bus_core::decryption::mode13::decrypt_record
endif

.PHONY: production-mode13-access
production-mode13-access: wire-bytes
	@test -n "$(PRODUCTION_APPLICATION_CRATE)" || { echo 'Set PRODUCTION_APPLICATION_CRATE to the production m-bus-application-layer directory'; exit 1; }
	@set -e; source=$$(mktemp -d "$(PROOF_DIR)/mode13-access-source.XXXXXX"); \
		product=$$(git -C "$(PRODUCTION_APPLICATION_CRATE)" rev-parse --show-toplevel); \
		git -C "$$product" archive --output="$$source/product.tar" HEAD; \
		tar -xf "$$source/product.tar" -C "$$source"; \
		python3 core/project_mode13_record_header.py "$$source/crates/m-bus-core/src/decryption/mode13.rs"; \
		python3 core/project_mode13_validation.py "$$source/crates/m-bus-core/src/decryption/mode13.rs"; \
		python3 application/project_mode13_access.py "$$source/crates/m-bus-application-layer/src/lib.rs" $(MODE13_ACCESS_FORWARD); \
		$(MODE13_ACCESS_PROJECT) \
		cd "$$source/crates/m-bus-application-layer"; \
		$(CHARON) --start-from crate::UserDataBlock::mode13_payload \
			--start-from 'crate::application_message::TransportHeader::short_header' \
			--include 'm_bus_core::decryption::mode13::*' \
			--include m_bus_core::ConfigurationField --include m_bus_core::SecurityMode \
			$(MODE13_ACCESS_CIPHER) \
			--include 'm_bus_core::_::security_mode' --include 'm_bus_core::_::from_bits' \
			--include 'm_bus_core::_::eq' --include 'm_bus_core::_::raw' \
			--include 'm_bus_core::_::mode_specific_lower' \
			--include 'core::option::_::map' --include 'core::option::_::branch' \
			--dest-file "$(PROOF_DIR)/production_mode13_access.llbc" -- \
			--lib --locked --no-default-features --features decryption-mode-13 $(if $(filter 1,$(PRODUCTION_MODE13_GEN5)),--features oms-gen5)
	$(EXTRACT) -filter-trait-methods "$(PROOF_DIR)/production_mode13_access.llbc"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/ProductionMode13Access.olean" "$(PROOF_DIR)/ProductionMode13Access.lean"
	sed -e 's/^import ProductionTlsRecord$$/import ProductionMode13Access/' \
		-e 's/WP m_bus_core.decryption.mode13/WP m_bus_application_layer m_bus_application_layer.m_bus_core.decryption.mode13/' \
		core/ProductionTlsRecordProof.lean > "$(PROOF_DIR)/Mode13RecordOnAccess.lean"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/Mode13RecordOnAccess.olean" "$(PROOF_DIR)/Mode13RecordOnAccess.lean"
	$(CHECK) -R application -o "$(PROOF_DIR)/ProductionMode13RecordsProof.olean" application/ProductionMode13RecordsProof.lean
ifeq ($(PRODUCTION_MODE13_CHAIN),1)
	$(CHECK) -R application -o "$(PROOF_DIR)/ProductionMode13AccessProof.olean" application/ProductionMode13AccessProof.lean
	set -e; for phase in ProductionTlsPreflightProof ProductionTlsRecordCipherProof TlsPrimitiveProof ProductionTlsDecryptCompositionProof; do \
	    sed -e 's/^import PreflightRecords$$/import Mode13RecordOnAccess/' \
	        -e 's/^import ProductionTlsEffect$$/import ProductionMode13Access/' \
	        -e 's/Result WP m_bus_core.decryption.mode13/Result WP m_bus_application_layer m_bus_application_layer.m_bus_core.decryption.mode13/' \
	        -e 's/Result m_bus_core.decryption.mode13/Result m_bus_application_layer m_bus_application_layer.m_bus_core.decryption.mode13/' \
	        "core/$$phase.lean" > "$(PROOF_DIR)/$$phase.lean"; \
	    $(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/$$phase.olean" "$(PROOF_DIR)/$$phase.lean"; \
	done
	$(CHECK) -R application application/ProductionMode13PublicChainProof.lean
else
	$(CHECK) -R application application/ProductionMode13AccessProof.lean
endif

.PHONY: production-decryption-dispatch
production-decryption-dispatch: tools
	@test -n "$(PRODUCTION_APPLICATION_CRATE)" || { echo 'Set PRODUCTION_APPLICATION_CRATE to the production m-bus-application-layer directory'; exit 1; }
	@set -e; source=$$(mktemp -d "$(PROOF_DIR)/decrypt-source.XXXXXX"); \
		product=$$(git -C "$(PRODUCTION_APPLICATION_CRATE)" rev-parse --show-toplevel); \
		git -C "$$product" archive --output="$$source/product.tar" HEAD; \
		tar -xf "$$source/product.tar" -C "$$source"; \
		python3 core/project_decryption_result.py "$$source/crates/m-bus-core/src/decryption.rs"; \
		python3 core/project_aes_cbc_worker.py "$$source/crates/m-bus-core/src/decryption.rs"; \
		python3 core/outline_manufacturer_id.py "$$source/crates/m-bus-core/src/lib.rs"; \
		cd "$$source/crates/m-bus-core"; \
		$(CHARON) --start-from 'crate::decryption::EncryptedPayload::decrypt_into' \
			--opaque 'crate::proof_char_to_u16' \
			--opaque 'crate::decryption::proof_aes_cbc_blocks' \
			--dest-file "$(PROOF_DIR)/production_decrypt.llbc" -- \
			--lib --locked --no-default-features --features decryption-api,decryption-mode-5,decryption-mode-7
	$(EXTRACT) -filter-trait-methods "$(PROOF_DIR)/production_decrypt.llbc"
	python3 core/model_char_cast.py "$(PROOF_DIR)/ProductionDecrypt.lean"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/ProductionDecrypt.olean" "$(PROOF_DIR)/ProductionDecrypt.lean"
	$(CHECK) -R core -o "$(PROOF_DIR)/ProductionDecryptProof.olean" core/ProductionDecryptProof.lean
	sed 's/^import Mode5Iv$$/import ProductionDecrypt/' core/DecimalBcdProof.lean > "$(PROOF_DIR)/ProductionMode5Bcd.lean"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/ProductionMode5Bcd.olean" "$(PROOF_DIR)/ProductionMode5Bcd.lean"
	sed 's/^import Mode5Iv$$/import ProductionDecrypt/' core/Mode5IvAssemblyProof.lean > "$(PROOF_DIR)/ProductionMode5IvAssembly.lean"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/ProductionMode5IvAssembly.olean" "$(PROOF_DIR)/ProductionMode5IvAssembly.lean"
	sed 's/^import ProductionMode7$$/import ProductionDecrypt/' core/AesCbcWorkerProof.lean > "$(PROOF_DIR)/ProductionCbcWorker.lean"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/ProductionCbcWorker.olean" "$(PROOF_DIR)/ProductionCbcWorker.lean"
	$(CHECK) -R core core/ProductionMode5DecryptProof.lean

.PHONY: production-mode13-decryption-key
production-mode13-decryption-key: tools
	@test -n "$(PRODUCTION_APPLICATION_CRATE)" || { echo 'Set PRODUCTION_APPLICATION_CRATE to the production m-bus-application-layer directory'; exit 1; }
	@set -e; source=$$(mktemp -d "$(PROOF_DIR)/tls-decrypt-source.XXXXXX"); \
		product=$$(git -C "$(PRODUCTION_APPLICATION_CRATE)" rev-parse --show-toplevel); \
		git -C "$$product" archive --output="$$source/product.tar" HEAD; \
		tar -xf "$$source/product.tar" -C "$$source"; \
		python3 core/outline_mode13_decrypt_after_key.py "$$source/crates/m-bus-core/src/decryption/mode13.rs"; \
		cd "$$source/crates/m-bus-core"; \
		$(CHARON) --start-from 'crate::decryption::mode13::Mode13Payload::decrypt_into' \
			--opaque 'crate::decryption::mode13::_::proof_decrypt_after_key' \
			--dest-file "$(PROOF_DIR)/production_tls_decrypt.llbc" -- \
			--lib --locked --no-default-features --features decryption-mode-13
	$(EXTRACT) -filter-trait-methods "$(PROOF_DIR)/production_tls_decrypt.llbc"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/ProductionTlsDecrypt.olean" "$(PROOF_DIR)/ProductionTlsDecrypt.lean"
	$(CHECK) -R core core/ProductionTlsDecryptProof.lean

.PHONY: production-mode13-decryption-preflight
production-mode13-decryption-preflight: wire-bytes
	@test -n "$(PRODUCTION_APPLICATION_CRATE)" || { echo 'Set PRODUCTION_APPLICATION_CRATE to the production m-bus-application-layer directory'; exit 1; }
	@set -e; source=$$(mktemp -d "$(PROOF_DIR)/tls-preflight-source.XXXXXX"); \
		product=$$(git -C "$(PRODUCTION_APPLICATION_CRATE)" rev-parse --show-toplevel); \
		git -C "$$product" archive --output="$$source/product.tar" HEAD; \
		tar -xf "$$source/product.tar" -C "$$source"; \
		python3 core/project_mode13_record_header.py "$$source/crates/m-bus-core/src/decryption/mode13.rs"; \
		python3 core/project_mode13_decrypt.py "$$source/crates/m-bus-core/src/decryption/mode13.rs"; \
		python3 core/project_mode13_wipe.py "$$source/crates/m-bus-core/src/decryption/mode13.rs"; \
		python3 core/project_mode13_record_cipher.py "$$source/crates/m-bus-core/src/decryption/mode13.rs"; \
		python3 core/outline_mode13_gcm.py "$$source/crates/m-bus-core/src/decryption/mode13.rs"; \
		cd "$$source/crates/m-bus-core"; \
		$(CHARON) --start-from 'crate::decryption::mode13::Mode13Payload::decrypt_into' \
			--opaque 'crate::decryption::mode13::proof_open_aes_gcm' \
			--dest-file "$(PROOF_DIR)/production_tls_effect.llbc" -- \
			--lib --locked --no-default-features --features decryption-mode-13
	$(EXTRACT) -filter-trait-methods "$(PROOF_DIR)/production_tls_effect.llbc"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/ProductionTlsEffect.olean" "$(PROOF_DIR)/ProductionTlsEffect.lean"
	sed 's/^import ProductionTlsRecord$$/import ProductionTlsEffect/' core/ProductionTlsRecordProof.lean > "$(PROOF_DIR)/PreflightRecords.lean"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/PreflightRecords.olean" "$(PROOF_DIR)/PreflightRecords.lean"
	$(CHECK) -R core -o "$(PROOF_DIR)/ProductionTlsPreflightProof.olean" core/ProductionTlsPreflightProof.lean
	$(CHECK) -R core -o "$(PROOF_DIR)/ProductionTlsRecordCipherProof.olean" core/ProductionTlsRecordCipherProof.lean
	$(CHECK) -R core -o "$(PROOF_DIR)/TlsPrimitiveProof.olean" core/TlsPrimitiveProof.lean
	$(CHECK) -R core core/ProductionTlsDecryptCompositionProof.lean

.PHONY: production-transport-decryption
production-transport-decryption: tools
	@test -n "$(PRODUCTION_APPLICATION_CRATE)" || { echo 'Set PRODUCTION_APPLICATION_CRATE to the production m-bus-application-layer directory'; exit 1; }
	@set -e; source=$$(mktemp -d "$(PROOF_DIR)/tpl-decrypt-source.XXXXXX"); \
		product=$$(git -C "$(PRODUCTION_APPLICATION_CRATE)" rev-parse --show-toplevel); \
		git -C "$$product" archive --output="$$source/product.tar" HEAD; \
		tar -xf "$$source/product.tar" -C "$$source"; \
		python3 application/project_tpl_decrypt.py "$$source/crates/m-bus-application-layer/src/lib.rs"; \
		python3 application/project_short_tpl_decrypt.py "$$source/crates/m-bus-application-layer/src/lib.rs"; \
		python3 core/project_decryption_result.py "$$source/crates/m-bus-core/src/decryption.rs"; \
		python3 core/project_production_afl.py "$$source/crates/m-bus-core/src/authentication.rs"; \
		cd "$$source/crates/m-bus-application-layer"; \
		$(CHARON) --start-from 'crate::UserDataBlock::decrypt_variable_data' \
			--start-from 'crate::UserDataBlock::decrypt_variable_data_with_context' \
			--include 'm_bus_core::authentication::*' \
			--opaque 'm_bus_core::decryption::mode7::_::decrypt_into' \
			--opaque 'm_bus_core::decryption::mode10::_::decrypt_into' \
			--include 'm_bus_core::decryption::_::decrypt_into' --include 'm_bus_core::decryption::_::new' \
			--opaque 'm_bus_core::decryption::_::_derive_iv' --opaque 'm_bus_core::decryption::decrypt_aes_cbc_into' \
			--include 'crate::_::is_encrypted' --include 'm_bus_core::_::is_encrypted' \
			--include 'm_bus_core::_::security_mode' --include 'm_bus_core::_::from_bits' \
			--include 'm_bus_core::_::mode_specific_lower' --include 'm_bus_core::_::eq' --include m_bus_core::ConfigurationField \
			--dest-file "$(PROOF_DIR)/production_short_tpl_decrypt.llbc" -- \
			--lib --locked --no-default-features --features decryption-api,decryption-mode-5,decryption-mode-7,decryption-mode-10
	$(EXTRACT) -filter-trait-methods "$(PROOF_DIR)/production_short_tpl_decrypt.llbc"
	@test "$$(grep -Fc '← _.StatusField.bits' "$(PROOF_DIR)/ProductionShortTplDecrypt.lean")" = 1
	sed 's/← _.StatusField.bits/← m_bus_application_layer._.StatusField.bits/' "$(PROOF_DIR)/ProductionShortTplDecrypt.lean" > "$(PROOF_DIR)/ProductionShortTplDecrypt.qualified"
	mv "$(PROOF_DIR)/ProductionShortTplDecrypt.qualified" "$(PROOF_DIR)/ProductionShortTplDecrypt.lean"
	$(CHECK) -Dlinter.style.nameCheck=false -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/ProductionShortTplDecrypt.olean" "$(PROOF_DIR)/ProductionShortTplDecrypt.lean"
	sed 's/^import ProductionTplDecrypt$$/import ProductionShortTplDecrypt/' application/ProductionTplDecryptProof.lean > "$(PROOF_DIR)/ProductionTplDecryptProof.lean"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/ProductionTplDecryptProof.olean" "$(PROOF_DIR)/ProductionTplDecryptProof.lean"
	sed -e 's/^import ProductionDecrypt$$/import ProductionShortTplDecrypt/' \
		-e 's/Result m_bus_core m_bus_core.decryption/Result m_bus_application_layer m_bus_core m_bus_core.decryption/' \
		core/ProductionDecryptProof.lean > "$(PROOF_DIR)/ShortTplGenericProof.lean"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/ShortTplGenericProof.olean" "$(PROOF_DIR)/ShortTplGenericProof.lean"
	python3 core/reuse_production_afl_proofs.py core/AflControlsProof.lean core/AflHeaderProof.lean "$(PROOF_DIR)"
	sed 's/^import ProductionAuthEntry$$/import ProductionShortTplDecrypt/' "$(PROOF_DIR)/ProductionAflControlsProof.lean" > "$(PROOF_DIR)/ShortTplAflControls.lean"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/ShortTplAflControls.olean" "$(PROOF_DIR)/ShortTplAflControls.lean"
	awk '/^def requireNoMessageLength/{exit} {print}' "$(PROOF_DIR)/ProductionAflHeaderProof.lean" | \
		sed -e 's/^import ProductionAuthEntry$$/import ProductionShortTplDecrypt/' \
			-e 's/^import ProductionAflControlsProof$$/import ShortTplAflControls/' > "$(PROOF_DIR)/ShortTplCompatibleAfl.lean"
	printf '#print axioms parse_correct\n\nend AflHeaderProof\n' >> "$(PROOF_DIR)/ShortTplCompatibleAfl.lean"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/ShortTplCompatibleAfl.olean" "$(PROOF_DIR)/ShortTplCompatibleAfl.lean"
	$(CHECK) -R application -o "$(PROOF_DIR)/ShortTplDispatcherProof.olean" application/ShortTplDispatcherProof.lean
	$(CHECK) -R application -o "$(PROOF_DIR)/ShortTplMode5Proof.olean" application/ShortTplMode5Proof.lean
	$(CHECK) -R application application/ShortTplCompositionProof.lean

ifeq ($(PRODUCTION_SENSOR_OMS),1)
PRODUCTION_SENSOR_FEATURES = --features oms-gen5
PRODUCTION_SENSOR_ROWS = ProductionOmsSensorRowsProof
else
PRODUCTION_SENSOR_FEATURES =
PRODUCTION_SENSOR_ROWS = ProductionLegacySensorRowsProof
endif

.PHONY: production-sensor-table
production-sensor-table: tools
	@test -n "$(PRODUCTION_APPLICATION_CRATE)" || { echo 'Set PRODUCTION_APPLICATION_CRATE to the production m-bus-application-layer directory'; exit 1; }
	set -e; scratch=$$(mktemp -d "$(PROOF_DIR)/sensor-table.XXXXXX"); trap 'rm -rf "$$scratch"' EXIT; \
		product=$$(git -C "$(PRODUCTION_APPLICATION_CRATE)" rev-parse --show-toplevel); \
		git -C "$$product" archive --output="$$scratch/product.tar" HEAD; \
		tar -xf "$$scratch/product.tar" -C "$$scratch"; \
		source="$$scratch/crates/m-bus-application-layer/src/value_information.rs"; \
		python3 application/project_vif_extension_heads.py --sensor-table-check "$$source"; \
		python3 application/project_primary_vif.py "$$source"; \
		python3 application/project_vif_extension_heads.py "$$source"; \
		python3 application/project_vif_head_rows.py "$$source"; \
		cd "$$scratch/crates/m-bus-application-layer"; $(CHARON) \
			--start-from crate::value_information::proof_main_head \
			--start-from crate::value_information::orthogonal_chain \
			--include 'core::option::_::map' --include 'core::option::_::is_some_and' \
			--include 'core::option::_::unwrap_or' --include 'core::option::_::copied' \
			--include 'core::convert::num::{core::convert::From<isize, u8>}::from' \
			--dest-file "$(PROOF_DIR)/SensorTable.llbc" -- --lib --locked --no-default-features \
				$(PRODUCTION_SENSOR_FEATURES) $(RECORD_FEATURES)
	$(EXTRACT) -filter-trait-methods "$(PROOF_DIR)/SensorTable.llbc"
	sed -E 's/^(def value_information[.](nested_main_vife_info|orthogonal_chain)[.]closure := )Unit$$/\1_root_.Unit/' \
		"$(PROOF_DIR)/SensorTable.lean" > "$(PROOF_DIR)/SensorTable.tmp"
	mv "$(PROOF_DIR)/SensorTable.tmp" "$(PROOF_DIR)/SensorTable.lean"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/SensorTable.olean" "$(PROOF_DIR)/SensorTable.lean"
	$(CHECK) -R application -o "$(PROOF_DIR)/ProductionSensorTableProof.olean" application/ProductionSensorTableProof.lean
	$(CHECK) -R application -o "$(PROOF_DIR)/$(PRODUCTION_SENSOR_ROWS).olean" application/$(PRODUCTION_SENSOR_ROWS).lean
	sed 's/^import ProductionPrimaryVif$$/import SensorTable/' application/ProductionVifRowInfo.lean > "$(PROOF_DIR)/RowInfoOnWire.lean"
	$(call CHECK_FORMAT_MODULE,SensorTable,RowInfoOnWire)
	$(CHECK) -R application -o "$(PROOF_DIR)/ProductionMainVifCatalogProof.olean" application/ProductionMainVifCatalogProof.lean
	$(call CHECK_MAIN_CATALOG_PROFILE,SensorTable,$(PRODUCTION_SENSOR_ROWS),$(filter 1,$(PRODUCTION_SENSOR_OMS)))
	$(CHECK) -R application application/ProductionMainTimingRowsProof.lean

.PHONY: production-mode7-preflight
production-mode7-preflight: tools
	@test -n "$(PRODUCTION_APPLICATION_CRATE)" || { echo 'Set PRODUCTION_APPLICATION_CRATE to the production m-bus-application-layer directory'; exit 1; }
	@set -e; source=$$(mktemp -d "$(PROOF_DIR)/mode7-preflight-source.XXXXXX"); \
		product=$$(git -C "$(PRODUCTION_APPLICATION_CRATE)" rev-parse --show-toplevel); \
		git -C "$$product" archive --output="$$source/product.tar" HEAD; \
		tar -xf "$$source/product.tar" -C "$$source"; \
		python3 core/project_mode7_preflight.py "$$source/crates/m-bus-core/src/decryption/mode7.rs"; \
		python3 core/project_mode7_completion.py "$$source/crates/m-bus-core/src/decryption/mode7.rs"; \
		python3 core/project_afl_crypto.py "$$source/crates/m-bus-core/src/decryption/afl.rs"; \
		python3 core/project_aes_cbc_worker.py "$$source/crates/m-bus-core/src/decryption.rs"; \
		cd "$$source/crates/m-bus-core"; \
		$(CHARON) --start-from 'crate::decryption::mode7::Mode7Payload::decrypt_into' \
			--opaque 'crate::decryption::afl::proof_aes_cmac_verify' \
			--opaque 'crate::decryption::afl::proof_aes_cmac_derive' --opaque 'crate::decryption::proof_aes_cbc_blocks' \
			--include 'crate::_::security_mode' --include 'crate::_::from_bits' --include 'crate::_::eq' --include 'crate::_::raw' \
			--dest-file "$(PROOF_DIR)/production_mode7.llbc" -- \
			--lib --locked --no-default-features --features decryption-mode-7
	$(EXTRACT) -filter-trait-methods "$(PROOF_DIR)/production_mode7.llbc"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/ProductionMode7.olean" "$(PROOF_DIR)/ProductionMode7.lean"
	sed -e 's/^import Mode7Length$$/import ProductionMode7/' \
		-e 's/mode7.encrypted_length/mode7.proof_encrypted_length/g' core/Mode7LengthProof.lean > "$(PROOF_DIR)/Mode7LiveWidth.lean"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/Mode7LiveWidth.olean" "$(PROOF_DIR)/Mode7LiveWidth.lean"
	$(CHECK) -R core -o "$(PROOF_DIR)/Mode7Suffix.olean" core/Mode7Suffix.lean
	$(CHECK) -R core -o "$(PROOF_DIR)/Mode7PreflightProof.olean" core/Mode7PreflightProof.lean
	$(CHECK) -R core -o "$(PROOF_DIR)/Mode7WorkerProof.olean" core/Mode7WorkerProof.lean
	$(CHECK) -R core -o "$(PROOF_DIR)/Mode7CompositionProof.olean" core/Mode7CompositionProof.lean
	$(CHECK) -R core -o "$(PROOF_DIR)/Mode7CompletionBytesProof.olean" core/Mode7CompletionBytesProof.lean
	$(CHECK) -R core -o "$(PROOF_DIR)/Mode7PlainProof.olean" core/Mode7PlainProof.lean
	$(CHECK) -R core core/Mode7CompactionProof.lean
	$(CHECK) -R core -o "$(PROOF_DIR)/Mode7CipherRouteProof.olean" core/Mode7CipherRouteProof.lean
	$(CHECK) -R core -o "$(PROOF_DIR)/Mode7EncryptedCompositionProof.olean" core/Mode7EncryptedCompositionProof.lean
	sed 's/^import Mode5Iv$$/import ProductionMode7/' core/DecimalBcdProof.lean > "$(PROOF_DIR)/Mode7Bcd.lean"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/Mode7Bcd.olean" "$(PROOF_DIR)/Mode7Bcd.lean"
	$(CHECK) -R core -o "$(PROOF_DIR)/Mode7AflCryptoProof.olean" core/Mode7AflCryptoProof.lean
	$(CHECK) -R core -o "$(PROOF_DIR)/AesCbcWorkerProof.olean" core/AesCbcWorkerProof.lean
	$(CHECK) -R core core/Mode7CbcCompositionProof.lean

.PHONY: production-mode10-preflight
production-mode10-preflight: tools
	@test -n "$(PRODUCTION_APPLICATION_CRATE)" || { echo 'Set PRODUCTION_APPLICATION_CRATE to the production m-bus-application-layer directory'; exit 1; }
	@set -e; source=$$(mktemp -d "$(PROOF_DIR)/mode10-preflight-source.XXXXXX"); \
		product=$$(git -C "$(PRODUCTION_APPLICATION_CRATE)" rev-parse --show-toplevel); \
		git -C "$$product" archive --output="$$source/product.tar" HEAD; \
		tar -xf "$$source/product.tar" -C "$$source"; \
		python3 core/project_mode10_preflight.py "$$source/crates/m-bus-core/src/decryption/mode10.rs"; \
		python3 core/project_mode10_output.py "$$source/crates/m-bus-core/src/decryption/mode10.rs"; \
		python3 core/project_mode10_setup.py "$$source/crates/m-bus-core/src/decryption/mode10.rs"; \
		python3 core/outline_manufacturer_id.py "$$source/crates/m-bus-core/src/lib.rs"; \
		cd "$$source/crates/m-bus-core"; \
		$(CHARON) --start-from 'crate::decryption::mode10::Mode10Payload::decrypt_into' \
			--opaque 'crate::proof_char_to_u16' --opaque 'crate::decryption::mode10::proof_cmac' \
			--opaque 'crate::decryption::mode10::proof_aes_ccm_open' \
			--include 'crate::_::security_mode' --include 'crate::_::from_bits' --include 'crate::_::eq' \
			--include 'crate::_::raw' --include 'crate::_::mode_specific_lower' \
			--dest-file "$(PROOF_DIR)/production_mode10_worker.llbc" -- \
			--lib --locked --no-default-features --features decryption-mode-10
	$(EXTRACT) -filter-trait-methods "$(PROOF_DIR)/production_mode10_worker.llbc"
	python3 core/model_char_cast.py "$(PROOF_DIR)/ProductionMode10Worker.lean"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/ProductionMode10Worker.olean" "$(PROOF_DIR)/ProductionMode10Worker.lean"
	sed 's/^import Mode5Iv$$/import ProductionMode10Worker/' core/DecimalBcdProof.lean > "$(PROOF_DIR)/Mode10Bcd.lean"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/Mode10Bcd.olean" "$(PROOF_DIR)/Mode10Bcd.lean"
	$(CHECK) -R core -o "$(PROOF_DIR)/Mode10PreflightProof.olean" core/Mode10PreflightProof.lean
	$(CHECK) -R core -o "$(PROOF_DIR)/Mode10WorkerProof.olean" core/Mode10WorkerProof.lean
	$(CHECK) -R core -o "$(PROOF_DIR)/Mode10OutputProof.olean" core/Mode10OutputProof.lean
	$(CHECK) -R core core/Mode10SetupProof.lean

.PHONY: production-field-encoding
production-field-encoding: tools
	@test -n "$(PRODUCTION_APPLICATION_CRATE)" || { echo 'Set PRODUCTION_APPLICATION_CRATE to the production m-bus-application-layer directory'; exit 1; }
	set -e; scratch=$$(mktemp -d "$(PROOF_DIR)/field-encoding.XXXXXX"); trap 'rm -rf "$$scratch"' EXIT; \
		product=$$(git -C "$(PRODUCTION_APPLICATION_CRATE)" rev-parse --show-toplevel); \
		git -C "$$product" archive --output="$$scratch/source.tar" HEAD; \
		tar -xf "$$scratch/source.tar" -C "$$scratch"; \
		python3 application/production-field/outline.py "$$scratch/crates/m-bus-application-layer/src/data_information.rs"; \
		cd "$$scratch/crates/m-bus-application-layer"; \
		$(CHARON) --start-from 'crate::data_information::_::parse_with_encoding' \
			--start-from 'crate::data_information::_::new' \
			--opaque 'crate::data_information::_::parse_with_order' \
			--opaque crate::data_information::read_unsigned_integer \
			--opaque crate::data_information::proof_unsigned_integer_float \
			--include m_bus_core::ConfigurationField \
			--dest-file "$(PROOF_DIR)/field_encoding.llbc" -- --lib --locked $(RECORD_FEATURES)
	$(EXTRACT) -filter-trait-methods "$(PROOF_DIR)/field_encoding.llbc"
	awk '{print} $$0 == "namespace m_bus_application_layer" {print "abbrev F64 := Float"; n++} END {if (n != 1) exit 1}' \
		"$(PROOF_DIR)/FieldEncoding.lean" > "$(PROOF_DIR)/FieldEncoding.tmp"
	mv "$(PROOF_DIR)/FieldEncoding.tmp" "$(PROOF_DIR)/FieldEncoding.lean"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/FieldEncoding.olean" "$(PROOF_DIR)/FieldEncoding.lean"
	$(CHECK) -R application application/ProductionFieldEncodingProof.lean

.PHONY: production-vif-observers
production-vif-observers: trusted-rust-std-model
	@test -n "$(PRODUCTION_APPLICATION_CRATE)" || { echo 'Set PRODUCTION_APPLICATION_CRATE to the production m-bus-application-layer directory'; exit 1; }
	set -e; scratch=$$(mktemp -d "$(PROOF_DIR)/vif-observers.XXXXXX"); trap 'rm -rf "$$scratch"' EXIT; \
		product=$$(git -C "$(PRODUCTION_APPLICATION_CRATE)" rev-parse --show-toplevel); \
		git -C "$$product" archive --output="$$scratch/source.tar" HEAD; \
		tar -xf "$$scratch/source.tar" -C "$$scratch"; \
		src="$$scratch/crates/m-bus-application-layer/src"; \
		rust_source=$$("$(AENEAS_HOME)/charon" toolchain-path)/lib/rustlib/src/rust/library/core/src; \
		python3 application/project_vife_rows.py "$$src/value_information.rs"; \
		python3 application/project_label_iterator.py "$$src/value_information.rs"; \
		python3 application/project_record_split.py source "$$src" "$$rust_source"; \
		$(if $(filter 1,$(PARSER_COVERAGE)),cmp "$$scratch/source.tar" "$(PROOF_DIR)/../original.tar";) \
		$(call COVERAGE_SOURCE,$$scratch) \
		cd "$$src/.."; \
		$(CHARON) --start-from '{impl core::iter::traits::iterator::Iterator for crate::value_information::ValueLabels}::next' \
			--start-from '{impl core::iter::traits::iterator::Iterator for crate::value_information::Units}::next' \
			--start-from 'crate::value_information::ValueInformation::labels' \
			--start-from 'crate::value_information::ValueInformation::units' \
			--include 'core::option::_::branch' --include 'core::option::_::from_residual' \
			--include 'core::slice::_::get' --include 'core::slice::index::SliceIndex::get' \
			--dest-file "$(PROOF_DIR)/vif_observers.llbc" -- --lib --locked $(PRODUCTION_SENSOR_FEATURES) $(RECORD_FEATURES)
	$(EXTRACT) -filter-trait-methods "$(PROOF_DIR)/vif_observers.llbc"
	python3 application/project_record_split.py model "$(PROOF_DIR)/VifObservers.lean"
	python3 application/model_application_slice_first.py "$(PROOF_DIR)/VifObservers.lean"
	python3 application/link_field_externals.py --assume-only "$(PROOF_DIR)/VifObservers.lean" application/TrustedProductionFieldSizeExternals.lean
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/VifObservers.olean" "$(PROOF_DIR)/VifObservers.lean"
	sed 's/^import VifeCatalog$$/import VifObservers/' application/ProductionOrthogonalVifeProof.lean > "$(PROOF_DIR)/OrthogonalOnObservers.lean"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/OrthogonalOnObservers.olean" "$(PROOF_DIR)/OrthogonalOnObservers.lean"
	$(CHECK) -R application -o "$(PROOF_DIR)/ProductionVifObserversProof.olean" application/ProductionVifObserversProof.lean

.PHONY: production-record-type-c
production-record-type-c: trusted-rust-std-model integer-wire-math
	@test -n "$(PRODUCTION_APPLICATION_CRATE)" || { echo 'Set PRODUCTION_APPLICATION_CRATE to the production m-bus-application-layer directory'; exit 1; }
	set -e; scratch=$$(mktemp -d "$(PROOF_DIR)/record-type-c.XXXXXX"); trap 'rm -rf "$$scratch"' EXIT; \
		product=$$(git -C "$(PRODUCTION_APPLICATION_CRATE)" rev-parse --show-toplevel); \
		git -C "$$product" archive --output="$$scratch/source.tar" HEAD; \
		tar -xf "$$scratch/source.tar" -C "$$scratch"; \
		src="$$scratch/crates/m-bus-application-layer/src"; \
		rust_source=$$("$(AENEAS_HOME)/charon" toolchain-path)/lib/rustlib/src/rust/library/core/src; \
		python3 application/production-field/outline.py "$$src/data_information.rs"; \
		python3 application/project_unsigned_fold.py "$$src/data_information.rs" "$$rust_source"; \
		python3 application/project_header_sizing.py "$$src"; \
		python3 application/project_record_len.py source-dife "$$src" "$$rust_source"; \
		python3 application/project_unsigned_record_selector.py "$$src/data_record.rs" "$$src/value_information.rs" "$$rust_source"; \
		cd "$$scratch/crates/m-bus-application-layer"; \
		$(CHARON) --start-from 'crate::data_record::_::proof_parse_contextual_field' \
			--start-from 'crate::data_record::_::unsigned_integer_value' \
			--include 'core::option::_::branch' --include 'core::option::_::from_residual' \
			--opaque 'crate::data_information::_::parse_with_order' \
			--opaque crate::data_information::proof_unsigned_integer_float \
			--include 'core::iter::traits::double_ended::DoubleEndedIterator::rfold' \
			--include 'core::option::_::as_ref' --include m_bus_core::ConfigurationField \
			--dest-file "$(PROOF_DIR)/production_type_c_record.llbc" -- --lib --locked $(RECORD_FEATURES)
	$(EXTRACT) -filter-trait-methods "$(PROOF_DIR)/production_type_c_record.llbc"
	$(call QUALIFY_VIF_TYPES,$(PROOF_DIR)/ProductionTypeCRecord.lean)
	awk '{print} $$0 == "namespace m_bus_application_layer" {print "abbrev F64 := Float"; n++} END {if (n != 1) exit 1}' \
		"$(PROOF_DIR)/ProductionTypeCRecord.lean" > "$(PROOF_DIR)/ProductionTypeCRecord.tmp"
	mv "$(PROOF_DIR)/ProductionTypeCRecord.tmp" "$(PROOF_DIR)/ProductionTypeCRecord.lean"
	sed 's/^public import Aeneas$$/public import TrustedRustStdModel/' "$(PROOF_DIR)/ProductionTypeCRecord.lean" > "$(PROOF_DIR)/ProductionTypeCRecord.tmp"
	mv "$(PROOF_DIR)/ProductionTypeCRecord.tmp" "$(PROOF_DIR)/ProductionTypeCRecord.lean"
	python3 application/model_application_slice_first.py "$(PROOF_DIR)/ProductionTypeCRecord.lean"
	python3 wired/model_wired_std.py "$(PROOF_DIR)/ProductionTypeCRecord.lean" "$$("$(AENEAS_HOME)/charon" toolchain-path)/lib/rustlib/src/rust/library/core/src" --slice-fold-only
	python3 application/link_field_externals.py --unsigned-float "$(PROOF_DIR)/ProductionTypeCRecord.lean" application/UnsignedFieldFloat.lean
	python3 application/link_field_externals.py --assume-only "$(PROOF_DIR)/ProductionTypeCRecord.lean" application/TrustedProductionFieldSizeExternals.lean
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/ProductionTypeCRecord.olean" "$(PROOF_DIR)/ProductionTypeCRecord.lean"
	sed 's/^import FieldEncoding$$/import ProductionTypeCRecord/' application/ProductionFieldEncodingProof.lean > "$(PROOF_DIR)/TypeCDispatchOnContext.lean"
	sed 's/^import ProductionUnsignedField$$/import ProductionTypeCRecord/' application/ProductionUnsignedIntegerProof.lean > "$(PROOF_DIR)/TypeCReaderOnContext.lean"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/TypeCDispatchOnContext.olean" "$(PROOF_DIR)/TypeCDispatchOnContext.lean"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/TypeCReaderOnContext.olean" "$(PROOF_DIR)/TypeCReaderOnContext.lean"
	$(CHECK) -R application -o "$(PROOF_DIR)/ProductionUnsignedSelectorProof.olean" application/ProductionUnsignedSelectorProof.lean
	sed 's/^import ProductionConsumption$$/import ProductionTypeCRecord/' application/ProductionRawHeaderProof.lean > "$(PROOF_DIR)/RawHeaderOnTypeC.lean"
	python3 application/project_record_len.py proof-dife "$(PROOF_DIR)/RawHeaderOnTypeC.lean"
	sed 's/^import RawHeaderOnIterator$$/import RawHeaderOnTypeC/' application/ProductionDifeLengthProof.lean > "$(PROOF_DIR)/DifeLengthOnTypeC.lean"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/RawHeaderOnTypeC.olean" "$(PROOF_DIR)/RawHeaderOnTypeC.lean"
	$(CHECK) -R "$(PROOF_DIR)" -o "$(PROOF_DIR)/DifeLengthOnTypeC.olean" "$(PROOF_DIR)/DifeLengthOnTypeC.lean"
	$(CHECK) -R application -o "$(PROOF_DIR)/ProductionUnsignedContextProof.olean" application/ProductionUnsignedContextProof.lean
	$(CHECK) -R application application/ProductionUnsignedAccessorProof.lean

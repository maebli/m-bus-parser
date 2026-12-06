# Changelog

All notable changes to this project will be documented in this file.

The format is based on [Keep a Changelog](https://keepachangelog.com/en/1.1.0/),
and this project adheres to [Semantic Versioning](https://semver.org/spec/v2.0.0.html).

## [Unreleased]

## [0.9.0] - 2026-12-06

### Added

- `FormatAFrame::new_strict` validates the declared wireless Format A length,
  the presence of the CI byte, and the CRC of each block.
- Wired and wireless parsers expose `parse_strict_afl` for stricter
  Authentication and Fragmentation Layer checks. The compatible entry points
  remain available.
- `DataRecord::unsigned_integer_value` returns exact unsigned values for
  supported fixed-width Type C records, including battery lifetime fields.
- `DeviceType::oms_type` exposes OMS device identities. Wireless parsing can
  also report detailed errors for packed identification fields.

### Fixed

- Wired long frames require the repeated start marker. Wireless frames whose
  length byte is `0xE5` are distinguished from a single-byte wired acknowledgement.
- Plaintext ELL II frames dispatch their inner CI. Encrypted transport data is
  withheld from record decoding until it can be decrypted.
- Record decoding preserves signed integer values, Mode 2 text order and Type J
  record boundaries. Data information extensions are limited to ten bytes.
- Corrected calendar fields, tariff and transmission timing, wildcard readout
  selection, per-litre unit exponents and first/last period date qualifiers.
  Gen5 sensor distance selectors now report millimetres and centimetres.
- Wireless device-type handling applies the Techem-specific interpretation only
  to Techem frames. OMS validation reports incompatible meter tags and reserved
  identities as failures.

## [0.8.0] - 2026-12-02

### Fixed

- Monthly inverse compact profiles with signed BCD differences now show the
  historical readings when the telegram includes the matching base reading.
  The ZENNER water-meter example contains 14 monthly readings.
- Mode 5 payloads now decrypt only the number of 16-byte blocks given in bits
  4 to 7 of the configuration field. The rest of the payload is plaintext and
  is passed through unchanged. Before, every full block was decrypted, so a
  plaintext tail of 16 bytes or more came out as garbage (OMS Vol. 2 Annex N,
  N.6.3 shows such a partially encrypted frame). A block count of 15 means the
  whole payload is encrypted, and a larger count than the payload holds is
  rejected.
- Mode 5 frames with a block count of 0 carry no encrypted data and now decode
  without a key. Before, they were reported as `key_missing` with no records.

## [0.5.2] - 2026-09-23

### Changed

- Decoding data records needs less stack and time. On a Cortex-M4, peak stack
  across the 73 wired frames drops from 1976 to 944 bytes (libmbus: 1176),
  while native decoding drops from about 739 to 469 ns/frame (libmbus: 2035).
  Records are built in place, processed data information is updated in place,
  common VIFs skip the orthogonal scan, and date/time coding uses the VIF
  directly. A record whose data field fails to decode no longer has its header
  parsed a second time.

### Fixed

- Records with the non-metric VIFE `0x3D` now use the units from EN 13757-3
  Annex C instead of the metric ones: energy and power in BTU, volume and
  volume flow in US gallons, and temperatures in °F. Before, the unit stayed
  metric and only a "non metric units" label was added, so the frame from #62
  read `99999.985 m³` instead of `99999985 [gal_us]`.

## [0.5.1] - 2026-09-20

### Fixed

- Date and date/time records now report a four-digit year. The two-digit field
  was passed through unchanged, so a type G date read `0012-01-12` instead of
  `2012-01-12`. Type F and type I fields were worse: the year bits were read
  from the minute and hour bytes instead of the day and month bytes, so the
  year was unrelated to the transmitted date. The libmbus-compatible XML output
  was already correct and is unchanged.

## [0.5.0] - 2026-09-20

### Added

- Allocation-free `FormatAFrame` / `FormatABytes` views for wireless CRC-normalized
  bytes, and a lazy `DecryptedBytes` API on core encrypted payloads.
  AES-CBC works one block at a time without a full plaintext buffer;
  existing buffer-writing APIs remain compatible.

- `DataFieldCoding::data_size`, which reports the byte length of a data field
  from the DIF alone, without decoding its contents.

### Changed

- **Breaking:** `ValueInformation<'a>` now borrows frame bytes and exposes
  `labels()` and `units()` iterators instead of public collection fields.
  `has_label()` and `first_unit()` provide common lookups. Struct literal
  construction is no longer supported. `ProcessedDataRecordHeader<'a>` now
  carries the frame lifetime as well. Debug and serialized output are unchanged.

### Removed

- The `arrayvec` dependency and `Deserialize` implementations for
  `ValueInformation` and `ProcessedDataRecordHeader`.

### Fixed

- Valid VIFE chains producing more than ten labels or units no longer panic.

- VIFEs following the `7Fh` manufacturer escape are no longer decoded against
  the standard VIFE table. Vendor bytes that happened to fall in the
  multiplicative-correction range corrupted the decimal scale exponent, so
  affected records (for example ABB B21 energy) decoded orders of magnitude
  off.

- BCD values carrying the EN 13757-3 `Fh` sign marker in their most significant
  digit now decode as negative numbers instead of being rejected as invalid
  BCD. Frames from Sensus/SLB and Landis+Gyr meters reporting a negative
  temperature difference now parse.
- A data record whose contents cannot be decoded no longer discards the rest of
  the frame. The record is still reported as an error, but the iterator steps
  over it by its declared length and continues, so the records behind it are
  recovered.

- Manufacturer fields with bit 15 set (for example `A697`, which is `ITW` plus
  the flag) now decode to their three letters instead of failing. Wireless
  telegrams from those meters were reported as `TooShort` and dropped. The flag
  itself is kept in `ManufacturerId::is_unique_globally`, and a manufacturer
  field that really is undecodable now reports the new
  `FrameError::InvalidManufacturerCode` instead of `TooShort`.

## [0.4.3] - 2026-08-11

### Changed

- Advanced the canonical output schema to version 3. Record values now contain
  one parsed `value` instead of repeating display, numeric, precision, scaling,
  component, and raw-byte representations. Record bytes live only in
  `header_hex` and `data_hex`.

### Fixed

- Restored frame, application-header, DIF/VIF, and payload colors in the web
  hex view after annotation identifiers moved to `snake_case`.

## [0.4.2] - 2026-08-10

### Changed

- Simplified canonical record units to a single `unit` string. It contains the
  standardized representation when available, without exposing a technical
  `ucum` label, and falls back to the human-readable symbol for units without a
  standard mapping. This change advances the canonical output schema to
  version 2.
- Aligned canonical frame functions, record functions, quantities, and data
  coding names with M-Bus terminology (`RSP_UD`, `Instantaneous value`,
  `Volume flow`, `6-digit BCD`) across JSON, YAML, CSV, tables, Mermaid, Python,
  and WebAssembly. Annotation identifiers now use `snake_case`, and standalone
  application-record decoding now uses the same canonical record contract.

## [0.4.1]

### Changed

- Replaced the npm-based documentation highlighter with `syntect` running
  inside the Rust WebAssembly package. JSON, YAML, CSV, and XML now use
  prefixed semantic token classes and an audited high-contrast light/dark
  palette.
- CSV renders one row per input frame, with data records represented as
  namespaced columns instead of repeating frame metadata for every record.

### Fixed

- Removed doubled source lines that introduced blank gaps in JSON, CSV, and
  XML and caused line-number gutters to end halfway through long outputs.
- Restored semantic grouping and the high-contrast eight-color data-record
  palette in Mermaid diagrams.

## [0.4.0]

### Added

- A versioned canonical output schema shared by Rust, CLI, Python, and WASM,
  with exact decimal values, source provenance, partial-decode diagnostics,
  stable error codes, and optional manufacturer enrichment.
- Typed `decode_*` and `render_*` Rust APIs, a native-object WASM decoder, a
  custom Python exception, strict hexadecimal input, and explicit render
  options.
- Responsive Unicode-aware tables that adapt between wide, compact, and
  vertical layouts without exceeding the requested terminal or container
  width.
- Self-hosted Shiki syntax highlighting for JSON, YAML, CSV, and XML in the
  WASM documentation, with light/dark high-contrast themes, line numbers,
  keyboard scrolling, forced-colors support, and automated WCAG AA checks.

### Changed

- JSON, YAML, CSV, table, Mermaid, annotated, XML, and binding outputs now use
  one product-owned contract. Retained legacy serializers are available under
  explicit legacy format names through this compatibility release.
- Wireless link frames preserve the raw C-field and expose the decoded
  function only when the value is known.

### Fixed

- XML rendering now supports clear, encrypted, short/long transport, and ELL
  wireless M-Bus frames while retaining byte-for-byte wired libmbus parity.
- Tables no longer wrap or mangle inside narrow terminals and browser output
  cards.
- Syntax tokens and line-number gutters meet the WCAG 2.2 AA 4.5:1 text
  contrast threshold in both supported themes.

## [0.3.0]

### Added

- New `xml` output format that reproduces the legacy rSCADA/libmbus
  `mbus_frame_data_xml_normalized()` output byte for byte, as a drop-in
  replacement for consumers of libmbus's normalized XML. Available through
  `serialize_mbus_data(hex, "xml", None)`, the CLI (`-t xml`), the Python
  bindings, and a "Parse to XML" button in the web app.
- Parity test (`tests/rscada_xml.rs`) diffing the `xml` output against the
  reference `.norm.xml` files in `tests/rscada`.

### Fixed

- VIF plaintext extension chains are now walked from the correct offset when
  the plaintext VIF precedes the VIFE bytes (`plaintext-before-extension`),
  so records that previously aborted with `InvalidValueInformation` now parse.
- A 6-byte data field carrying a date/time VIF (0x6D) is now decoded as a
  type I (CP48) timestamp instead of type F, matching EN 13757-3.

## [0.2.0]

Breaking changes for JSON/YAML consumers:

- Changed `summary.records[].value` from a table-style string (e.g.
  `"(2850427)e-2[m³](Volume)"`) to structured fields: `value` (number),
  `exponent`, `unit` and `quantity`, derived from the processed data record
  header. The human-readable string is still available as
  `summary.records[].display`. Table and CSV outputs are unchanged.
- Removed the top-level `manufacturer_info` key from JSON and YAML output.
  Migration: use `summary.manufacturer`, which carries `code`, `name`,
  `website` and `description`.
- Changed raw byte payloads (`frame.data` of wireless frames,
  `data_records[].raw_bytes` and manufacturer-specific record data) to
  serialize as compact uppercase hex strings instead of decimal byte arrays.
  Migration: decode the hex string instead of reading a JSON/YAML array
  (e.g. `"2F2F"` instead of `[47, 47]`). Serialize-only: parsing APIs and
  `Deserialize` implementations are unchanged.

## [0.1.4] - 2026-07-17

- Added direct application-layer parsing APIs, record accessors, and a crate-local data-record example.
- Moved full-frame application-layer coverage to the top-level crate.
- Fixed data-record iteration to report malformed records instead of silently stopping.
- Fixed mojibake in decrypted variable-length UTF-8 text while preserving ISO-8859-1 fallback decoding.

## [0.1.3] - 2026-06-11

- Added robust WASM docs hex view support for CI 0x78 frames with trailing CRC bytes.
- Improved the hex view renderer for common hex input forms, ASCII column alignment, and record field coloring.
- Added per-field copy buttons for the interactive hex view.

## [0.1.2] - 2026-06-09

- Added support for CI 0x78 frames without a transport layer header.
- Improved WASM docs hex view alignment and ASCII column spacing.
- Deduplicated byte hover labels in the WASM docs hex view.
- Updated RustCrypto and serde XML dependencies.

## [0.1.1] - 2026-05-14

- Added byte-level frame annotations and interactive hex view support for the WASM site.
- Added and corrected VIF/VIFE labels, units, extension handling, and special-function parsing.
- Improved LVAR text decoding with ISO/IEC 8859-1 handling.
- Added package metadata and versioned path dependencies for crate publishing.

## [0.1.0]

- wmbus parsing capabilities
- preperation for decryption
- breaking changes to API for using the lib
- refacatoring things into core to be shared by wireless and wired parsing parts

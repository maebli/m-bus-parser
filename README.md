# m-bus-parser

[![Discord](https://img.shields.io/badge/Discord-Join%20Now-blue?style=flat&logo=Discord)](https://discord.gg/FfmecQ4wua)
[![Crates.io](https://img.shields.io/crates/v/m-bus-parser.svg)](https://crates.io/crates/m-bus-parser)
[![Downloads](https://img.shields.io/crates/d/m-bus-parser.svg)](https://crates.io/crates/m-bus-parser)
[![License](https://img.shields.io/crates/l/m-bus-parser.svg)](https://crates.io/crates/m-bus-parser)
[![Documentation](https://docs.rs/m-bus-parser/badge.svg)](https://docs.rs/m-bus-parser)
[![Build Status](https://github.com/maebli/m-bus-parser/actions/workflows/rust.yml/badge.svg)](https://github.com/maebli/m-bus-parser/actions/workflows/rust.yml)
[![Parser resources](https://github.com/maebli/m-bus-parser/actions/workflows/parser-resources.yml/badge.svg)](https://maebli.github.io/m-bus-parser/dev/bench/)
[![Lean parsing and record traversal in all four profiles](https://img.shields.io/badge/Lean_traversal-4%2F4_profiles-brightgreen)](#lean-verification)

*For contributing see [CONTRIBUTING.md](./CONTRIBUTING.md), for change history see [CHANGELOG.md](./CHANGELOG.md).*

---

An open-source parser (decoder/deserializer) for the **wired** and **wireless** M-Bus protocol, written in Rust.

> M-Bus (Meter-Bus) is a European standard (EN 13757-2 physical and link layer, EN 13757-3 application layer) for remote reading of water, gas, electricity, and heat meters. — [Wikipedia](https://en.wikipedia.org/wiki/Meter-Bus)

- Try it live: **[maebli.github.io/m-bus-parser](https://maebli.github.io/m-bus-parser/)**
- Spec: [m-bus.com/documentation](https://m-bus.com/documentation) · [OMS specification](https://oms-group.org/en/open-metering-system/oms-specification)

---

## Features

- Parses **wired M-Bus** (EN 13757-2/-3) and **wireless M-Bus** (wMBus) frames
- **Eight harmonized output formats**: `table`, `json`, `yaml`, `csv`,
  `mermaid`, `xml`, `annotated`, and `annotated-text`
- A versioned canonical schema with exact decimal values, provenance,
  partial-decode diagnostics, and stable error codes
- Responsive, Unicode-aware tables for narrow terminals and browser cards
- **AES-128 decryption** for supported wMBus security modes 5, 7, 10, and 13
- **`no_std` compatible** — runs on embedded targets (manufacturer lookup and output formats require `std`)
- Available as a **Rust library**, **CLI**, and **WebAssembly (npm)**, with bindings for **Python**, **C**, and **Java**

Stack usage, linked footprint, and decode latency are measured by eagerly
parsing a wired frame and consuming all of its application-layer records with a
pinned compiler and dependency set. The badge above links to the
[per-commit resource charts](https://maebli.github.io/m-bus-parser/dev/bench/),
including the total critical path and each of its component frames. The
measurement method and local command are documented in
[`benches/parser-resources/`](./benches/parser-resources/).

---

## Lean verification

Lean verifies parsing and record traversal for **every input in all four profiles**.
Each profile combines legacy M-Bus or OMS Gen5 with one of two record layouts
(extensions first or plaintext first).

- The [wired parser](./verification/wired/ProductionWiredParseAndTraverseProof.lean)
  and [wireless parser](./verification/wireless/ProductionWirelessParseAndTraverseProof.lean)
  return a packet or an error for every byte sequence.
- If strict parsing accepts a packet, compatible parsing returns the same packet.
- If a packet contains a record stream, iteration reaches the end of the stream
  and yields at most one item per input byte. Items can include record errors.
- The wireless proof also covers CRC-free input and normalization with any buffer size.

These guarantees apply to the extracted Lean models. They rely on the Rust source
transformations and extraction. They do not establish the accuracy of every decoded
value or the correctness of decryption.

To check all four profiles, use the [pinned Lean version](./verification/lean-toolchain)
and set `AENEAS_HOME` to the Aeneas bundle named in the [Makefile](./verification/Makefile).
Run `make -C verification production-parser-traversal-matrix` from the repository root.
The build extracts the Rust sources from Git `HEAD` and rejects any axiom beyond
`propext`, `Classical.choice`, and `Quot.sound` in the two `public_entries` theorems.

## Deployments

### Web app (WebAssembly)
[![npm](https://img.shields.io/npm/dm/m-bus-parser-wasm-pack.svg)](https://www.npmjs.com/package/m-bus-parser-wasm-pack)
[![npm](https://img.shields.io/npm/v/m-bus-parser-wasm-pack.svg)](https://www.npmjs.com/package/m-bus-parser-wasm-pack)

Paste a hex frame at **[maebli.github.io/m-bus-parser](https://maebli.github.io/m-bus-parser/)** and get instant output in any format, including a rendered Mermaid diagram. Frames can be shared via URL. Use **Validate** to review findings for the selected telegram or export them as JSON, CSV, or XML.

Source: [`wasm/`](./wasm)

### CLI
[![Crates.io](https://img.shields.io/crates/v/m-bus-parser-cli.svg)](https://crates.io/crates/m-bus-parser-cli)
[![Downloads](https://img.shields.io/crates/d/m-bus-parser-cli.svg)](https://crates.io/crates/m-bus-parser-cli)

```bash
cargo install m-bus-parser-cli
```

Source: [`cli/`](./cli)

### Python bindings
[![PyPI version](https://badge.fury.io/py/pymbusparser.png)](https://badge.fury.io/py/pymbusparser)

```bash
pip install pymbusparser
```

Use `parse_fragments(frames, key=...)` to decode a sequence of fragment frames.

Source: [`python/`](./python)

### C bindings

[![C release](https://img.shields.io/github/v/release/maebli/m-bus-parser?filter=c-v%2A&label=C%20release)](https://github.com/maebli/m-bus-parser/releases?q=c-v)

Download the archive for your platform. It includes the libraries and the `mbus_parser.h` header. Pass an array of frames to `mbus_parse_fragments` to decode a fragmented telegram.

[Source](./c) · [C example](./c/examples/parse.c)

### Java bindings

[![Maven Central](https://img.shields.io/maven-central/v/io.github.maebli/m-bus-parser)](https://central.sonatype.com/artifact/io.github.maebli/m-bus-parser)

For Java 25 or later, add the Maven dependency `io.github.maebli:m-bus-parser`.

[Source](./java) · [Java example](./java/examples/Parse.java)

---

## CLI Usage

```
m-bus-parser-cli parse [OPTIONS]

Options:
  -d, --data <DATA>      Raw M-Bus frame as a hex string
  -f, --file <FILE>      File containing a hex frame
  -t, --format <FORMAT>  table, json, yaml, csv, mermaid, xml, annotated, annotated-text
  -k, --key <KEY>        AES-128 decryption key (32 hex characters)
      --width <WIDTH>    Table width (auto-detected on an interactive terminal)
      --no-enrichment    Omit manufacturer enrichment
```

Input hex is strict: use compact hexadecimal or complete byte tokens separated
by whitespace, colons, or hyphens.

```
68 04 04 68 53 01 00 00 54 16      (space-separated)
68040468530100005416                (plain hex)
0x68:0x04:0x04:0x68:0x53:0x01:0x00:0x00:0x54:0x16  (prefixed byte tokens)
```

### Check an OMS telegram

```bash
cargo run -p m-bus-parser-cli --features oms-gen5 -- check-oms -f frame.hex -t json
```

Use `-t csv` or `-t xml` to change the report format.

### Table output (default)

The table automatically selects a wide, compact, or vertical-card layout and
never exceeds the detected terminal width. Use `--width 44` to request an exact
maximum explicitly.

### Other formats

```bash
FRAME="68 3D 3D 68 08 01 72 00 51 20 02 82 4D 02 04 00 88 00 00 04 07 00 00 00 00 0C 15 03 00 00 00 0B 2E 00 00 00 0B 3B 00 00 00 0A 5A 88 12 0A 5E 16 05 0B 61 23 77 00 02 6C 8C 11 02 27 37 0D 0F 60 00 67 16"

# JSON
m-bus-parser-cli parse -d "$FRAME" -t json

# YAML
m-bus-parser-cli parse -d "$FRAME" -t yaml

# CSV (one row per input frame; record fields use namespaced columns)
m-bus-parser-cli parse -d "$FRAME" -t csv

# Colored, semantically grouped Mermaid diagram source (renders in the web app)
m-bus-parser-cli parse -d "$FRAME" -t mermaid

# Wired-compatible and wireless XML
m-bus-parser-cli parse -d "$FRAME" -t xml

# Byte annotations as JSON or human-readable text
m-bus-parser-cli parse -d "$FRAME" -t annotated
m-bus-parser-cli parse -d "$FRAME" -t annotated-text

# Decrypt an AES-128-encrypted wireless frame
ENCRYPTED_FRAME="2E44931578563412330333637A2A0020255923C95AAA26D1B2E7493BC2AD013EC4A6F6D3529B520EDFF0EA6DEFC955B29D6D69EBF3EC8A"
m-bus-parser-cli parse -d "$ENCRYPTED_FRAME" -k "0102030405060708090A0B0C0D0E0F11"
```

---

## Library Usage

The [OMS rules crate](./crates/m-bus-oms-rules) checks decoded link, transport, and security
fields against OMS 5.0.1. Each finding identifies its rule, status, and specification reference.
The rules also check data-point tags, required readings for the declared device type,
and the register descriptors and timestamps in compact profiles.
For ordered captures, the crate can also check access numbers, LPWAN exchanges,
firmware transfers, and key-management messages across telegrams.

Add to `Cargo.toml`:

```toml
[dependencies]
m-bus-parser = { version = "0.9", features = ["std", "serde"] }
```

### Validate wireless Format A frames

Use `m_bus_parser::FormatAFrame::new_strict(&bytes)` when the input includes
the wireless link CRCs. It returns `Some(frame)` only if the declared length
matches, the control information (CI) byte is present, and every block passes
its CRC check. Read `frame.bytes()` to iterate over the frame with the CRCs
removed. The existing `FormatAFrame::new` remains available for captures with
a valid header CRC and a nonstandard trailing layout.

### Parse a wired frame

```rust
use m_bus_parser::WiredFrame;
use m_bus_parser::user_data::parse_application_layer;

fn main() -> Result<(), m_bus_parser::MbusError> {
    let frame_bytes: Vec<u8> = vec![
        0x68, 0x3D, 0x3D, 0x68, 0x08, 0x01, 0x72, 0x00,
        0x51, 0x20, 0x02, 0x82, 0x4D, 0x02, 0x04, 0x00,
        0x88, 0x00, 0x00, 0x04, 0x07, 0x00, 0x00, 0x00,
        0x00, 0x0C, 0x15, 0x03, 0x00, 0x00, 0x00, 0x0B,
        0x2E, 0x00, 0x00, 0x00, 0x0B, 0x3B, 0x00, 0x00,
        0x00, 0x0A, 0x5A, 0x88, 0x12, 0x0A, 0x5E, 0x16,
        0x05, 0x0B, 0x61, 0x23, 0x77, 0x00, 0x02, 0x6C,
        0x8C, 0x11, 0x02, 0x27, 0x37, 0x0D, 0x0F, 0x60,
        0x00, 0x67, 0x16,
    ];

    let frame = WiredFrame::try_from(frame_bytes.as_slice())?;

    if let WiredFrame::LongFrame { data, .. } = frame {
        let application_layer = parse_application_layer(data)?;
        if let Some(records) = application_layer.data_records() {
            for record in records {
                println!("{:?}", record?.value());
            }
        }
    }

    Ok(())
}
```

### Parse application-layer data records

When the link and transport headers have already been removed, parse the DIF/VIF
records directly:

```rust
use m_bus_parser::user_data::{DataRecordError, parse_data_records};

fn main() -> Result<(), DataRecordError> {
    let data = [0x03, 0x13, 0x15, 0x31, 0x00];
    for record in parse_data_records(&data) {
        let record = record?;
        println!("value: {:?}", record.value());
        println!("value information: {:?}", record.value_information());
    }

    Ok(())
}
```

### Decode and render with typed APIs

Enable `std,sml` or `std,dlms-cosem` to decode the corresponding application payload
without selecting an OMS generation. `oms-gen3` includes SML and `oms-gen5` also
includes DLMS/COSEM. Read the parsed fields in `application.decoded`. SML list entries
include the OBIS code, unit, scaler, and value. A normal DLMS GET request includes
the invoke ID, COSEM class, object name, and attribute ID.

With `std` enabled, call `assess_oms_5_0_1()` on a decoded telegram for its findings.
An encrypted or incomplete payload can leave individual rules unchecked.
[Rule coverage and required evidence](./crates/m-bus-oms-rules/coverage.tsv)

```rust
use m_bus_parser::{
    DecodeOptions, OutputError, OutputFormat, RenderOptions, decode_hex, render_hex,
};

fn main() -> Result<(), OutputError> {
    let hex = "68 3D 3D 68 08 01 72 00 51 20 02 82 4D 02 04 00 88 00 00 04 07 00 00 00 00 0C 15 03 00 00 00 0B 2E 00 00 00 0B 3B 00 00 00 0A 5A 88 12 0A 5E 16 05 0B 61 23 77 00 02 6C 8C 11 02 27 37 0D 0F 60 00 67 16";
    let decoded = decode_hex(hex, &DecodeOptions::default())?;
    println!("schema v{}: {}", decoded.schema_version, decoded.protocol);

    let table = render_hex(
        hex,
        OutputFormat::Table,
        &RenderOptions {
            table_width: Some(72),
            ..RenderOptions::default()
        },
    )?;
    println!("{table}");

    Ok(())
}
```

`serialize_mbus_data` remains as a string compatibility wrapper. New code
should use the typed APIs so invalid input and unsupported options remain
machine-readable `OutputError` values.

### `no_std` usage

The core parsing types are `no_std` compatible. Disable default features:

```toml
[dependencies]
m-bus-parser = { version = "0.9", default-features = false }
```

To consume transformed bytes without a frame-sized destination buffer:

- `FormatAFrame::new(data)?.bytes()` borrows a wireless Format A frame, skips
  recognized CRCs, and yields its corrected length byte. Construction scans the
  blocks to determine the normalized length; iteration does not copy the frame.
- With `decryption`, `decryption::EncryptedPayload::decrypted_bytes(&keys)`
  yields plaintext lazily. Construct the payload with ciphertext and an explicit
  `decryption::KeyContext` derived from the parsed headers. Key lookup and cipher
  state stay in the core decryption module. AES-CBC retains a key schedule,
  chaining state, and one 16-byte working block. With the current software AES
  backend, the iterator occupies 760 bytes on `thumbv7m-none-eabi`; the
  decryption-only cipher shares that backend's key schedule. Incomplete trailing
  blocks retain the existing pass-through behavior.

These APIs are allocation-free. Existing `*_into`/`decrypt_variable_data*` and
`strip_format_a_crcs` APIs remain available when contiguous output is needed.
CRC stripping scans each block once, and unencrypted `decrypt_into` calls copy
bytes directly without constructing AES iterator state.
The existing frame/record parsers take `&[u8]`, so they still require contiguous
normalized/plaintext storage; they do not directly accept these byte iterators.
Small decoded header/scalar values are still stored by value.

An embedded example (Cortex-M) is in [`examples/cortex-m/`](./examples/cortex-m).

---

## Testing

Pull requests targeting `main` run the Gen 5 Rust tests, embedded build checks, and browser validation tests.
To run the Gen 5 suite locally, use `cargo test --locked --workspace --features decryption,oms-gen5`.

Run these commands from the repository root:

```bash
# Test the default no_std-compatible configuration
cargo test --no-default-features

# Test the std-enabled APIs and integration tests
cargo test --features std

# Test every optional feature, including serde and decryption
cargo test --all-features

# Test the alternate plaintext-before-extension behavior
cargo test --features plaintext-before-extension
```

The first command uses the host test harness but builds the parser without its
`std` feature. To also verify the library on a bare-metal target:

```bash
rustup target add thumbv7m-none-eabi
cargo build --target thumbv7m-none-eabi --no-default-features
```

### Run the Cortex-M QEMU demo

Install `qemu-system-arm`, make sure it is available on `PATH`, and add the
target with `rustup target add thumbv7m-none-eabi`. Then run the demo from the
repository root with this one-liner:

```bash
(cd examples/cortex-m && cargo run --release)
```

The example parses a frame, prints the result through semihosting, and exits
QEMU.

---

## Output Formats

| Format    | Flag    | Description                                      |
|-----------|---------|--------------------------------------------------|
| `table`         | default             | Width-aware human-readable table |
| `json`          | `-t json`           | Canonical schema as JSON |
| `yaml`          | `-t yaml`           | Canonical schema as YAML |
| `csv`           | `-t csv`            | One frame row with namespaced record columns |
| `mermaid`       | `-t mermaid`        | Colored, layer-oriented Mermaid flowchart |
| `xml`           | `-t xml`            | Wired libmbus-compatible and wireless XML |
| `annotated`     | `-t annotated`      | Byte-segment annotation envelope |
| `annotated-text`| `-t annotated-text` | Human-readable byte annotations |

### Naming and interoperability

The canonical JSON, YAML, CSV, table, Mermaid, Python, and WebAssembly outputs
share one vocabulary:

- JSON/YAML member names and annotation identifiers use `snake_case`.
- Link-layer functions use the M-Bus mnemonics (`RSP_UD`, `REQ_UD2`,
  `SND_NKE`). Record functions, quantities, and data codings use the terms from
  the M-Bus application-layer tables, such as `Instantaneous value`,
  `Volume flow`, and `6-digit BCD`.
- `unit` is a single case-sensitive [UCUM](https://ucum.org/ucum) expression
  when one is available, such as `W`, `Cel`, or `m3.h-1`.
- Complete temporal values use ISO 8601 notation. The parser does not invent a
  timezone when a meter does not transmit one.
- Each record value contains a `kind` and at most one parsed `value`. Exact
  decimals, text, and complete temporal values use strings; finite floats use
  JSON numbers; partial temporal values use a compact component object.
- Raw binary values use uppercase hexadecimal and fields containing them end
  in `_hex`. Record bytes live only in `header_hex` and `data_hex`.

There is no common JSON schema shared by M-Bus parsers. These rules retain the
protocol vocabulary used by [M-Bus](https://m-bus.com/documentation-wired/06-application-layer)
and libmbus while keeping the structured formats predictable. The `xml` format
deliberately retains libmbus's established XML vocabulary and unit symbols for
compatibility. Formats whose names end in `-legacy` retain their historical
contracts.

---

## Protocol Coverage

### Frame types

| Type              | CI bytes               | Status      |
|-------------------|------------------------|-------------|
| Long frame        | 0x72, 0x76, 0x7A       | Supported   |
| Short frame       | —                      | Supported   |
| Control frame     | —                      | Supported   |
| Single character  | —                      | Supported   |
| Wireless frame    | wMBus link layer       | Supported   |

### CI field types

| Type | CI bytes | Coverage |
|------|----------|----------|
| Variable data | 0x72, 0x76, 0x78, 0x7A | Transport headers and DIF/VIF records |
| Fixed data | 0x73, 0x77 | Legacy fixed-data interpretation |
| SendData | 0x51, 0x5A, 0x5B | Written records with no, short or long transport header |
| Slave selection | 0x52 | Secondary-address mask, including wildcards |
| Reset / application request / synchronization | 0x50, 0x54, 0x5C | Typed commands |
| Baud-rate commands | 0xB8–0xBF | All eight rates from 300 to 38400 baud |
| Application errors / alarms | 0x6E–0x71, 0x74, 0x75 | Status codes and extension bytes |
| Clock set / adjustment | 0x6C, 0x6D | Time values, operation and command verification |
| Format / compact frames | 0x69–0x6B, 0x79, 0x7B | Format descriptors and CRC-checked reconstruction with `CompactFrame::expand` |
| Extended link layer I / II / III | 0x8C, 0x8D, 0x8E | Headers parsed; I/III decode the following CI; encrypted ELL payloads remain undecoded |
| DLMS/COSEM / SML wrappers | 0x60, 0x61, 0x64, 0x65, 0x7C–0x7F | Transport headers, optional DLMS service fields and SML messages, and raw payload bytes |
| Transport-only / frame-format requests | 0x80, 0x84, 0x85, 0x8A, 0x8B | Headers and command identity |
| Network / manufacturer / legacy hash commands | 0x81–0x83, 0x89, 0xB1–0xB4, 0xB6, 0x90–0x97 | Protocol identity and raw payloads |

### Remaining coverage limits

- Network and manufacturer-specific command bodies can remain raw. OMS checks cover
  supported DLMS/COSEM and SML structures when the required fields are present.
- Compact frames require the caller to supply a matching format frame to
  `CompactFrame::expand`; the CLI and rendering APIs do not cache or match formats.
- With the matching OMS generation feature enabled, pass telegrams in capture order to
  `decode_capture_hex` to reassemble supported fragments. Encrypted telegrams require the matching key.
- Some CI values have different meanings across OMS editions. Enable the matching Cargo
  feature, such as `oms-gen3`, `oms-gen4-5`, or `oms-gen5`, when decoding a known edition.
- Primary VIF 0x6F/0xEF and reserved variable-length encodings still return
  `DataInformationError::Unimplemented`. Command-specific VIFE object actions are
  labeled without decoding their individual operation semantics. The Gen 5 decoder
  expands supported compact profiles into individual samples.

---

## Frame Structure

### Wireless Link Layer

![](./resources/wireless-frame.png)

### Wired Link Layer (Long Frame)

![](./resources/function.png)

### Application Layer

![](./resources/application-layer.png)

### Value Information Block

![](./resources/application-layer-valueinformationblock.png)

---

## Related Projects

| Language | Project |
|----------|---------|
| C        | [libmbus by rscada](https://github.com/rscada/libmbus) |
| Java     | [jMbus](https://github.com/qvest-digital/jmbus) |
| C#       | [Valley.Net.Protocols.MeterBus](https://github.com/sympthom/Valley.Net.Protocols.MeterBus/) |
| JS       | [tmbus](https://dev-lab.github.io/tmbus/) |
| Python   | [pyMeterBus](https://github.com/ganehag/pyMeterBus) |

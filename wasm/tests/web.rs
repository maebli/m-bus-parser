//! Test suite for the Web and headless browsers.

#![cfg(target_arch = "wasm32")]

extern crate wasm_bindgen_test;
use js_sys::Reflect;
use wasm_bindgen::JsValue;
use wasm_bindgen_test::*;

wasm_bindgen_test_configure!(run_in_browser);

#[wasm_bindgen_test]
fn pass() {
    assert_eq!(1 + 1, 2);
}

#[wasm_bindgen_test]
fn test_m_bus_parse_table() {
    let input = "68 3D 3D 68 08 01 72 00 51 20 02 82 4D 02 04 00 88 00 00 04 07 00 00 00 00 0C 15 03 00 00 00 0B 2E 00 00 00 0B 3B 00 00 00 0A 5A 88 12 0A 5E 16 05 0B 61 23 77 00 02 6C 8C 11 02 27 37 0D 0F 60 00 67 16";
    let output = m_bus_parser_wasm_pack::m_bus_parse(input, "table_format");
    assert!(output.contains("wired"));
    assert!(output.contains("RSP_UD"));
    assert!(output.contains("02205100"));
    assert!(output.lines().all(|line| line.chars().count() <= 100));
}

#[wasm_bindgen_test]
fn decode_returns_a_native_versioned_object() {
    let input = "68 3D 3D 68 08 01 72 00 51 20 02 82 4D 02 04 00 88 00 00 04 07 00 00 00 00 0C 15 03 00 00 00 0B 2E 00 00 00 0B 3B 00 00 00 0A 5A 88 12 0A 5E 16 05 0B 61 23 77 00 02 6C 8C 11 02 27 37 0D 0F 60 00 67 16";
    let decoded =
        m_bus_parser_wasm_pack::m_bus_decode(input, None, Some(false)).expect("valid frame");

    assert_eq!(
        Reflect::get(&decoded, &JsValue::from_str("schema_version"))
            .unwrap()
            .as_f64(),
        Some(3.0)
    );
    assert_eq!(
        Reflect::get(&decoded, &JsValue::from_str("protocol"))
            .unwrap()
            .as_string()
            .as_deref(),
        Some("wired")
    );
    assert!(Reflect::get(&decoded, &JsValue::from_str("enrichment"))
        .unwrap()
        .is_undefined());
}

#[wasm_bindgen_test]
fn test_m_bus_parse_hexview_ci_78_annotations() {
    let input = "1444AE0C7856341201078C2027780B134365877AC5";
    let output = m_bus_parser_wasm_pack::m_bus_parse(input, "hexview");
    let segments: serde_json::Value =
        serde_json::from_str(&output).expect("hexview should return annotated JSON");
    let segments = segments
        .get("segments")
        .and_then(|value| value.as_array())
        .expect("hexview should return a canonical annotation envelope");

    assert!(segments.iter().any(|seg| {
        seg.get("kind").and_then(|v| v.as_str()) == Some("ci_field")
            && seg
                .get("detail")
                .and_then(|v| v.as_str())
                .is_some_and(|detail| detail.contains("0x78"))
    }));
    assert!(segments.iter().any(|seg| {
        seg.get("kind").and_then(|v| v.as_str()) == Some("data_payload")
            && seg.get("detail").and_then(|v| v.as_str()) == Some("876543")
    }));
    assert!(!segments.iter().any(|seg| {
        seg.get("kind").and_then(|v| v.as_str()) == Some("unknown")
            || seg
                .get("detail")
                .and_then(|v| v.as_str())
                .is_some_and(|detail| detail.contains("Unparseable data record bytes"))
    }));
}

#[cfg(feature = "decryption-mode-5")]
#[wasm_bindgen_test]
fn test_m_bus_parse_hexview_with_key_displays_decrypted_payload() {
    let input = "2E44931578563412330333637A2A0020255923C95AAA26D1B2E7493BC2AD013EC4A6F6D3529B520EDFF0EA6DEFC955B29D6D69EBF3EC8A";
    let key = "0102030405060708090A0B0C0D0E0F11";
    let output = m_bus_parser_wasm_pack::m_bus_parse_with_key(input, "hexview", key);
    let parsed: serde_json::Value =
        serde_json::from_str(&output).expect("decrypted hexview should return JSON");

    assert_eq!(
        parsed.get("decrypted").and_then(|v| v.as_bool()),
        Some(true)
    );
    let bytes = parsed
        .get("bytes")
        .and_then(|v| v.as_array())
        .expect("decrypted hexview should include display bytes");
    let display_hex = bytes
        .iter()
        .map(|byte| format!("{:02X}", byte.as_u64().unwrap_or_default()))
        .collect::<String>();
    assert!(display_hex.contains("0C1427048502046D32371F1502FD170000"));

    let segments = parsed
        .get("segments")
        .and_then(|v| v.as_array())
        .expect("decrypted hexview should include annotation segments");
    assert!(segments.iter().any(|seg| {
        seg.get("kind").and_then(|v| v.as_str()) == Some("data_payload")
            && seg
                .get("detail")
                .and_then(|v| v.as_str())
                .is_some_and(|detail| detail.contains("2850427"))
    }));
    assert!(!segments
        .iter()
        .any(|seg| seg.get("kind").and_then(|v| v.as_str()) == Some("encrypted_payload")));
}

#[cfg(feature = "decryption-mode-5")]
#[wasm_bindgen_test]
fn test_m_bus_parse_with_key_preserves_utf8_text() {
    let input = "2E44931578563412330333637A2A00202557FB8016CA78E1243700B52E981E1918233AFE5E826DD0D4AD7854C697E7C8EB";
    let key = "0102030405060708090A0B0C0D0E0F11";
    let output = m_bus_parser_wasm_pack::m_bus_parse_with_key(input, "json", key);

    assert!(output.contains("m³"), "{output}");
    assert!(!output.contains("mÂ³"), "{output}");
}

#[wasm_bindgen_test]
fn typed_render_rejects_invalid_keys_without_panicking() {
    let input = "68 03 03 68 08 01 00 09 16";
    let result =
        m_bus_parser_wasm_pack::m_bus_render(input, "json", Some("123".to_string()), None, None);
    assert!(result.is_err());
}

#[cfg(feature = "decryption-mode-10")]
#[wasm_bindgen_test]
fn mode10_authenticates_payloads_and_rejects_incorrect_keys() {
    let input = "304493157856341233038C20757A7500112A1001B30A0000C882038E223BBC1091CEB8C0A1009D388A5AF7883A5B5A7FD6";
    let key = "000102030405060708090A0B0C0D0E0F";
    let output = m_bus_parser_wasm_pack::m_bus_render(
        input,
        "json",
        Some(key.to_string()),
        None,
        Some(false),
    )
    .unwrap();
    let parsed: serde_json::Value = serde_json::from_str(&output).unwrap();

    assert_eq!(parsed["decode_state"], "complete");
    assert_eq!(
        parsed["security"]["decryption_state"],
        "decrypted_authenticated"
    );
    assert_eq!(
        parsed["security"]["decrypted_payload_hex"],
        "0C1427048502046D32371F1502FD170000"
    );
    assert_eq!(parsed["records"].as_array().unwrap().len(), 3);
    assert_eq!(parsed["records"][0]["value"]["value"], "28504.27");

    let error = m_bus_parser_wasm_pack::m_bus_decode(
        input,
        Some("00000000000000000000000000000000".to_string()),
        None,
    )
    .unwrap_err();
    assert_eq!(
        Reflect::get(&error, &JsValue::from_str("code"))
            .unwrap()
            .as_string()
            .as_deref(),
        Some("security.authentication_failed")
    );
}

#[wasm_bindgen_test]
fn rust_highlighter_preserves_lines_in_the_browser_target() {
    for (language, source) in [
        ("json", "{\n  \"meter\": \"02205100\"\n}"),
        ("csv", "meter_id,record_count\n02205100,10"),
        ("xml", "<MBusData>\n  <SlaveInformation />\n</MBusData>"),
    ] {
        let html =
            m_bus_parser_wasm_pack::m_bus_highlight(source, language).expect("highlighted output");
        assert_eq!(html.matches('\n').count(), source.matches('\n').count());
        assert!(html.contains("syn-"));
        if language == "csv" {
            assert!(html.contains("syn-csv-column-0"));
            assert!(html.contains("syn-csv-column-1"));
        }
    }
}

#[wasm_bindgen_test]
fn application_only_rendering_supports_the_website_formats() {
    for input in ["0313153100", "780313153100"] {
        for format in ["json", "yaml", "table", "csv", "mermaid", "xml", "hexview"] {
            let output = m_bus_parser_wasm_pack::m_bus_render_application(
                input,
                format,
                None,
                Some(48),
                Some(false),
            )
            .expect("application-only input");
            if format == "json" {
                let decoded: serde_json::Value = serde_json::from_str(&output).unwrap();
                assert_eq!(decoded["protocol"], "application");
                assert_eq!(decoded["records"][0]["data_hex"], "15 31 00");
            } else {
                assert!(!output.is_empty());
            }
        }
        assert!(m_bus_parser_wasm_pack::m_bus_render(input, "json", None, None, None).is_err());
    }
}

#[wasm_bindgen_test]
fn malformed_application_records_return_typed_errors() {
    let error =
        m_bus_parser_wasm_pack::m_bus_render_application("78031315", "json", None, None, None)
            .expect_err("truncated record");
    assert_eq!(
        Reflect::get(&error, &JsValue::from_str("code"))
            .unwrap()
            .as_string()
            .as_deref(),
        Some("application.records_invalid")
    );
    assert_eq!(
        Reflect::get(&error, &JsValue::from_str("layer"))
            .unwrap()
            .as_string()
            .as_deref(),
        Some("application")
    );
}

#[cfg(feature = "decryption-mode-13")]
#[wasm_bindgen_test]
fn oms_report_preserves_incomplete_capture_errors() {
    let error = m_bus_parser_wasm_pack::m_bus_render_oms_capture(
        "010268030368",
        0,
        "oms-json",
        false,
        None,
        None,
        None,
    )
    .unwrap_err();
    assert_eq!(
        Reflect::get(&error, &JsValue::from_str("code"))
            .unwrap()
            .as_string()
            .as_deref(),
        Some("fragment.invalid")
    );
}

#[cfg(feature = "decryption-mode-13")]
#[wasm_bindgen_test]
fn oms_report_accepts_bare_records_only_for_the_first_telegram() {
    let render = |selected| {
        m_bus_parser_wasm_pack::m_bus_render_oms_capture(
            "041301000000",
            selected,
            "oms-json",
            false,
            None,
            None,
            None,
        )
    };
    assert!(render(0).is_ok());
    assert!(render(1).is_err());
}

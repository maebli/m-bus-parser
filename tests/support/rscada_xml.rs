pub fn expected_xml(name: &str, expected: String) -> String {
    if name == "manual_frame2" {
        expected.replace(
            "<Function>Actual value</Function>\n        <Unit>reserved but historic</Unit>",
            "<Function>Stored value</Function>\n        <Unit>l</Unit>",
        )
    } else {
        expected
    }
}

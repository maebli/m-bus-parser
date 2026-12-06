import hashlib
import sys
from pathlib import Path


def outline(source, finish_policy=False):
    start = "    fn parse_authenticated("
    ending = "\n\n    pub fn authentication"
    split = "        let mut block = Self::parse(authentication.transport, strict_afl)?;\n"
    if source.count(start) != 1 or "fn proof_finish_authentication" in source:
        raise ValueError("Expected one production authentication dispatcher")
    begin = source.index(start)
    end = source.index(ending, begin)
    body = source[begin:end]
    if hashlib.sha256(body.encode()).hexdigest() != "bc58a6ed99485d4381e7240a6b2471d512b7c620bb32957df79febdcce4f72b1":
        raise ValueError("Unexpected production authentication dispatcher")
    prefix, finish = body.split(split)
    if finish_policy:
        finish = outline_finish(source)
    else:
        finish = "    fn proof_finish_authentication(data: &'a [u8], mut block: Self) -> Result<Self, ApplicationLayerError> {\n" + finish
    return (source[:begin] + prefix
            + "        let block = Self::parse(authentication.transport, strict_afl)?;\n"
            + "        Self::proof_finish_authentication(data, block)\n"
            + "    }\n\n"
            + finish + source[end:])


def outline_finish(source):
    prefix = "    pub fn transport_payload("
    if source.count(prefix) != 1:
        raise ValueError("Expected one transport payload selector")
    start = source.index(prefix)
    finish = source.index("\n\n", start)
    if hashlib.sha256(source[start:finish].encode()).hexdigest() != "6480973a085b14c68aa435a0b7bd88f58ff4af787c350c1b9b6516651223b3e6":
        raise ValueError("Unexpected production transport payload selector")
    return """    fn proof_finish_authentication(data: &'a [u8], block: Self) -> Result<Self, ApplicationLayerError> {
        match block {
            Self::VariableDataStructureWithLongTplHeader {
                extended_link_layer,
                long_tpl_header,
                variable_data_block,
                ..
            } => {
                Self::proof_check_authentication_mode(&long_tpl_header.short_tpl_header)?;
                Ok(Self::VariableDataStructureWithLongTplHeader {
                    extended_link_layer,
                    authentication: Some(data),
                    long_tpl_header,
                    variable_data_block,
                })
            }
            Self::VariableDataStructureWithShortTplHeader {
                extended_link_layer,
                short_tpl_header,
                variable_data_block,
                ..
            } => {
                Self::proof_check_authentication_mode(&short_tpl_header)?;
                Ok(Self::VariableDataStructureWithShortTplHeader {
                    extended_link_layer,
                    authentication: Some(data),
                    short_tpl_header,
                    variable_data_block,
                })
            }
            Self::ApplicationMessage(message) => Self::proof_finish_application_message(data, message),
            _ => Err(ApplicationLayerError::InvalidPayload { field: "authenticated security mode" }),
        }
    }

    fn proof_check_authentication_mode(header: &ShortTplHeader) -> Result<(), ApplicationLayerError> {
        if matches!(header.configuration_field.security_mode().to_bits(), 7 | 10 | 13) {
            Ok(())
        } else {
            Err(ApplicationLayerError::InvalidPayload { field: "authenticated security mode" })
        }
    }

    fn proof_finish_application_message(
        data: &'a [u8],
        mut message: ApplicationMessage<'a>,
    ) -> Result<Self, ApplicationLayerError> {
        let header = message.transport_header.short_header()
            .ok_or(ApplicationLayerError::InvalidPayload { field: "authenticated security mode" })?;
        Self::proof_check_authentication_mode(header)?;
        message.authentication = Some(data);
        Ok(Self::ApplicationMessage(message))
    }"""


if __name__ == "__main__":
    path = Path(sys.argv[1])
    if sys.argv[2:] not in ([], ["--finish"]):
        raise ValueError("Expected an optional --finish argument")
    path.write_text(outline(path.read_text(), "--finish" in sys.argv[2:]))

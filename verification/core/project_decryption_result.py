from pathlib import Path
import sys


def replace_once(source, before, after):
    if source.count(before) != 1:
        raise ValueError("Unexpected EncryptedPayload::decrypt_into result shape")
    return source.replace(before, after)


def project(source):
    source = replace_once(
        source,
        '''    ) -> Result<usize, DecryptionError> {
        let key = provider.get_key(&self.context)?;''',
        '''    ) -> Result<usize, DecryptionError> {
        let key = match provider.get_key(&self.context) {
            Ok(key) => key,
            Err(error) => return Err(error),
        };''',
    )
    return replace_once(
        source,
        '''                let dest = output
                    .get_mut(..len)
                    .ok_or(DecryptionError::InvalidDataLength)?;''',
        '''                let Some(dest) = output.get_mut(..len) else {
                    return Err(DecryptionError::InvalidDataLength);
                };''',
    )


if __name__ == "__main__":
    path = Path(sys.argv[1])
    path.write_text(project(path.read_text()))

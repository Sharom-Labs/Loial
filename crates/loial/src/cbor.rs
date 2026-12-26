//! The part of CBOR (RFC 8949) that recordings need: numbers, bytes, text, arrays, and maps with text keys.

#[derive(Clone, Debug, PartialEq)]
pub enum Value {
    Unsigned(u64),
    Bytes(Vec<u8>),
    Text(String),
    Array(Vec<Value>),
    Map(Vec<(String, Value)>),
}

/// Arrays and maps may be nested this deep, so that a broken file can't exhaust the stack.
const DEPTH_LIMIT: usize = 16;

impl Value {
    pub fn encode(&self, output: &mut Vec<u8>) {
        match self {
            Value::Unsigned(number) => encode_head(0, *number, output),
            Value::Bytes(bytes) => {
                encode_head(2, bytes.len() as u64, output);
                output.extend_from_slice(bytes);
            }
            Value::Text(text) => encode_text(text, output),
            Value::Array(items) => {
                encode_head(4, items.len() as u64, output);
                items.iter().for_each(|item| item.encode(output));
            }
            Value::Map(entries) => {
                encode_head(5, entries.len() as u64, output);
                for (key, value) in entries {
                    encode_text(key, output);
                    value.encode(output);
                }
            }
        }
    }

    /// Reads one value and moves `input` past it.
    pub fn decode(input: &mut &[u8]) -> Result<Value, String> {
        decode_nested(input, 0)
    }

    pub fn get(&self, key: &str) -> Option<&Value> {
        match self {
            Value::Map(entries) => entries.iter().find(|(known, _)| known == key).map(|(_, value)| value),
            _ => None,
        }
    }

    pub fn as_text(&self) -> Option<&str> {
        match self {
            Value::Text(text) => Some(text),
            _ => None,
        }
    }

    pub fn as_unsigned(&self) -> Option<u64> {
        match self {
            Value::Unsigned(number) => Some(*number),
            _ => None,
        }
    }
}

/// Writes the major type and its number in the shortest form.
fn encode_head(major: u8, number: u64, output: &mut Vec<u8>) {
    let major = major << 5;
    match number {
        0..=23 => output.push(major | number as u8),
        24..=0xff => output.extend([major | 24, number as u8]),
        0x100..=0xffff => {
            output.push(major | 25);
            output.extend((number as u16).to_be_bytes());
        }
        0x1_0000..=0xffff_ffff => {
            output.push(major | 26);
            output.extend((number as u32).to_be_bytes());
        }
        _ => {
            output.push(major | 27);
            output.extend(number.to_be_bytes());
        }
    }
}

fn encode_text(text: &str, output: &mut Vec<u8>) {
    encode_head(3, text.len() as u64, output);
    output.extend_from_slice(text.as_bytes());
}

fn take<'input>(input: &mut &'input [u8], length: u64) -> Result<&'input [u8], String> {
    let length = usize::try_from(length).map_err(|_| "a length is too large")?;
    let (taken, rest) = input.split_at_checked(length).ok_or("the data ends too early")?;
    *input = rest;
    Ok(taken)
}

/// Reads the major type and the number at the start of a value.
pub fn read_head(input: &mut impl std::io::Read) -> std::io::Result<(u8, u64)> {
    let mut first = [0];
    input.read_exact(&mut first)?;
    let number = match first[0] & 0x1f {
        small @ 0..=23 => u64::from(small),
        size @ 24..=27 => {
            let mut bytes = [0; 8];
            input.read_exact(&mut bytes[8 - (1 << (size - 24))..])?;
            u64::from_be_bytes(bytes)
        }
        _ => return Err(std::io::ErrorKind::InvalidData.into()),
    };
    Ok((first[0] >> 5, number))
}

fn decode_nested(input: &mut &[u8], depth: usize) -> Result<Value, String> {
    if depth > DEPTH_LIMIT {
        return Err("the data is nested too deeply".into());
    }
    let first = take(input, 1)?[0];
    let number = match first & 0x1f {
        small @ 0..=23 => u64::from(small),
        size @ 24..=27 => {
            take(input, 1 << (size - 24))?.iter().fold(0, |number, byte| (number << 8) | u64::from(*byte))
        }
        _ => return Err("the data uses a form of CBOR that recordings don't have".into()),
    };
    match first >> 5 {
        0 => Ok(Value::Unsigned(number)),
        2 => Ok(Value::Bytes(take(input, number)?.to_vec())),
        3 => {
            let bytes = take(input, number)?.to_vec();
            Ok(Value::Text(String::from_utf8(bytes).map_err(|_| "a text isn't valid UTF-8")?))
        }
        // The lengths come from the file, so nothing is reserved for them.
        4 => {
            let mut items = Vec::new();
            for _ in 0..number {
                items.push(decode_nested(input, depth + 1)?);
            }
            Ok(Value::Array(items))
        }
        5 => {
            let mut entries = Vec::new();
            for _ in 0..number {
                let Value::Text(key) = decode_nested(input, depth + 1)? else {
                    return Err("a key isn't text".into());
                };
                entries.push((key, decode_nested(input, depth + 1)?));
            }
            Ok(Value::Map(entries))
        }
        _ => Err("the data uses a form of CBOR that recordings don't have".into()),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn heads_read_alone_are_the_same() {
        for number in [0, 23, 24, 255, 256, 65_535, 65_536, u64::MAX] {
            let mut bytes = Vec::new();
            encode_head(3, number, &mut bytes);
            assert_eq!(read_head(&mut bytes.as_slice()).unwrap(), (3, number));
        }
    }

    fn encoded(value: &Value) -> Vec<u8> {
        let mut output = Vec::new();
        value.encode(&mut output);
        output
    }

    #[test]
    fn matches_the_examples_of_the_standard() {
        // RFC 8949, appendix A.
        let cases: [(Value, &[u8]); 8] = [
            (Value::Unsigned(23), &[0x17]),
            (Value::Unsigned(24), &[0x18, 0x18]),
            (Value::Unsigned(1000), &[0x19, 0x03, 0xe8]),
            (Value::Unsigned(1_000_000), &[0x1a, 0x00, 0x0f, 0x42, 0x40]),
            (Value::Unsigned(1_000_000_000_000), &[0x1b, 0, 0, 0, 0xe8, 0xd4, 0xa5, 0x10, 0]),
            (Value::Bytes(vec![1, 2, 3, 4]), &[0x44, 1, 2, 3, 4]),
            (Value::Text("ü".into()), &[0x62, 0xc3, 0xbc]),
            (Value::Map(vec![("a".into(), Value::Array(vec![Value::Unsigned(1)]))]), &[0xa1, 0x61, 0x61, 0x81, 1]),
        ];
        for (value, bytes) in cases {
            assert_eq!(encoded(&value), bytes);
            assert_eq!(Value::decode(&mut &bytes[..]).unwrap(), value);
        }
    }

    #[test]
    fn broken_data_is_an_error() {
        let whole = encoded(&Value::Array(vec![Value::Text("text".into()), Value::Unsigned(70_000)]));
        for length in 0..whole.len() {
            assert!(Value::decode(&mut &whole[..length]).is_err());
        }
        assert!(Value::decode(&mut &[0x81; 100][..]).is_err());
        assert!(Value::decode(&mut &[0x9b, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff][..]).is_err());
    }
}

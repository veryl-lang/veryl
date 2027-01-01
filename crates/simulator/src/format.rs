//! The format strings of `$display` and its like.

use veryl_analyzer::value::{Value as AnalyzerValue, byte_value_to_string_lossy};

/// Ceiling on a `$display` field width: the digits come from a source
/// literal, so without one the padding is an allocation the user sizes by
/// typing.  The argument is still consumed, so later conversions keep theirs.
pub(crate) const MAX_FIELD_WIDTH: usize = 1 << 16;

/// Minimal form of a padded conversion: `%0h` drops the leading zeros the
/// default width pads with.  One digit always survives.
fn trim_leading_zeros(s: &str) -> String {
    let trimmed = s.trim_start_matches('0');
    if trimmed.is_empty() {
        "0".to_string()
    } else {
        trimmed.to_string()
    }
}

/// One `%[-][0][width]<conv>` conversion of a `$display` format string.
pub(crate) struct FormatSpec {
    pub left_justify: bool,
    /// A leading `0` is C's pad-with-zeros flag; `%0d` is its degenerate
    /// case, which Verilog reads as the minimal form.
    pub zero_pad: bool,
    pub width: Option<usize>,
    /// Index of the conversion character; `None` when the string ends
    /// before it.
    pub conv: Option<usize>,
}

/// Parses the conversion starting at the `%` at `chars[start]`. The width
/// belongs to the spec and has to be consumed with it: left in place, `%0d`
/// prints literally AND leaves its argument to the next conversion, sliding
/// every later one along.
pub(crate) fn parse_format_spec(chars: &[char], start: usize) -> FormatSpec {
    let mut j = start + 1;
    let left_justify = chars.get(j) == Some(&'-');
    if left_justify {
        j += 1;
    }
    let digits_start = j;
    while chars.get(j).is_some_and(|c| c.is_ascii_digit()) {
        j += 1;
    }
    let zero_pad = chars.get(digits_start) == Some(&'0');
    let width: Option<usize> = (j > digits_start).then(|| {
        chars[digits_start..j].iter().fold(0usize, |acc, c| {
            acc.saturating_mul(10)
                .saturating_add(c.to_digit(10).unwrap() as usize)
                .min(MAX_FIELD_WIDTH)
        })
    });
    FormatSpec {
        left_justify,
        zero_pad,
        width,
        conv: (j < chars.len()).then_some(j),
    }
}

/// Whether a conversion character consumes an argument.
pub(crate) fn format_conv_takes_arg(conv: char) -> bool {
    matches!(
        conv,
        'h' | 'H'
            | 'x'
            | 'X'
            | 'd'
            | 'D'
            | 'o'
            | 'O'
            | 'b'
            | 'B'
            | 'c'
            | 'C'
            | 's'
            | 'S'
            | crate::string_pool::HANDLE_SPEC
    )
}

pub(crate) fn format_display_string(format_str: &str, values: &[AnalyzerValue]) -> String {
    let chars: Vec<char> = format_str.chars().collect();
    let mut result = String::new();
    let mut arg_idx = 0;
    let mut i = 0;

    while i < chars.len() {
        if chars[i] != '%' {
            result.push(chars[i]);
            i += 1;
            continue;
        }
        let start = i;
        let FormatSpec {
            left_justify,
            zero_pad,
            width,
            conv,
        } = parse_format_spec(&chars, start);
        let Some(j) = conv else {
            result.extend(&chars[start..]);
            break;
        };
        let spec = chars[j];
        i = j + 1;

        let mut take = |f: &dyn Fn(&AnalyzerValue) -> String| -> String {
            let s = values.get(arg_idx).map(f).unwrap_or_default();
            arg_idx += 1;
            s
        };
        // No width at all keeps whatever each conversion pads to on its own.
        let minimal = width == Some(0);
        let mut body = match spec {
            '%' => {
                result.push('%');
                continue;
            }
            'h' | 'H' | 'x' | 'X' => take(&|v| v.format_hex()),
            'd' | 'D' => take(&|v| v.format_dec()),
            'o' | 'O' => take(&|v| v.format_oct()),
            'b' | 'B' => take(&|v| v.format_bin()),
            'c' | 'C' => take(&|v| ((v.payload_u64() & 0xFF) as u8 as char).to_string()),
            's' | 'S' => take(&byte_value_to_string_lossy),
            crate::string_pool::HANDLE_SPEC => take(&|v| crate::string_pool::text(v.payload_u64())),
            'm' | 'M' => "<hierarchy>".to_string(),
            't' | 'T' => "0".to_string(),
            _ => {
                result.extend(&chars[start..=j]);
                continue;
            }
        };
        if minimal && matches!(spec, 'h' | 'H' | 'x' | 'X' | 'o' | 'O' | 'b' | 'B') {
            body = trim_leading_zeros(&body);
        }
        if let Some(width) = width {
            let len = body.chars().count();
            if len < width {
                let count = width - len;
                let numeric = matches!(
                    spec,
                    'd' | 'D' | 'h' | 'H' | 'x' | 'X' | 'o' | 'O' | 'b' | 'B'
                );
                if left_justify {
                    body.push_str(&" ".repeat(count));
                } else if zero_pad && numeric {
                    // Behind the sign, as C pads: `%05d` of -7 is `-0007`.
                    let at = usize::from(body.starts_with('-'));
                    body.insert_str(at, &"0".repeat(count));
                } else {
                    body.insert_str(0, &" ".repeat(count));
                }
            }
        }
        result.push_str(&body);
    }
    result
}

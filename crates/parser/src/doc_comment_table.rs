use crate::resource_table::{self, PathId, StrId};
use std::cell::RefCell;
use std::collections::HashMap;

#[derive(Clone, Debug, Default)]
pub struct DocCommentTable {
    table: HashMap<(PathId, u32), StrId>,
}

impl DocCommentTable {
    pub fn insert(&mut self, path: PathId, line: u32, text: StrId) {
        self.table.insert((path, line), text);
    }

    pub fn get(&self, path: PathId, line: u32) -> Option<StrId> {
        self.table.get(&(path, line)).cloned()
    }

    pub fn export_by_path(&self, path: PathId) -> Vec<(u32, StrId)> {
        let mut ret: Vec<_> = self
            .table
            .iter()
            .filter(|((p, _), _)| *p == path)
            .map(|((_, line), text)| (*line, *text))
            .collect();
        ret.sort_unstable_by_key(|(line, _)| *line);
        ret
    }

    pub fn clear(&mut self) {
        self.table.clear();
    }
}

thread_local!(static DOC_COMMENT_TABLE: RefCell<DocCommentTable> = RefCell::new(DocCommentTable::default()));

pub fn insert(path: PathId, line: u32, text: StrId) {
    DOC_COMMENT_TABLE.with(|f| f.borrow_mut().insert(path, line, text))
}

/// Registers `text` as a doc comment if it is one (`/// ...` or `/** ... */`).
///
/// Entries hold the comment content without its markers. A `/** */` block is
/// split into one entry per source line starting at `line`, so the per-line
/// lookup used to attach doc comments to items works the same as for `///`.
pub fn insert_comment(path: PathId, line: u32, text: &str) {
    for (offset, content) in doc_comment_lines(text) {
        insert(path, line + offset, resource_table::insert_str(&content));
    }
}

fn doc_comment_lines(text: &str) -> Vec<(u32, String)> {
    if text.starts_with("///") {
        return vec![(0, text.trim_start_matches("///").to_string())];
    }

    let is_block_doc = text.starts_with("/**")
        && !text.starts_with("/***")
        && text != "/**/"
        && text.ends_with("*/");
    if !is_block_doc {
        return Vec::new();
    }

    let inner = &text[3..text.len() - 2];
    let lines: Vec<&str> = inner
        .split('\n')
        .map(|x| x.strip_suffix('\r').unwrap_or(x))
        .collect();

    if lines.len() == 1 {
        return vec![(0, format!("{}\n", lines[0].trim()))];
    }

    let has_leading_star = lines[1..]
        .iter()
        .filter(|x| !x.trim().is_empty())
        .all(|&line| line.trim_start().starts_with('*'));

    let last = lines.len() - 1;
    let indent = lines[1..]
        .iter()
        .filter(|x| !trim_leaders(has_leading_star, x).is_empty())
        .map(|x| x.len() - trim_leaders(has_leading_star, x).len())
        .min()
        .unwrap_or(0);

    let mut ret = Vec::new();
    for (i, content) in lines.iter().enumerate() {
        let content = if i == 0 {
            let content = content.trim();
            if content.is_empty() {
                continue;
            }
            content
        } else if content.trim().is_empty() {
            if i == last {
                // Keep the closing line so the lookup from the item below
                // reaches the block, without adding a trailing blank line.
                ret.push((i as u32, String::new()));
                continue;
            }
            ""
        } else {
            content
                .get(indent..)
                .unwrap_or_else(|| trim_leaders(has_leading_star, content))
                .trim_end()
        };
        ret.push((i as u32, format!("{content}\n")));
    }
    ret
}

fn trim_leaders(has_star: bool, line: &str) -> &str {
    let trimmed = line.trim_start();
    if has_star {
        trimmed.strip_prefix('*').unwrap_or(trimmed).trim_start()
    } else {
        trimmed
    }
}

pub fn get(path: PathId, line: u32) -> Option<StrId> {
    DOC_COMMENT_TABLE.with(|f| f.borrow().get(path, line))
}

/// Exports all doc comments belonging to one file, sorted by line.
/// Used by fragment caching.
pub fn export_by_path(path: PathId) -> Vec<(u32, StrId)> {
    DOC_COMMENT_TABLE.with(|f| f.borrow().export_by_path(path))
}

pub fn clear() {
    DOC_COMMENT_TABLE.with(|f| f.borrow_mut().clear())
}

#[cfg(test)]
mod tests {
    use super::doc_comment_lines;

    fn lines(text: &str) -> Vec<(u32, String)> {
        doc_comment_lines(text)
    }

    fn expected(x: &[(u32, &str)]) -> Vec<(u32, String)> {
        x.iter()
            .map(|(line, text)| (*line, text.to_string()))
            .collect()
    }

    #[test]
    fn line_doc_comment() {
        assert_eq!(lines("/// foo\n"), expected(&[(0, " foo\n")]));
    }

    #[test]
    fn single_line_block() {
        assert_eq!(lines("/** foo */"), expected(&[(0, "foo\n")]));
    }

    #[test]
    fn multi_line_block() {
        assert_eq!(
            lines("/**\na\n\nb\n*/"),
            expected(&[(1, "a\n"), (2, "\n"), (3, "b\n"), (4, "")])
        );
    }

    #[test]
    fn multi_line_block_with_content_on_marker_lines() {
        assert_eq!(lines("/** a\nb */"), expected(&[(0, "a\n"), (1, "b\n")]));
    }

    #[test]
    fn indented_block_is_dedented() {
        assert_eq!(
            lines("/**\n    a\n      b\n    */"),
            expected(&[(1, "a\n"), (2, "  b\n"), (3, "")])
        );
    }

    #[test]
    fn indented_star_block_is_dedented() {
        assert_eq!(
            lines("/**\n * a\n *\n * b\n * * c\n    */"),
            expected(&[(1, "a\n"), (2, "\n"), (3, "b\n"), (4, "* c\n"), (5, "")])
        );
    }

    #[test]
    fn star_block_closing_line_with_space() {
        assert_eq!(
            lines("/**\n * a\n */"),
            expected(&[(1, "a\n"), (2, "")])
        );
    }

    #[test]
    fn star_block_bare_star_line_with_trailing_spaces() {
        assert_eq!(
            lines("/**\n * a\n *  \n * b\n */"),
            expected(&[(1, "a\n"), (2, "\n"), (3, "b\n"), (4, "")])
        );
    }

    #[test]
    fn star_block_keeps_extra_indentation() {
        assert_eq!(
            lines("/**\n * a\n *   b\n */"),
            expected(&[(1, "a\n"), (2, "  b\n"), (3, "")])
        );
    }

    #[test]
    fn crlf_block() {
        assert_eq!(lines("/**\r\na\r\n*/"), expected(&[(1, "a\n"), (2, "")]));
    }

    #[test]
    fn non_doc_comments() {
        assert!(lines("// foo\n").is_empty());
        assert!(lines("/* foo */").is_empty());
        assert!(lines("/**/").is_empty());
        assert!(lines("/*** banner ***/").is_empty());
        assert!(lines("/***/").is_empty());
    }
}

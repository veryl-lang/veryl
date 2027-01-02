use crate::expaneded_modport::{ExpandModportConnectionsTable, ExpandedModportPortTable};
use crate::portability::drives_non_portable_variable;
use std::fs;
use std::path::Path;
use std::rc::Rc;
use veryl_aligner::{Aligner, Location, PadKind, align_kind};
use veryl_analyzer::attribute;
use veryl_analyzer::attribute::Attribute as Attr;
use veryl_analyzer::attribute::{
    AlignItem, AllowItem, CondTypeItem, EnumEncodingItem, FormatItem, IfdefCondition,
};
use veryl_analyzer::attribute_table;
use veryl_analyzer::connect_operation_table;
use veryl_analyzer::conv::{Context, Conv};
use veryl_analyzer::definition_table::{self, Definition};
use veryl_analyzer::generic_inference_table::{self, InferredApply};
use veryl_analyzer::ir::{self, IrResult};
use veryl_analyzer::literal::{Literal, TypeLiteral};
use veryl_analyzer::msb_table::{self, MsbDimension};
use veryl_analyzer::namespace::{DefineContext, Namespace};
use veryl_analyzer::reset_value_table;
use veryl_analyzer::resolved_type_table;
use veryl_analyzer::scope;
use veryl_analyzer::symbol::Direction as SymDirection;
use veryl_analyzer::symbol::Type as SymType;
use veryl_analyzer::symbol::TypeModifierKind as SymTypeModifierKind;
use veryl_analyzer::symbol::{
    Affiliation, GenericMap, GenericTables, Port, Symbol, SymbolId, SymbolKind, TestType, TypeKind,
};
use veryl_analyzer::symbol_path::{
    GenericSymbolPath, GenericSymbolPathKind, SymbolPath, SymbolPathNamespace,
};
use veryl_analyzer::symbol_table::{self, ResolveError, ResolveResult};
use veryl_analyzer::value::calc_emitted_width;
use veryl_metadata::{Build, BuiltinType, ClockType, Format, Metadata, ResetType, SourceMapTarget};
use veryl_parser::Stringifier;
use veryl_parser::resource_table::{self, StrId};
use veryl_parser::token_collector::TokenCollector;
use veryl_parser::token_range::TokenExt;
use veryl_parser::veryl_grammar_trait::*;
use veryl_parser::veryl_token::{Token, TokenSource, VerylToken, is_anonymous_token};
use veryl_parser::veryl_walker::VerylWalker;
use veryl_pretty::doc::{self, CommentDoc, Doc};
use veryl_pretty::render::{RenderOpts, render_with_anchors};
use veryl_sourcemap::SourceMap;

pub enum AttributeType {
    Ifdef,
    Sv,
    Test,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Mode {
    /// Pass 1: feed tokens to the aligner so it can compute per-column
    /// padding additions.
    Align,
    /// Pass 2: build a `Doc` IR tree in `self.doc_buffer`. The tree is
    /// rendered into `self.string` once walking finishes.
    Build,
}

pub struct Emitter {
    // ----- Configuration ---------------------------------------------------
    mode: Mode,
    project_name: Option<StrId>,
    in_dependency: bool,
    build_opt: Build,
    format_opt: Format,
    newline: &'static str,

    // ----- Output / Doc IR build state -------------------------------------
    /// Final rendered SystemVerilog text, populated by `emit()` after the
    /// renderer runs.
    string: String,
    /// Stack of currently-assembling `Doc` buffers. Populated by helpers
    /// like `group_begin` / `push_indent_block`.
    doc_buffer: Vec<Vec<Doc>>,
    /// Last character emitted into the Doc tree, so callers can peek at
    /// the tail of the (eventually rendered) output before the renderer
    /// runs.
    last_emitted_char: Option<char>,
    /// Output source map (Veryl source → emitted SV positions). Built from
    /// `Doc::Anchored` nodes at render time.
    source_map: Option<SourceMap>,

    // ----- Position / token tracking ---------------------------------------
    indent: usize,
    src_line: u32,
    last_token: Option<VerylToken>,
    /// When true, `consume_adjust_line` will inject an extra `Doc::Hardline`
    /// if the next token's source line is more than one greater than
    /// `src_line` — preserving structural blank lines that the user
    /// wrote between top-level items.
    adjust_line: bool,
    aligner: Aligner,

    // ----- Token / comment processing flags --------------------------------
    force_duplicated: bool,
    duplicated_index: usize,
    keep_tail_newline: bool,
    skip_comment: bool,
    emit_package_prefix: bool,

    // ----- Walker context flags ("are we currently inside X?") -------------
    in_always_ff: bool,
    in_direction_modport: bool,
    in_direction_with_var: bool,
    in_import: bool,
    in_scalar_type: bool,
    scalar_type_emitted: bool,
    in_expression: Vec<()>,
    in_attribute: bool,
    in_named_argument: Vec<bool>,
    in_generate_block: Vec<()>,

    // ----- Veryl semantic state (type / enum / clock-reset) ----------------
    scalar_width: usize,
    scalar_type_width: Option<Box<Width>>,
    signed: bool,
    enum_width: usize,
    enum_type: Option<ScalarType>,
    emit_enum_implicit_valiant: bool,
    default_clock: Option<SymbolId>,
    default_reset: Option<SymbolId>,
    reset_signal: Option<VerylToken>,
    reset_active_low: bool,
    default_block: Option<VerylToken>,

    // ----- Scope / symbol state --------------------------------------------
    file_scope_import: Vec<ImportDeclaration>,
    attribute: Vec<AttributeType>,
    assignment_lefthand_side: Option<ExpressionIdentifier>,
    generic_map: Vec<Vec<GenericMap>>,
    resolved_identifier: Vec<String>,
    inst_module_namespace: Option<Namespace>,
    bound_namespace: Option<Namespace>,
    bound_symbol: Option<SymbolId>,

    // ----- Modport expansion -----------------------------------------------
    modport_connections_tables: Vec<ExpandModportConnectionsTable>,
    modport_ports_table: Option<ExpandedModportPortTable>,

    // ----- Inline function expansion ---------------------------------------
    inline_contexts: Vec<InlineContext>,
}

/// Context to emit the expression of an `#[inline]` function at its call site
#[derive(Clone)]
struct InlineContext {
    /// The interface where the inlined function is declared
    interface: Namespace,
    /// The identifier referring to the interface at the call site like `a_if` of `a_if.f()`,
    /// and the dot following it. `None` if called inside the interface.
    prefix: Option<(ExpressionIdentifier, Dot)>,
}

impl Default for Emitter {
    fn default() -> Self {
        Self {
            mode: Mode::Build,
            project_name: None,
            in_dependency: false,
            build_opt: Build::default(),
            format_opt: Format::default(),
            newline: "\n",

            string: String::new(),
            doc_buffer: Vec::new(),
            last_emitted_char: None,
            source_map: None,

            indent: 0,
            src_line: 1,
            last_token: None,
            adjust_line: false,
            aligner: Aligner::new(),

            force_duplicated: false,
            duplicated_index: 0,
            keep_tail_newline: false,
            skip_comment: false,
            emit_package_prefix: false,

            in_always_ff: false,
            in_direction_modport: false,
            in_direction_with_var: false,
            in_import: false,
            in_scalar_type: false,
            scalar_type_emitted: false,
            in_expression: Vec::new(),
            in_attribute: false,
            in_named_argument: Vec::new(),
            in_generate_block: Vec::new(),

            scalar_width: 0,
            scalar_type_width: None,
            signed: false,
            enum_width: 0,
            enum_type: None,
            emit_enum_implicit_valiant: false,
            default_clock: None,
            default_reset: None,
            reset_signal: None,
            reset_active_low: false,
            default_block: None,

            file_scope_import: Vec::new(),
            attribute: Vec::new(),
            assignment_lefthand_side: None,
            generic_map: Vec::new(),
            resolved_identifier: Vec::new(),
            inst_module_namespace: None,
            bound_namespace: None,
            bound_symbol: None,

            modport_connections_tables: Vec::new(),
            modport_ports_table: None,

            inline_contexts: Vec::new(),
        }
    }
}

// Variables local to a statement block or function are updated immediately,
// so only the other targets of an always_ff assignment need a nonblocking one.
fn is_nba_target<T: Into<SymbolPathNamespace>>(path: T) -> bool {
    match symbol_table::resolve(path) {
        Ok(symbol) => match &symbol.found.kind {
            SymbolKind::Variable(x) => !matches!(
                x.affiliation,
                Affiliation::StatementBlock | Affiliation::Function
            ),
            _ => true,
        },
        Err(_) => true,
    }
}

// `elsif`/`else` continue an `ifdef`/`ifndef` block, so they must also be
// emitted as guards, else the statement is emitted unconditionally.
fn is_conditional_attribute(arg: &Attribute) -> bool {
    matches!(
        arg.identifier.identifier_token.token.to_string().as_str(),
        "ifdef" | "ifndef" | "elsif" | "else"
    )
}

// A conditional enum member can be removed by the SV preprocessor, renumbering
// later members' implicit values, so emit explicit values to stay in sync.
fn enum_group_has_conditional_attribute(group: &EnumGroup) -> bool {
    group
        .enum_group_list
        .iter()
        .any(|x| is_conditional_attribute(&x.attribute))
        || match &*group.enum_group_group {
            EnumGroupGroup::LBraceEnumListRBrace(x) => {
                enum_list_has_conditional_attribute(&x.enum_list)
            }
            EnumGroupGroup::EnumItem(_) => false,
        }
}

fn enum_list_has_conditional_attribute(list: &EnumList) -> bool {
    enum_group_has_conditional_attribute(&list.enum_group)
        || list
            .enum_list_list
            .iter()
            .any(|x| enum_group_has_conditional_attribute(&x.enum_group))
}

/// `base::{a, b}` and `a` -> `base::a`
fn import_item_path(
    base: &ScopedIdentifier,
    colon_colon: &ColonColon,
    item: &MultipleImportItem,
) -> ScopedIdentifier {
    let mut ret = base.clone();
    ret.scoped_identifier_list.push(ScopedIdentifierList {
        colon_colon: Box::new(colon_colon.clone()),
        identifier: item.identifier.clone(),
        scoped_identifier_opt0: None,
    });
    ret
}

// SV `import` only accepts `package::symbol` or `package::*`, so suppress
// imports whose target is an enum (wildcard), an enum member, an alias
// outside a package, or a bare component (package/module/interface or their
// instances) — emitting them would produce invalid SystemVerilog. A bare
// component import is also unnecessary because references through it are
// emitted as fully qualified paths.
fn should_skip_import(arg: &ScopedIdentifier, import_members: bool) -> bool {
    let Ok(symbol) = symbol_table::resolve(arg) else {
        return false;
    };
    match &symbol.found.kind {
        SymbolKind::Enum(_) if import_members => true,
        SymbolKind::EnumMember(_) | SymbolKind::EnumMemberMangled if !import_members => symbol
            .found
            .get_parent()
            .and_then(|enum_sym| enum_sym.get_parent())
            .is_none_or(|grandparent| !grandparent.is_package(true)),
        SymbolKind::AliasModule(_)
        | SymbolKind::AliasInterface(_)
        | SymbolKind::AliasPackage(_)
        | SymbolKind::Package(_)
        | SymbolKind::Module(_)
        | SymbolKind::Interface(_)
        | SymbolKind::GenericInstance(_) => !import_members,
        // A project-scope function is imported by its project-qualified path
        // (`import dep::func;`), which has no package to qualify the emitted
        // SystemVerilog import with. The function is already in scope at the
        // use site, so the import can be dropped.
        SymbolKind::Function(x) if !import_members && x.is_global() => true,
        _ => false,
    }
}

impl Emitter {
    /// `src_prj` is the project the emitted source belongs to; it differs
    /// from `metadata.project.name` for dependency sources.
    pub fn new(
        metadata: &Metadata,
        src_prj: &str,
        src_path: &Path,
        dst_path: &Path,
        map_path: &Path,
    ) -> Self {
        let source_map = SourceMap::new(src_path, dst_path, map_path);

        Self {
            project_name: Some(metadata.project.name.as_str().into()),
            in_dependency: src_prj != metadata.project.name,
            build_opt: metadata.build.clone(),
            format_opt: metadata.format.clone(),
            aligner: Aligner::new(),
            source_map: Some(source_map),
            ..Default::default()
        }
    }

    pub fn emit(&mut self, input: &Veryl, raw_input: &str) {
        self.newline = self.format_opt.newline_style.newline_str(raw_input);
        if self.format_opt.vertical_align {
            self.mode = Mode::Align;
            self.duplicated_index = 0;
            self.veryl(input);
            self.aligner.finish_group();
            self.aligner.gather_additions();
        }
        self.mode = Mode::Build;
        self.doc_buffer = vec![Vec::new()];
        self.duplicated_index = 0;
        self.veryl(input);
        let top = self.doc_buffer.pop().unwrap_or_default();
        let doc = doc::concat(top);
        let opts = RenderOpts {
            max_width: self.format_opt.max_width,
            indent_width: self.format_opt.indent_width,
            newline: self.newline,
            // Existing testcase SV files preserve aligner padding at line
            // ends, so keep the output byte-identical by skipping the strip.
            strip_trailing_whitespace: false,
        };
        let rendered = render_with_anchors(&doc, &opts);
        self.string = rendered.text;
        if let Some(ref mut map) = self.source_map {
            for a in &rendered.anchors {
                map.add(a.dst_line, a.dst_column, a.src_line, a.src_column, &a.text);
            }
            map.build();
        }
    }

    pub fn as_str(&self) -> &str {
        &self.string
    }

    pub fn source_map(&mut self) -> &mut SourceMap {
        self.source_map.as_mut().unwrap()
    }

    fn str(&mut self, x: &str) {
        match self.mode {
            Mode::Build => {
                if let Some(c) = x.chars().next_back() {
                    self.last_emitted_char = Some(c);
                }
                self.emit_doc(doc::text(x));
            }
            Mode::Align => {
                self.aligner.space(x.len());
            }
        }
    }

    /// Push a `Doc` node onto the innermost buffer. No-op outside
    /// `Mode::Build`.
    fn emit_doc(&mut self, d: Doc) {
        if !matches!(self.mode, Mode::Build) {
            return;
        }
        if matches!(d, Doc::Nil) {
            return;
        }
        self.doc_buffer
            .last_mut()
            .expect("doc_buffer must have at least one frame in Mode::Build")
            .push(d);
    }

    fn push_indent_block(&mut self) {
        self.doc_buffer.push(Vec::new());
    }

    fn pop_indent_block(&mut self) {
        let inner = self.doc_buffer.pop().expect("indent block underflow");
        let nested = doc::indent_by(1, doc::concat(inner));
        if !matches!(nested, Doc::Nil) {
            self.doc_buffer
                .last_mut()
                .expect("indent block has no parent")
                .push(nested);
        }
    }

    // ----- Doc IR helpers --------------------------------------------------

    /// No-op outside `Mode::Build`.
    fn buf_begin(&mut self) {
        if matches!(self.mode, Mode::Build) {
            self.doc_buffer.push(Vec::new());
        }
    }

    /// Close the innermost sub-buffer and return its contents as a single
    /// `Doc` (concatenated). Outside `Mode::Build` returns `Doc::Nil`.
    fn buf_end_concat(&mut self) -> Doc {
        if matches!(self.mode, Mode::Build) {
            let inner = self.doc_buffer.pop().expect("buf underflow");
            doc::concat(inner)
        } else {
            Doc::Nil
        }
    }

    /// Wrap the next emissions in a Wadler `group`. Pair with `group_end`.
    fn group_begin(&mut self) {
        self.buf_begin();
    }

    fn group_end(&mut self) {
        if matches!(self.mode, Mode::Build) {
            let inner = self.buf_end_concat();
            self.emit_doc(doc::group(inner));
        }
    }

    /// Wrap the next emissions in a `+1` indent block. Doc-tree-only: does
    /// not bump `self.indent` (which is only used by `newline_push/pop` and
    /// aligner indexing).
    fn group_nest_begin(&mut self) {
        self.buf_begin();
    }

    fn group_nest_end(&mut self) {
        if matches!(self.mode, Mode::Build) {
            let inner = self.buf_end_concat();
            self.emit_doc(doc::indent_by(1, inner));
        }
    }

    /// Soft line: a space when the enclosing group fits flat, a newline +
    /// indent when it breaks. Falls back to a regular space outside
    /// `Mode::Build`.
    fn soft_line(&mut self) {
        if matches!(self.mode, Mode::Build) {
            self.emit_doc(doc::line());
        } else {
            self.space(1);
        }
    }

    /// Soft break: nothing when the enclosing group fits flat, a newline +
    /// indent when it breaks. No-op outside `Mode::Build`.
    fn soft_break(&mut self) {
        if matches!(self.mode, Mode::Build) {
            self.emit_doc(doc::softline());
        }
    }

    fn newline_push(&mut self) {
        match self.mode {
            Mode::Align => {}
            Mode::Build => {
                self.push_indent_block();
                self.emit_doc(Doc::Hardline);
                self.last_emitted_char = Some('\n');
                self.indent += 1;
                self.adjust_line = true;
            }
        }
    }

    fn newline_pop(&mut self) {
        match self.mode {
            Mode::Align => {}
            Mode::Build => {
                self.pop_indent_block();
                // `DedentHardline` strips `level * indent_width` trailing
                // spaces so aligner padding doesn't bleed past the dedent.
                let level = self.indent as u32;
                self.indent -= 1;
                self.emit_doc(Doc::DedentHardline(level));
                self.last_emitted_char = Some('\n');
                self.adjust_line = true;
            }
        }
    }

    fn newline(&mut self) {
        match self.mode {
            Mode::Align => {}
            Mode::Build => {
                self.emit_doc(Doc::Hardline);
                self.last_emitted_char = Some('\n');
                self.adjust_line = true;
            }
        }
    }

    fn newline_list(&mut self, i: usize) {
        if i == 0 {
            self.newline_push();
        } else {
            self.newline();
        }
    }

    fn newline_list_post(&mut self, is_empty: bool) {
        if !is_empty {
            self.newline_pop();
        } else {
            self.newline();
        }
    }

    fn space(&mut self, repeat: usize) {
        self.str(&" ".repeat(repeat));
    }

    fn consume_adjust_line(&mut self, x: &Token) {
        if self.adjust_line && x.line > self.src_line + 1 {
            self.newline();
        }
        self.adjust_line = false;
    }

    fn clear_adjust_line(&mut self) {
        self.adjust_line = false;
    }

    fn push_token(&mut self, x: &Token) {
        self.consume_adjust_line(x);
        let text = resource_table::get_str_value(x.text).unwrap();
        let text = if !self.keep_tail_newline && text.ends_with('\n') {
            text.trim_end()
        } else {
            &text
        };

        let has_loc = x.line != 0 && x.column != 0;
        match self.mode {
            Mode::Build => {
                // Emit anchored text so the renderer can record where this
                // token landed in the output. Untyped tokens (line/column 0)
                // fall back to plain text — they don't go in the source map.
                if has_loc {
                    self.last_emitted_char = text.chars().next_back();
                    self.emit_doc(doc::anchored(text, x.line, x.column));
                } else {
                    self.str(text);
                }
            }
            Mode::Align => {
                self.str(text);
            }
        }

        let newlines_in_text = text.matches('\n').count() as u32;
        self.src_line = x.line + newlines_in_text;
    }

    fn process_token(&mut self, x: &VerylToken, will_push: bool, duplicated: Option<usize>) {
        match self.mode {
            Mode::Build => {
                self.push_token(&x.token);

                let mut loc: Location = x.token.into();
                loc.duplicated = duplicated;
                if let Some((width, kind)) = self.aligner.additions.get(&loc) {
                    match kind {
                        PadKind::Always => self.emit_doc(doc::pad(*width)),
                        PadKind::IfBreak => self.emit_doc(doc::if_break_pad(*width)),
                        PadKind::IfFlat => self.emit_doc(doc::if_flat_pad(*width)),
                    }
                }

                // Skip comment processing AND `last_token` update for
                // duplicated / stripped / skipped tokens — several emit
                // helpers rely on `last_token` pointing at the most recent
                // non-duplicated token.
                if duplicated.is_some() || self.build_opt.strip_comments || self.skip_comment {
                    return;
                }

                self.process_comment(&x.comments, will_push);
            }
            Mode::Align => {
                self.aligner.token(x);
            }
        }

        self.last_token = Some(x.clone());
    }

    fn process_comment(&mut self, comments: &[Token], will_push: bool) {
        if comments.is_empty() {
            return;
        }
        let mut cs: Vec<CommentDoc> = Vec::with_capacity(comments.len());
        let mut prev_line = self.src_line;
        for c in comments {
            let raw = resource_table::get_str_value(c.text).unwrap();
            let is_line_comment = raw.ends_with('\n');
            let trimmed: String = if is_line_comment {
                raw.trim_end().to_string()
            } else {
                raw.clone()
            };
            let leading_newlines = c.line.saturating_sub(prev_line);
            cs.push(CommentDoc {
                text: Rc::<str>::from(trimmed.as_str()),
                leading_newlines,
                is_line_comment,
                src_line: c.line,
                src_column: c.column,
            });
            let raw_nls = raw.matches('\n').count() as u32;
            let trailing = if is_line_comment {
                raw_nls.saturating_sub(1)
            } else {
                raw_nls
            };
            prev_line = c.line + trailing;
        }
        self.src_line = prev_line;
        let mut node = doc::comments(cs);
        if will_push {
            node = doc::indent_by(1, node);
        }
        self.emit_doc(node);
    }

    /// The guards `process_token` applies to comments, for a caller that held
    /// them back. `src_line` must be the line they were held back from.
    fn deferred_comment(&mut self, comments: &[Token], will_push: bool) {
        if self.mode != Mode::Build || self.build_opt.strip_comments || self.skip_comment {
            return;
        }
        self.process_comment(comments, will_push);
    }

    fn token(&mut self, x: &VerylToken) {
        if self.force_duplicated {
            self.duplicated_token(x)
        } else {
            self.process_token(x, false, None)
        }
    }

    fn token_will_push(&mut self, x: &VerylToken) {
        // The token introduces a `will_push` (indent level increment) for
        // any attached comments, so the renderer indents them inside the
        // following block.
        self.process_token(x, true, None)
    }

    fn duplicated_token(&mut self, x: &VerylToken) {
        match self.mode {
            Mode::Align => {
                self.aligner.duplicated_token(x, self.duplicated_index);
            }
            Mode::Build => {
                self.process_token(x, false, Some(self.duplicated_index));
            }
        }
        self.duplicated_index += 1;
    }

    fn align_start(&mut self, kind: usize) {
        if self.mode == Mode::Align {
            self.aligner.aligns[kind].start_item();
        }
    }

    fn align_start_break_gated(&mut self, kind: usize) {
        if self.mode == Mode::Align {
            self.aligner.aligns[kind].start_item_break_gated();
        }
    }

    fn align_any(&self) -> bool {
        self.aligner.any_enabled()
    }

    fn align_finish(&mut self, kind: usize) {
        if self.mode == Mode::Align {
            self.aligner.aligns[kind].finish_item();
        }
    }

    fn align_last_location(&mut self, kind: usize) -> Option<Location> {
        self.aligner.aligns[kind].last_location
    }

    fn align_dummy_location(&mut self, kind: usize, loc: Option<Location>) {
        if self.mode == Mode::Align {
            self.aligner.aligns[kind].dummy_location(loc.unwrap());
        }
    }

    fn align_reset(&mut self) {
        if self.mode == Mode::Align {
            self.aligner.finish_item();
            self.aligner.finish_group();
        }
    }

    /// See `formatter::wrap_isolation_threshold`.
    fn wrap_isolation_threshold(&self) -> u32 {
        let max_width = self.format_opt.max_width as u32;
        max_width.saturating_sub(24).max(max_width / 2)
    }

    fn emit_scalar_type(&mut self, arg: &ScalarType, enable_align: bool) {
        self.in_scalar_type = true;

        // disable align
        if self.mode == Mode::Align && !enable_align {
            self.in_scalar_type = false;
            return;
        }

        self.align_start(align_kind::TYPE);
        if self.mode == Mode::Align {
            // dummy space for implicit type
            self.space(1);
        }
        if self.in_direction_with_var {
            self.str("var");
            self.space(1);
        }
        for x in &arg.scalar_type_list {
            self.type_modifier(&x.type_modifier);
        }
        match &*arg.scalar_type_group {
            ScalarTypeGroup::UserDefinedTypeScalarTypeOpt(x) => {
                self.scalar_type_width = x.scalar_type_opt.as_ref().map(|x| x.width.clone());
                self.scalar_type_emitted = false;
                self.user_defined_type(&x.user_defined_type);
                self.scalar_type_width = None;

                if !self.scalar_type_emitted {
                    self.emit_sign();
                    self.align_finish(align_kind::TYPE);
                    self.align_start(align_kind::WIDTH);
                    if let Some(ref x) = x.scalar_type_opt {
                        self.space(1);
                        self.width(&x.width);
                    } else {
                        let loc = self.align_last_location(align_kind::TYPE);
                        self.align_dummy_location(align_kind::WIDTH, loc);
                    }
                }
            }
            ScalarTypeGroup::FactorType(x) => self.factor_type(&x.factor_type),
        }
        self.in_scalar_type = false;
        self.scalar_width = 0;
        self.align_finish(align_kind::WIDTH);
    }

    fn emit_sign(&mut self) {
        if self.signed {
            self.space(1);
            self.str("signed");
            self.signed = false;
        }
    }

    fn emit_identifier(&mut self, arg: &Identifier, symbol: Option<&Symbol>) {
        let align = !self.align_any()
            && !self.in_attribute
            && attribute_table::is_align(&arg.first(), AlignItem::Identifier);
        if align {
            self.align_start(align_kind::IDENTIFIER);
        }

        let text = if let Some(symbol) = symbol
            && symbol.is_global_function()
        {
            self.global_function_identifier_token(&arg.identifier_token, symbol)
        } else {
            emitting_identifier_token(&arg.identifier_token, symbol, &self.build_opt)
        };
        self.veryl_token(&text);
        self.push_resolved_identifier(&text.to_string());

        if align {
            self.align_finish(align_kind::IDENTIFIER);
        }
    }

    fn global_function_identifier_token(&self, token: &VerylToken, symbol: &Symbol) -> VerylToken {
        let prefix = if let Some(bound_namespace) = self.bound_namespace.as_ref()
            && !bound_namespace.included(&symbol.namespace)
        {
            format!("{}_", symbol.namespace)
        } else {
            "".to_string()
        };
        identifier_token_with_prefix_suffix(token, &Some(prefix), &None)
    }

    fn emit_case_statement(&mut self, arg: &CaseStatement) {
        let (prefix, force_last_item_default) = self.cond_type_prefix(&arg.case.case_token.token);
        self.token(&arg.case.case_token.append(&prefix, &None));
        self.space(1);
        self.str("(");
        self.expression(&arg.expression);
        if Self::is_simple_case_statement(arg) {
            self.token_will_push(&arg.l_brace.l_brace_token.replace(")"));
        } else {
            self.token_will_push(&arg.l_brace.l_brace_token.replace(") inside"));
        }
        // See `formatter::case_statement`.
        self.align_reset();
        if self.mode == Mode::Align {
            self.aligner.disable_auto_finish_for(align_kind::EXPRESSION);
        }
        let len = arg.case_statement_list.len();
        for (i, x) in arg.case_statement_list.iter().enumerate() {
            let force_default = force_last_item_default & (i == (len - 1));
            self.newline_list(i);
            self.emit_case_item(&x.case_item, force_default);
        }
        if self.mode == Mode::Align {
            self.aligner.enable_auto_finish_for(align_kind::EXPRESSION);
        }
        self.newline_list_post(arg.case_statement_list.is_empty());
        self.token(&arg.r_brace.r_brace_token.replace("endcase"));
    }

    fn is_simple_case_statement(arg: &CaseStatement) -> bool {
        let conditions = arg.case_statement_list.iter().filter_map(|x| {
            if let CaseItemGroup::CaseCondition(x) = x.case_item.case_item_group.as_ref() {
                Some(x.case_condition.as_ref())
            } else {
                None
            }
        });
        Self::is_simple_case_conditions(conditions)
    }

    fn is_simple_case_expression(arg: &CaseExpression) -> bool {
        let conditions = std::iter::once(arg.case_condition.as_ref()).chain(
            arg.case_expression_list
                .iter()
                .map(|x| x.case_condition.as_ref()),
        );
        Self::is_simple_case_conditions(conditions)
    }

    fn is_simple_case_conditions<'a>(conditions: impl Iterator<Item = &'a CaseCondition>) -> bool {
        let mut context = Context::default();

        for condition in conditions {
            if !Self::is_simple_case_condition(condition.range_item.as_ref(), &mut context) {
                return false;
            }

            for x in &condition.case_condition_list {
                if !Self::is_simple_case_condition(x.range_item.as_ref(), &mut context) {
                    return false;
                }
            }
        }

        true
    }

    fn is_simple_case_condition(condition: &RangeItem, context: &mut Context) -> bool {
        if condition.range.range_opt.is_some() {
            return false;
        }

        let expr: IrResult<ir::Expression> =
            Conv::conv(context, condition.range.expression.as_ref());
        let Ok(mut expr) = expr else {
            return false;
        };

        let comptime = expr.eval_comptime(context, None);
        comptime.r#type.is_2state()
    }

    fn emit_case_item(&mut self, arg: &CaseItem, force_default: bool) {
        // See `formatter::case_item`.
        let estimate = match &*arg.case_item_group {
            CaseItemGroup::CaseCondition(x) if !force_default => {
                estimated_case_condition_width(&x.case_condition)
            }
            _ => 0,
        };
        let isolate = estimate > self.wrap_isolation_threshold();
        if isolate {
            self.align_reset();
        }
        self.align_start(align_kind::EXPRESSION);
        match &*arg.case_item_group {
            CaseItemGroup::CaseCondition(x) => {
                if force_default {
                    self.str("default");
                } else {
                    // See `formatter::case_condition`.
                    self.range_item(&x.case_condition.range_item);
                    for x in &x.case_condition.case_condition_list {
                        self.group_begin();
                        self.comma(&x.comma);
                        self.soft_line();
                        self.range_item(&x.range_item);
                        self.group_end();
                    }
                }
            }
            CaseItemGroup::Defaul(x) => self.defaul(&x.defaul),
        }
        self.align_finish(align_kind::EXPRESSION);
        if isolate {
            self.align_reset();
        }
        self.colon(&arg.colon);
        self.space(1);
        match arg.case_item_group0.as_ref() {
            CaseItemGroup0::Statement(x) => self.statement(&x.statement),
            CaseItemGroup0::StatementBlock(x) => {
                self.statement_block(&x.statement_block);
                // See `formatter::case_item`.
                self.align_reset();
            }
        }
    }

    fn emit_expanded_case_statement(&mut self, arg: &CaseStatement) {
        let (prefix, force_last_item_default) = self.cond_type_prefix(&arg.case.case_token.token);
        self.token(&arg.case.case_token.append(&prefix, &None));
        self.space(1);
        self.str("(");
        self.str("1'b1");
        self.token_will_push(&arg.l_brace.l_brace_token.replace(")"));
        let len = arg.case_statement_list.len();
        for (i, x) in arg.case_statement_list.iter().enumerate() {
            let force_default = force_last_item_default & (i == (len - 1));
            self.newline_list(i);
            self.emit_expanded_case_item(&arg.expression, &x.case_item, force_default);
        }
        self.newline_list_post(arg.case_statement_list.is_empty());
        self.token(&arg.r_brace.r_brace_token.replace("endcase"));
    }

    fn emit_expanded_case_item(&mut self, lhs: &Expression, item: &CaseItem, force_default: bool) {
        self.align_start(align_kind::EXPRESSION);
        match &*item.case_item_group {
            CaseItemGroup::CaseCondition(x) => {
                if force_default {
                    self.str("default");
                } else {
                    self.inside_element_operation(lhs, &x.case_condition.range_item);
                    // Source layout drives per-key newlines here (this
                    // is emitter-only, no `.veryl` re-format cycle):
                    // keys the user put on one source line stay on one
                    // SV line, multi-line key lists expand per line.
                    for x in &x.case_condition.case_condition_list {
                        self.comma(&x.comma);
                        if x.comma.line() != x.range_item.line() {
                            self.newline();
                            self.align_finish(align_kind::EXPRESSION);
                            self.align_start(align_kind::EXPRESSION);
                        } else {
                            self.space(1);
                        }
                        self.inside_element_operation(lhs, &x.range_item);
                    }
                }
            }
            CaseItemGroup::Defaul(x) => self.defaul(&x.defaul),
        }
        self.align_finish(align_kind::EXPRESSION);
        self.colon(&item.colon);
        self.space(1);
        match item.case_item_group0.as_ref() {
            CaseItemGroup0::Statement(x) => self.statement(&x.statement),
            CaseItemGroup0::StatementBlock(x) => {
                self.statement_block(&x.statement_block);
            }
        }
    }

    fn case_expression_condition(&mut self, lhs: &Expression, rhs: &RangeItem, simple: bool) {
        if rhs.range.range_opt.is_some() && !self.build_opt.expand_inside_operation {
            self.str("(");
            self.expression(lhs);
            self.str(") inside {");
            self.range(&rhs.range);
            self.str("}");
        } else if simple {
            self.str("(");
            self.expression(lhs);
            self.str(") == (");
            self.expression(&rhs.range.expression);
            self.str(")");
        } else {
            self.inside_element_operation(lhs, rhs);
        }
    }

    fn inside_normal_expression(&mut self, arg: &InsideExpression) {
        self.str("((");
        self.expression(&arg.expression);
        self.str(")");
        self.token(&arg.inside.inside_token.replace(" inside "));
        self.group_begin();
        self.l_brace(&arg.l_brace);
        self.group_nest_begin();
        self.soft_break();
        self.range_list(&arg.range_list);
        self.group_nest_end();
        self.soft_break();
        self.r_brace(&arg.r_brace);
        self.group_end();
        self.str(")");
    }

    fn inside_expanded_expression(&mut self, arg: &InsideExpression) {
        self.str("(");
        self.inside_element_operation(&arg.expression, &arg.range_list.range_item);
        for x in &arg.range_list.range_list_list {
            self.str(" || ");
            self.inside_element_operation(&arg.expression, &x.range_item);
        }
        self.str(")");
    }

    fn outside_normal_expression(&mut self, arg: &OutsideExpression) {
        self.str("!((");
        self.expression(&arg.expression);
        self.str(")");
        self.token(&arg.outside.outside_token.replace(" inside "));
        self.group_begin();
        self.l_brace(&arg.l_brace);
        self.group_nest_begin();
        self.soft_break();
        self.range_list(&arg.range_list);
        self.group_nest_end();
        self.soft_break();
        self.r_brace(&arg.r_brace);
        self.group_end();
        self.str(")");
    }

    fn outside_expanded_expression(&mut self, arg: &OutsideExpression) {
        self.str("!(");
        self.inside_element_operation(&arg.expression, &arg.range_list.range_item);
        for x in &arg.range_list.range_list_list {
            self.str(" || ");
            self.inside_element_operation(&arg.expression, &x.range_item);
        }
        self.str(")");
    }

    fn inside_element_operation(&mut self, lhs: &Expression, rhs: &RangeItem) {
        if let Some(ref x) = rhs.range.range_opt {
            let (op_l, op_r) = match &*x.range_operator {
                RangeOperator::DotDot(_) => (">=", "<"),
                RangeOperator::DotDotEqu(_) => (">=", "<="),
            };
            self.str("((");
            self.expression(lhs);
            self.str(") ");
            self.str(op_l);
            self.str(" (");
            self.expression(&rhs.range.expression);
            self.str(")) && ((");
            self.expression(lhs);
            self.str(") ");
            self.str(op_r);
            self.str(" (");
            self.expression(&x.expression);
            self.str("))");
        } else {
            self.str("(");
            self.expression(lhs);
            self.str(") ==? (");
            self.expression(&rhs.range.expression);
            self.str(")");
        }
    }

    fn always_ff_explicit_event_list(
        &mut self,
        arg: &AlwaysFfEventList,
        decl: &AlwaysFfDeclaration,
    ) {
        self.l_paren(&arg.l_paren);
        self.always_ff_clock(&arg.always_ff_clock);
        if let Some(ref x) = arg.always_ff_event_list_opt {
            if self.always_ff_reset_exist_in_sensitivity_list(&x.always_ff_reset) {
                self.comma(&x.comma);
                self.space(1);
            }
            self.always_ff_reset(&x.always_ff_reset);
        } else if decl.has_if_reset() {
            self.always_ff_implicit_reset_event();
        }
        self.r_paren(&arg.r_paren);
    }

    fn always_ff_implicit_event_list(&mut self, arg: &AlwaysFfDeclaration) {
        self.str("(");
        self.always_ff_implicit_clock_event();
        if arg.has_if_reset() {
            self.always_ff_implicit_reset_event();
        }
        self.str(")")
    }

    fn always_ff_implicit_clock_event(&mut self) {
        let symbol = symbol_table::get(self.default_clock.unwrap()).unwrap();
        let (prefix, suffix) = get_variable_prefix_suffix(&symbol, &self.build_opt);
        let clock_kind = match &symbol.kind {
            SymbolKind::Port(x) => x.r#type.kind.clone(),
            SymbolKind::Variable(x) => x.r#type.kind.clone(),
            _ => unreachable!(),
        };
        let clock_type = match clock_kind {
            TypeKind::ClockPosedge => ClockType::PosEdge,
            TypeKind::ClockNegedge => ClockType::NegEdge,
            TypeKind::Clock => self.build_opt.clock_type,
            _ => unreachable!(),
        };

        match clock_type {
            ClockType::PosEdge => self.str("posedge"),
            ClockType::NegEdge => self.str("negedge"),
        }
        self.space(1);

        if prefix.is_some() || suffix.is_some() {
            let token = VerylToken::new(symbol.token).append(&prefix, &suffix);
            self.str(&token.token.to_string());
        } else {
            self.str(&symbol.token.to_string());
        }
    }

    /// Value of a reset value literal according to the polarity of its counterpart
    fn reset_value_text(&self, token: &VerylToken, is_active: bool) -> &'static str {
        let reset_type = match reset_value_table::get(token.token.id).unwrap() {
            TypeKind::ResetAsyncHigh => ResetType::AsyncHigh,
            TypeKind::ResetAsyncLow => ResetType::AsyncLow,
            TypeKind::ResetSyncHigh => ResetType::SyncHigh,
            TypeKind::ResetSyncLow => ResetType::SyncLow,
            TypeKind::Reset => self.build_opt.reset_type,
            _ => unreachable!(),
        };
        let active_high = matches!(reset_type, ResetType::AsyncHigh | ResetType::SyncHigh);
        if active_high == is_active {
            "1'b1"
        } else {
            "1'b0"
        }
    }

    fn always_ff_implicit_reset_event(&mut self) {
        let symbol = symbol_table::get(self.default_reset.unwrap()).unwrap();
        let reset_type = get_variable_type_kind(&symbol)
            .map(|x| match x {
                TypeKind::ResetAsyncHigh => ResetType::AsyncHigh,
                TypeKind::ResetAsyncLow => ResetType::AsyncLow,
                TypeKind::ResetSyncHigh => ResetType::SyncHigh,
                TypeKind::ResetSyncLow => ResetType::SyncLow,
                TypeKind::Reset => self.build_opt.reset_type,
                _ => unreachable!(),
            })
            .unwrap();

        let token = emitting_identifier_token(
            &VerylToken::new(symbol.token),
            Some(&symbol),
            &self.build_opt,
        );

        match reset_type {
            ResetType::AsyncHigh => {
                self.str(",");
                self.space(1);
                self.str("posedge");
                self.space(1);
                self.duplicated_token(&token);
            }
            ResetType::AsyncLow => {
                self.str(",");
                self.space(1);
                self.str("negedge");
                self.space(1);
                self.duplicated_token(&token);
            }
            _ => {}
        };

        self.reset_signal = Some(token);
        self.reset_active_low = matches!(reset_type, ResetType::AsyncLow | ResetType::SyncLow);
    }

    /// Symbols of the identifiers in a hierarchical identifier.
    /// They are taken from the resolved path, since resolving one of them
    /// alone may find another symbol of the same name.
    fn hierarchical_identifier_symbols(arg: &HierarchicalIdentifier) -> Vec<Option<Rc<Symbol>>> {
        let len = arg.hierarchical_identifier_list0.len() + 1;
        let Ok(resolved) = symbol_table::resolve(arg) else {
            return vec![None; len];
        };

        // `full_path` may be shorter than the identifiers if it reaches
        // a SystemVerilog member.
        let mut ret: Vec<_> = (0..len - 1)
            .map(|i| {
                resolved
                    .full_path
                    .get(i)
                    .and_then(|x| symbol_table::get_rc(*x))
            })
            .collect();
        ret.push(Some(Rc::clone(&resolved.found)));
        ret
    }

    /// Text of a hierarchical identifier as emitted by `hierarchical_identifier`.
    fn hierarchical_identifier_text(&self, arg: &HierarchicalIdentifier) -> String {
        let symbols = Self::hierarchical_identifier_symbols(arg);
        let mut ret = String::new();

        let token = emitting_identifier_token(
            &arg.identifier.identifier_token,
            symbols[0].as_deref(),
            &self.build_opt,
        );
        ret.push_str(&token.to_string());

        for x in &arg.hierarchical_identifier_list {
            let mut stringifier = Stringifier::new();
            stringifier.select(&x.select);
            ret.push_str(stringifier.as_str());
        }

        for (i, x) in arg.hierarchical_identifier_list0.iter().enumerate() {
            ret.push('.');
            let token = emitting_identifier_token(
                &x.identifier.identifier_token,
                symbols[i + 1].as_deref(),
                &self.build_opt,
            );
            ret.push_str(&token.to_string());
            for x in &x.hierarchical_identifier_list0_list {
                let mut stringifier = Stringifier::new();
                stringifier.select(&x.select);
                ret.push_str(stringifier.as_str());
            }
        }

        ret
    }

    fn always_ff_reset_exist_in_sensitivity_list(&mut self, arg: &AlwaysFfReset) -> bool {
        if let Ok(found) = symbol_table::resolve(arg.hierarchical_identifier.as_ref()) {
            let reset_kind = get_variable_type_kind(&found.found).unwrap();

            match reset_kind {
                TypeKind::ResetAsyncHigh | TypeKind::ResetAsyncLow => true,
                TypeKind::ResetSyncHigh | TypeKind::ResetSyncLow => false,
                _ => match self.build_opt.reset_type {
                    ResetType::AsyncLow => true,
                    ResetType::AsyncHigh => true,
                    ResetType::SyncLow => false,
                    ResetType::SyncHigh => false,
                },
            }
        } else {
            unreachable!()
        }
    }

    /// Pop any trailing `[Hardline, `endif]` pairs (one per group `attribute_end`)
    /// so a separator can be emitted before the endif chain; re-emit with `.rev()`.
    fn pop_trailing_endif_chain(&mut self) -> Vec<Doc> {
        if matches!(self.mode, Mode::Align) {
            return Vec::new();
        }
        let buf = self.doc_buffer.last_mut().unwrap();
        let mut popped: Vec<Doc> = Vec::new();
        loop {
            let len = buf.len();
            if len < 2 {
                break;
            }
            let is_endif = match &buf[len - 1] {
                Doc::Text(s) => s.as_ref() == "`endif",
                _ => false,
            };
            if !is_endif {
                break;
            }
            let is_hard = matches!(&buf[len - 2], Doc::Hardline);
            if !is_hard {
                break;
            }
            let endif = buf.pop().unwrap();
            let hardline = buf.pop().unwrap();
            // Push in reverse pair order so the final iter().rev() yields
            // the original [Hardline, Text] sequence.
            popped.push(endif);
            popped.push(hardline);
        }
        popped
    }

    fn defines_begin(&mut self, defines: &[IfdefCondition]) {
        if defines.is_empty() {
            return;
        }
        for define in defines {
            self.str(&format!("`{} {}", define.directive(), define.define));
            self.newline();
        }
        // The directives have no source line of their own, so without this the
        // line sync inserts a blank line before the item.
        self.clear_adjust_line();
    }

    /// Close the chain opened by [`Self::defines_begin`]. A separator the item
    /// owns must already have been emitted, so that it vanishes with the item.
    fn defines_end(&mut self, defines: &[IfdefCondition]) {
        for _ in defines {
            self.newline();
            self.str("`endif");
        }
    }

    fn attribute_end(&mut self) {
        match self.attribute.pop() {
            Some(AttributeType::Ifdef) => {
                self.newline();
                self.str("`endif");
            }
            Some(AttributeType::Test) => {
                self.newline();
                self.str("`endif");
            }
            _ => (),
        }
    }

    /// Emits every attribute in `attrs` and returns how many of them were
    /// actually pushed onto `self.attribute` (only `ifdef`/`ifndef`/`elsif`/
    /// `else`/`test` push; others, like `allow`, do not). The caller must
    /// close exactly that many via `attribute_end`, not `attrs.len()` --
    /// otherwise a non-pushing attribute (e.g. `allow`) makes the closing
    /// loop pop an unrelated entry left on the stack by an enclosing scope,
    /// emitting a stray `` `endif`` in the wrong place.
    fn emit_attributes<'a>(&mut self, attrs: impl IntoIterator<Item = &'a Attribute>) -> usize {
        let before = self.attribute.len();
        for x in attrs {
            self.attribute(x);
        }
        self.attribute.len() - before
    }

    fn emit_inferred_type(&mut self, token_id: veryl_parser::resource_table::TokenId) {
        if let Some(ir_type) = resolved_type_table::get(&token_id)
            && let Some(name) = ir_type.to_sv_type_name()
        {
            self.str(name);
            if ir_type.signed {
                self.space(1);
                self.str("signed");
            }
            let width_str = ir_type.to_sv_width();
            if !width_str.is_empty() {
                self.space(1);
                self.str(&width_str);
            }
        } else {
            self.str("logic");
        }
    }

    /// Without this, an inferred declaration of an array (`let s = a;`) loses its
    /// unpacked dimensions and emits a scalar.
    fn emit_inferred_array(&mut self, token_id: veryl_parser::resource_table::TokenId) {
        if let Some(ir_type) = resolved_type_table::get(&token_id)
            && ir_type.is_array()
        {
            let array_str = ir_type.to_sv_array();
            if !array_str.is_empty() {
                self.space(1);
                self.str(&array_str);
            }
        }
    }

    fn is_implicit_scalar_type(&mut self, x: &ScalarType) -> bool {
        let mut stringifier = Stringifier::new();
        stringifier.scalar_type(x);
        let r#type = match stringifier.as_str() {
            "u32" => Some(BuiltinType::U32),
            "u64" => Some(BuiltinType::U64),
            "i32" => Some(BuiltinType::I32),
            "i64" => Some(BuiltinType::I64),
            "f32" => Some(BuiltinType::F32),
            "f64" => Some(BuiltinType::F64),
            "string" => Some(BuiltinType::String),
            _ => None,
        };
        if let Some(x) = r#type {
            self.build_opt.implicit_parameter_types.contains(&x)
        } else {
            false
        }
    }

    fn is_implicit_type(&mut self) -> bool {
        self.build_opt
            .implicit_parameter_types
            .contains(&BuiltinType::Type)
    }

    fn emit_import_declaration(&mut self, arg: &ImportDeclaration, moved: bool) {
        // Both `pkg::*` and `pkg::{a, b}` import members out of the base scope.
        let import_members = arg.import_declaration_opt.is_some();
        if should_skip_import(&arg.scoped_identifier, import_members) {
            return;
        }

        // `base::{a, b}` is a shorthand for individual imports of `base::a` and
        // `base::b`, so each item is filtered on its own. This matters when the
        // base is not a package (e.g. a project namespace), because then an item
        // can be a component or a proto package, which has no SystemVerilog
        // counterpart. The whole declaration is skipped when nothing is left.
        let mut import_items: Vec<&MultipleImportItem> = Vec::new();
        if let Some(x) = arg.import_declaration_opt.as_ref()
            && let ImportDeclarationOptGroup::MultipleImportList(list) =
                x.import_declaration_opt_group.as_ref()
        {
            let items: Vec<&MultipleImportItem> = list.multiple_import_list.as_ref().into();
            import_items = items
                .into_iter()
                .filter(|item| {
                    let path = import_item_path(&arg.scoped_identifier, &x.colon_colon, item);
                    !should_skip_import(&path, false)
                })
                .collect();
            if import_items.is_empty() {
                return;
            }
        }

        if moved {
            self.clear_adjust_line();
        }
        let src_line = self.src_line;

        self.in_import = true;
        self.import(&arg.import);
        self.space(1);
        match arg
            .import_declaration_opt
            .as_ref()
            .map(|x| (x, x.import_declaration_opt_group.as_ref()))
        {
            Some((x, ImportDeclarationOptGroup::Star(star))) => {
                self.emit_wildcard_import(&arg.scoped_identifier, &x.colon_colon, &star.star);
            }
            Some((x, ImportDeclarationOptGroup::MultipleImportList(_))) => {
                self.emit_multiple_import(&arg.scoped_identifier, &x.colon_colon, &import_items);
            }
            None => {
                self.scoped_identifier(&arg.scoped_identifier);
            }
        }
        if moved {
            self.skip_comment = true;
        }
        self.semicolon(&arg.semicolon);
        if moved {
            self.skip_comment = false;
        }
        self.in_import = false;

        if moved {
            self.src_line = src_line;
        }
    }

    // `import pkg::*;`. A wildcard targets a package, but a same-named member
    // shadows it and would emit an invalid `pkg::member::*`. Emit the package
    // as `pkg::*`.
    fn emit_wildcard_import(
        &mut self,
        base: &ScopedIdentifier,
        colon_colon: &ColonColon,
        star: &Star,
    ) {
        let shadowing_package = symbol_table::resolve(base)
            .ok()
            .filter(|x| !x.found.is_package(true))
            .and_then(|x| x.found.get_parent_package());
        if let Some(package) = shadowing_package {
            let context: SymbolContext = self.into();
            let text = symbol_string(
                base.identifier(),
                &package,
                &package.namespace,
                &[package.id],
                &GenericTables::default(),
                &context,
                1,
            );
            self.identifier(&Identifier {
                identifier_token: base.identifier().replace(&text),
            });
        } else {
            self.scoped_identifier(base);
        }
        self.colon_colon(colon_colon);
        self.star(star);
    }

    // `import pkg::{a, b};` is emitted as a comma-separated SystemVerilog import
    // list (`import pkg::a, pkg::b;`). `items` is already filtered by
    // `emit_import_declaration`, so every item given here is emitted.
    fn emit_multiple_import(
        &mut self,
        base: &ScopedIdentifier,
        colon_colon: &ColonColon,
        items: &[&MultipleImportItem],
    ) {
        // Width-driven: the list stays flat when it fits and wraps (one item
        // per line, indented) otherwise, like a function-call argument list.
        self.group_begin();
        self.group_nest_begin();
        for (i, item) in items.iter().enumerate() {
            if i != 0 {
                self.str(",");
                self.soft_line();
            }
            let scoped_identifier = import_item_path(base, colon_colon, item);
            // The base package repeats per item; mark all but the first as
            // duplicated so their comments / source mappings are not re-emitted.
            self.force_duplicated = i != 0;
            self.scoped_identifier(&scoped_identifier);
            self.force_duplicated = false;
        }
        self.group_nest_end();
        self.group_end();
    }

    fn emit_generate_named_block(&mut self, arg: &GenerateNamedBlock, prefix: &str) {
        self.in_generate_block.push(());

        // The brace carries the comments written at the top of the block, and
        // emitting them with it would put them between `begin` and the label.
        let mut begin = arg.l_brace.l_brace_token.replace(&format!("{prefix}begin"));
        let comments = std::mem::take(&mut begin.comments);
        self.token_will_push(&begin);
        self.space(1);
        self.colon(&arg.colon);
        self.identifier(&arg.identifier);
        self.src_line = arg.l_brace.l_brace_token.token.line;
        self.deferred_comment(&comments, true);
        for (i, x) in arg.generate_named_block_list.iter().enumerate() {
            self.newline_list(i);
            self.generate_group(&x.generate_group);
        }
        self.newline_list_post(arg.generate_named_block_list.is_empty());
        self.token(&arg.r_brace.r_brace_token.replace("end"));

        self.in_generate_block.pop();
    }

    fn emit_statement_block(
        &mut self,
        arg: &StatementBlock,
        begin_kw: &str,
        end_kw: &str,
        symbol: Option<&Symbol>,
    ) {
        self.token_will_push(&arg.l_brace.l_brace_token.replace(begin_kw));

        let n_typedefs = if let Some(symbol) = symbol {
            self.emit_generic_type_typedefs(symbol)
        } else {
            0
        };

        let mut base = n_typedefs;
        let mut n_newlines = n_typedefs;
        let mut suppress_newline = false;
        for x in &arg.statement_block_list {
            (base, n_newlines) = self.hoist_declarations_in_group(
                &x.statement_block_group,
                base,
                n_newlines,
                &mut suppress_newline,
            );
        }

        let mut n_newlines = 0;
        let mut suppress_newline = false;
        for x in &arg.statement_block_list {
            self.emit_statement_block_group(
                &x.statement_block_group,
                base,
                &mut n_newlines,
                &mut suppress_newline,
            );
        }
        self.newline_list_post(arg.statement_block_list.is_empty() && n_typedefs == 0);
        self.token(&arg.r_brace.r_brace_token.replace(end_kw));
    }

    /// Phase-1 hoist of let/var/const declarations to the block top, keeping
    /// each group's `ifdef/`elsif/`else/`endif guards: flattening them would
    /// emit both arms of an #[ifdef]/#[else] pair unguarded into one scope.
    fn hoist_declarations_in_group(
        &mut self,
        group: &StatementBlockGroup,
        mut base: usize,
        mut n_newlines: usize,
        suppress_newline: &mut bool,
    ) -> (usize, usize) {
        let items: Vec<&StatementBlockItem> = group.into();
        let has_declaration = items.iter().any(|x| {
            !matches!(
                x,
                StatementBlockItem::Statement(_) | StatementBlockItem::ConcatenationAssignment(_)
            )
        });
        if !has_declaration {
            return (base, n_newlines);
        }

        let ifdef_attributes: Vec<_> = group
            .statement_block_group_list
            .iter()
            .filter(|x| is_conditional_attribute(&x.attribute))
            .collect();

        for (j, x) in ifdef_attributes.iter().enumerate() {
            if j == 0 && !*suppress_newline {
                self.newline_list(n_newlines);
                n_newlines += 1;
                base += 1;
            }
            self.attribute(&x.attribute);
        }
        if !ifdef_attributes.is_empty() {
            *suppress_newline = true;
        }

        match &*group.statement_block_group_group {
            StatementBlockGroupGroup::BlockLBraceStatementBlockGroupGroupListRBrace(x) => {
                for x in &x.statement_block_group_group_list {
                    (base, n_newlines) = self.hoist_declarations_in_group(
                        &x.statement_block_group,
                        base,
                        n_newlines,
                        suppress_newline,
                    );
                }
            }
            StatementBlockGroupGroup::StatementBlockItem(x) => {
                (base, n_newlines) = self.emit_declaration_in_statement_block(
                    x.statement_block_item.as_ref(),
                    base,
                    n_newlines,
                    suppress_newline,
                );
            }
        }

        for _ in ifdef_attributes {
            self.attribute_end();
        }
        (base, n_newlines)
    }

    /// Emit one `StatementBlockGroup`, opening its conditional attributes once
    /// around the whole group: a multi-statement `#[ifdef] block` gets a single
    /// `ifdef/`endif pair, and nested groups keep their own guards. `suppress_newline`
    /// is set after a conditional directive, whose trailing hardline starts the next line.
    fn emit_statement_block_group(
        &mut self,
        group: &StatementBlockGroup,
        base: usize,
        n_newlines: &mut usize,
        suppress_newline: &mut bool,
    ) {
        let ifdef_attributes: Vec<_> = group
            .statement_block_group_list
            .iter()
            .filter(|x| is_conditional_attribute(&x.attribute))
            .collect();

        for (j, x) in ifdef_attributes.iter().enumerate() {
            if j == 0 && !*suppress_newline {
                self.newline_list(base + *n_newlines);
                *n_newlines += 1;
            }
            self.attribute(&x.attribute);
        }
        if !ifdef_attributes.is_empty() {
            *suppress_newline = true;
        }

        match &*group.statement_block_group_group {
            StatementBlockGroupGroup::BlockLBraceStatementBlockGroupGroupListRBrace(x) => {
                for x in &x.statement_block_group_group_list {
                    self.emit_statement_block_group(
                        &x.statement_block_group,
                        base,
                        n_newlines,
                        suppress_newline,
                    );
                }
            }
            StatementBlockGroupGroup::StatementBlockItem(x) => {
                let item = x.statement_block_item.as_ref();
                if matches!(
                    item,
                    StatementBlockItem::LetStatement(_)
                        | StatementBlockItem::Statement(_)
                        | StatementBlockItem::ConcatenationAssignment(_)
                ) {
                    if *suppress_newline {
                        *suppress_newline = false;
                    } else {
                        self.newline_list(base + *n_newlines);
                        *n_newlines += 1;
                    }

                    match item {
                        StatementBlockItem::LetStatement(x) => self.let_statement(&x.let_statement),
                        StatementBlockItem::Statement(x) => self.statement(&x.statement),
                        StatementBlockItem::ConcatenationAssignment(x) => {
                            self.concatenation_assignment(&x.concatenation_assignment)
                        }
                        _ => unreachable!(),
                    }
                }
            }
        }

        for _ in ifdef_attributes {
            self.attribute_end();
        }
    }

    fn emit_declaration_in_statement_block(
        &mut self,
        arg: &StatementBlockItem,
        base: usize,
        n_newlines: usize,
        suppress_newline: &mut bool,
    ) -> (usize, usize) {
        if matches!(
            arg,
            StatementBlockItem::Statement(_) | StatementBlockItem::ConcatenationAssignment(_)
        ) {
            return (base, n_newlines);
        }

        if *suppress_newline {
            *suppress_newline = false;
        } else {
            self.newline_list(n_newlines);
        }
        self.clear_adjust_line();
        match arg {
            StatementBlockItem::VarDeclaration(x) => {
                self.var_declaration(&x.var_declaration);
            }
            StatementBlockItem::LetStatement(x) => {
                let x = &x.let_statement;
                if let Some(ref opt) = x.let_statement_opt {
                    self.scalar_type(&opt.array_type.scalar_type);
                    self.space(1);
                    self.identifier(&x.identifier);
                    if let Some(ref arr) = opt.array_type.array_type_opt {
                        self.space(1);
                        self.array(&arr.array);
                    }
                } else {
                    self.emit_inferred_type(x.identifier.identifier_token.token.id);
                    self.space(1);
                    self.identifier(&x.identifier);
                    self.emit_inferred_array(x.identifier.identifier_token.token.id);
                }
                self.str(";");
            }
            StatementBlockItem::ConstDeclaration(x) => {
                self.const_declaration(&x.const_declaration);
            }
            StatementBlockItem::GenDeclaration(x) => {
                self.gen_declaration(&x.gen_declaration);
            }
            _ => {}
        }

        (base + 1, n_newlines + 1)
    }

    fn cond_type_prefix(&self, token: &Token) -> (Option<String>, bool) {
        fn prefix(token: &Token) -> Option<String> {
            let mut attrs = attribute_table::get(token);
            attrs.reverse();
            for attr in attrs {
                match attr {
                    Attr::CondType(CondTypeItem::None) => {
                        return None;
                    }
                    Attr::CondType(x) => {
                        return Some(format!("{x} "));
                    }
                    _ => (),
                }
            }
            None
        }

        let prefix = prefix(token);
        if self.build_opt.emit_cond_type {
            (prefix, false)
        } else {
            (None, prefix.is_some())
        }
    }

    fn get_inst_modport_array_size(&self, path: &GenericSymbolPath) -> Vec<Expression> {
        let (Ok(symbol), _) = self.resolve_generic_path(path, None) else {
            return vec![];
        };

        match &symbol.found.kind {
            SymbolKind::Port(x) => {
                if matches!(x.direction, SymDirection::Modport) {
                    return x.r#type.array.clone();
                }
            }
            SymbolKind::Instance(x) => {
                return x.array.clone();
            }
            _ => {}
        }

        vec![]
    }

    fn emit_flattened_select(&mut self, select: &[Box<Select>], array_size: &[Expression]) {
        let last_select = select.last().unwrap();
        let last_index = select.len() - 1;

        for (i, x) in select.iter().enumerate() {
            if i == 0 {
                self.l_bracket(&x.l_bracket);
            } else {
                self.token(&x.l_bracket.l_bracket_token.replace("+"));
            }

            let inner = array_size.get(i + 1..).unwrap_or(&[]);
            let select_operator = x
                .select_opt
                .as_ref()
                .filter(|_| i == last_index)
                .map(|y| (&*y.select_operator, &y.expression));

            match select_operator {
                Some((SelectOperator::MinusColon(_), width)) => {
                    self.emit_flattened_index(inner, false, |s| {
                        s.str("(");
                        s.expression(&x.expression);
                        s.str(")-(");
                        s.expression(width);
                        s.str(")+1");
                    });
                }
                Some((SelectOperator::Step(_), step)) => {
                    self.str("(");
                    self.expression(&x.expression);
                    self.str(")*(");
                    self.expression(step);
                    self.str(")");
                    self.emit_flattened_array_size(inner);
                }
                _ => {
                    self.str("(");
                    self.expression(&x.expression);
                    self.str(")");
                    self.emit_flattened_array_size(inner);
                }
            }
        }

        if select.len() == array_size.len() && last_select.select_opt.is_none() {
            self.r_bracket(&last_select.r_bracket);
            return;
        }

        self.force_duplicated = true;
        for (i, x) in select.iter().enumerate() {
            if i == 0 {
                self.token(&x.l_bracket.l_bracket_token.replace(":"));
            } else {
                self.token(&x.l_bracket.l_bracket_token.replace("+"));
            }

            let inner = array_size.get(i + 1..).unwrap_or(&[]);
            if i < last_index {
                self.str("(");
                self.expression(&x.expression);
                self.str(")");
                self.emit_flattened_array_size(inner);
                continue;
            }

            let select_operator = x
                .select_opt
                .as_ref()
                .map(|y| (&*y.select_operator, &y.expression));

            match select_operator {
                None => {
                    self.emit_flattened_index(inner, true, |s| {
                        s.str("(");
                        s.expression(&x.expression);
                        s.str(")");
                    });
                }
                Some((SelectOperator::Colon(_), end)) => {
                    self.emit_flattened_index(inner, true, |s| {
                        s.str("(");
                        s.expression(end);
                        s.str(")");
                    });
                }
                Some((SelectOperator::PlusColon(_), width)) => {
                    self.emit_flattened_index(inner, false, |s| {
                        s.str("(");
                        s.expression(&x.expression);
                        s.str(")+(");
                        s.expression(width);
                        s.str(")");
                    });
                    self.str("-1");
                }
                Some((SelectOperator::MinusColon(_), _)) => {
                    self.emit_flattened_index(inner, true, |s| {
                        s.str("(");
                        s.expression(&x.expression);
                        s.str(")");
                    });
                }
                Some((SelectOperator::Step(_), step)) => {
                    self.str("((");
                    self.expression(&x.expression);
                    self.str(")+1)*(");
                    self.expression(step);
                    self.str(")");
                    self.emit_flattened_array_size(inner);
                    self.str("-1");
                }
            }
        }
        self.force_duplicated = false;
        self.r_bracket(&last_select.r_bracket);
    }

    /// Emits the flattened index of the element at `index` in the outer dimension.
    /// If `last` is true, the index points to the last element of the sub-array of the inner dimensions.
    fn emit_flattened_index<F: FnOnce(&mut Self)>(
        &mut self,
        inner: &[Expression],
        last: bool,
        index: F,
    ) {
        if inner.is_empty() {
            index(self);
            return;
        }

        self.str("(");
        index(self);
        if last {
            self.str("+1");
        }
        self.str(")");
        self.emit_flattened_array_size(inner);
        if last {
            self.str("-1");
        }
    }

    fn emit_flattened_array_size(&mut self, array_size: &[Expression]) {
        let force_duplicated = self.force_duplicated;
        self.force_duplicated = true;
        for x in array_size {
            self.str("*(");
            self.expression(x);
            self.str(")");
        }
        self.force_duplicated = force_duplicated;
    }

    fn emit_width(&mut self, exp: &Expression) {
        if let Some(factor) = exp.unwrap_factor() {
            self.factor(factor);
            self.str("-1:0");
        } else {
            self.str("(");
            self.expression(exp);
            self.str(")-1:0");
        }
    }

    fn emit_array(&mut self, array: &Array, flatten: bool) {
        self.l_bracket(&array.l_bracket);
        if flatten && !array.array_list.is_empty() {
            self.emit_array_expression(&array.expression);
            for x in &array.array_list {
                self.token(&x.comma.comma_token.replace("*"));
                self.emit_array_expression(&x.expression)
            }
        } else {
            self.expression(&array.expression);
            for x in &array.array_list {
                self.token(&x.comma.comma_token.replace("]["));
                self.expression(&x.expression);
            }
        }
        self.r_bracket(&array.r_bracket);
    }

    fn emit_array_expression(&mut self, exp: &Expression) {
        if let Some(factor) = exp.unwrap_factor() {
            self.factor(factor);
        } else {
            self.str("(");
            self.expression(exp);
            self.str(")");
        }
    }

    fn emit_expanded_modport_connections(&mut self) {
        let src_line = self.src_line;
        self.force_duplicated = true;
        self.aligner.disable_auto_finish();
        self.align_reset();

        for entry in self.modport_ports_table.as_mut().unwrap().drain() {
            self.clear_adjust_line();

            // emit interface instance
            self.duplicated_token(&entry.interface_name);
            self.space(1);
            self.duplicated_token(&entry.identifier);
            if !entry.array_size.is_empty() {
                self.space(1);
                for size in entry.array_size {
                    self.str(&format!("[{size}]"));
                }
            }
            self.space(1);
            self.str("();");
            self.newline();

            // emit connections
            for ports in entry.ports {
                self.str("always_comb begin");
                self.newline_push();
                for (i, port) in ports.ports.iter().enumerate() {
                    if i > 0 {
                        self.newline();
                    }
                    self.clear_adjust_line();
                    self.defines_begin(&port.defines);

                    let (lhs, rhs) = if matches!(port.direction, SymDirection::Input) {
                        (&port.interface_target, &port.identifier)
                    } else {
                        (&port.identifier, &port.interface_target)
                    };

                    self.align_start(align_kind::IDENTIFIER);
                    self.duplicated_token(lhs);
                    self.align_finish(align_kind::IDENTIFIER);

                    self.space(1);
                    self.str("=");
                    self.space(1);

                    self.align_start(align_kind::EXPRESSION);
                    self.duplicated_token(rhs);
                    self.align_finish(align_kind::EXPRESSION);
                    self.str(";");
                    self.defines_end(&port.defines);
                }
                self.newline_pop();
                self.str("end");
                self.newline();
                self.align_reset();
            }
        }

        self.aligner.enable_auto_finish();
        self.src_line = src_line;
        self.force_duplicated = false;
    }

    fn emit_inst(
        &mut self,
        header_token: &VerylToken,
        arg: &ComponentInstantiation,
        semicolon: &Semicolon,
    ) {
        let allow_missing_port =
            attribute_table::contains(&header_token.token, Attr::Allow(AllowItem::MissingPort));

        let (defined_ports, generic_map, symbol) =
            if let (Ok(symbol), _) = self.resolve_scoped_idnetifier(&arg.scoped_identifier) {
                match &symbol.found.kind {
                    SymbolKind::Module(x) if !allow_missing_port => {
                        (x.ports.clone(), vec![], (*symbol.found).clone())
                    }
                    SymbolKind::GenericInstance(x) => {
                        let base = symbol_table::get(x.base).unwrap();
                        match base.kind {
                            SymbolKind::Module(ref x) if !allow_missing_port => {
                                (x.ports.clone(), symbol.found.generic_maps(), base)
                            }
                            _ => (vec![], vec![], base),
                        }
                    }
                    _ => (vec![], vec![], (*symbol.found).clone()),
                }
            } else {
                unreachable!()
            };
        let connected_ports: Vec<_> = if let Some(ref x) = arg.component_instantiation_opt2 {
            if let Some(ref x) = x.inst_port.inst_port_opt {
                x.inst_port_list.as_ref().into()
            } else {
                vec![]
            }
        } else {
            vec![]
        };

        let modport_connections_table = ExpandModportConnectionsTable::create_from_inst_ports(
            &defined_ports,
            &connected_ports,
            &generic_map,
            &symbol.inner_namespace(),
        );
        self.modport_connections_tables
            .push(modport_connections_table);
        self.inst_module_namespace = Some(symbol.inner_namespace());

        let compact = attribute_table::is_format(&arg.identifier.first(), FormatItem::Compact);
        let single_line =
            arg.component_instantiation_opt2.is_none() && defined_ports.is_empty() || compact;

        // Wrap the inst body in `Doc::ForceFlat` so every internal
        // `newline_push` / `newline_pop` collapses to a space, keeping the
        // single-line form on one line regardless of `max_width`. The
        // `buf_*` helpers are no-ops outside `Mode::Build`.
        if single_line {
            self.buf_begin();
        }
        if single_line {
            self.align_start(align_kind::TYPE);
        }
        self.scoped_identifier(&arg.scoped_identifier);
        self.space(1);
        if single_line {
            self.align_finish(align_kind::TYPE);
        }

        if let Some(ref x) = arg.component_instantiation_opt1 {
            // Aligning a multi-line parameter construct on a single
            // logical line would push the identifier alignment column far
            // past where the inst name lands, so suppress alignment in
            // that case. Mode::Build still emits the actual text.
            if self.mode != Mode::Align || !single_line {
                self.inst_parameter(&x.inst_parameter);
            }
            self.space(1);
        }
        if single_line {
            self.align_start(align_kind::IDENTIFIER);
        }
        self.identifier(&arg.identifier);
        if single_line {
            self.align_finish(align_kind::IDENTIFIER);
        }
        if let Some(ref x) = arg.component_instantiation_opt0 {
            self.space(1);
            self.emit_array(&x.array, self.build_opt.flatten_array_interface);
        }
        self.space(1);

        if let Some(ref x) = arg.component_instantiation_opt2 {
            self.token_will_push(&x.inst_port.l_paren.l_paren_token.replace("("));
            self.newline_push();
            // Multi-line inst port body has its own intra-inst
            // alignment (`.port (value)`). Isolate from the outer
            // cross-inst IDENTIFIER alignment so sibling inst names
            // don't get padded to a port-name column.
            if !single_line {
                self.align_reset();
            }
            if let Some(ref x) = x.inst_port.inst_port_opt {
                self.inst_port_list(&x.inst_port_list);
            }
            self.emit_inst_unconnected_port(&defined_ports, &connected_ports, &generic_map);
            if !single_line {
                self.align_reset();
            }
            self.newline_pop();
            self.token(&x.inst_port.r_paren.r_paren_token.replace(")"));
        } else if !defined_ports.is_empty() {
            self.str("(");
            self.newline_push();
            if !single_line {
                self.align_reset();
            }
            self.emit_inst_unconnected_port(&defined_ports, &connected_ports, &generic_map);
            if !single_line {
                self.align_reset();
            }
            self.newline_pop();
            self.str(")");
        } else {
            self.str("()");
        }
        self.semicolon(semicolon);
        if single_line {
            let inner = self.buf_end_concat();
            self.emit_doc(doc::force_flat(inner));
        }

        self.modport_connections_tables.pop();
        self.inst_module_namespace = None;
    }

    fn emit_inst_param_port_item_assigned_by_name(&mut self, identifier: &Identifier) {
        self.align_start(align_kind::EXPRESSION);
        match self.resolve_generic_path(&identifier.into(), None) {
            (Ok(symbol), _) => {
                let context: SymbolContext = self.into();
                let text = symbol_string(
                    &identifier.identifier_token,
                    &symbol.found,
                    &symbol.found.namespace,
                    &symbol.full_path,
                    &symbol.generic_tables,
                    &context,
                    1,
                );
                self.duplicated_token(&identifier.identifier_token.replace(&text));
            }
            (Err(_), path) => {
                // literal provied by generic param
                let text = path.base_path(0).0[0].to_string();
                self.duplicated_token(&identifier.identifier_token.replace(&text));
            }
        }
        self.align_finish(align_kind::EXPRESSION);
    }

    fn emit_port_identifier(&mut self, identifier: &Identifier) {
        let symbol = symbol_table::resolve((identifier, self.inst_module_namespace.as_ref()))
            .ok()
            .map(|x| Rc::clone(&x.found));
        self.emit_identifier(identifier, symbol.as_deref());
    }

    fn emit_inst_unconnected_port(
        &mut self,
        defined_ports: &[Port],
        connected_ports: &Vec<&InstPortItem>,
        generic_map: &[GenericMap],
    ) {
        if defined_ports.is_empty() || defined_ports.len() == connected_ports.len() {
            return;
        }

        self.generic_map.push(generic_map.to_owned());

        let unconnected_ports = defined_ports.iter().filter(|x| {
            !connected_ports
                .iter()
                .any(|y| x.name() == y.identifier.identifier_token.token.text)
        });

        // Disable aligner auto finish based on line number
        // because line number of default values are not reliable
        self.aligner.disable_auto_finish();

        let src_line = self.src_line;
        for (i, port) in unconnected_ports.enumerate() {
            if i >= 1 || !connected_ports.is_empty() {
                self.str(",");
                self.newline();
            }

            let property = port.property();
            self.str(".");
            self.clear_adjust_line();
            self.align_start(align_kind::IDENTIFIER);
            self.token(&port.token);
            self.align_finish(align_kind::IDENTIFIER);
            self.space(1);
            self.str("(");
            self.align_start(align_kind::EXPRESSION);
            if let Some(x) = &property.default_value {
                self.expression(x);
            }

            // Create a dummy token from the last token in expression to add align information
            let token = self.last_token.as_ref().unwrap().replace("");
            self.duplicated_token(&token);

            self.align_finish(align_kind::EXPRESSION);
            self.str(")");
        }

        self.aligner.enable_auto_finish();

        self.src_line = src_line;
        self.generic_map.pop();
    }

    fn emit_connect_statement(&mut self, arg: &IdentifierStatement) -> bool {
        let (identifier, operator, expression) = {
            let IdentifierStatementGroup::Assignment(x) = &*arg.identifier_statement_group else {
                return false;
            };
            let AssignmentGroup::DiamondOperator(y) = &*x.assignment.assignment_group else {
                return false;
            };
            (
                &arg.expression_identifier,
                &y.diamond_operator,
                &x.assignment.expression,
            )
        };

        let token = identifier.identifier();
        let operation = connect_operation_table::get(&token.token).unwrap();

        let mut lhs_identifier = identifier.clone();
        if operation.is_lhs_instance() {
            // remove modport path
            lhs_identifier.expression_identifier_list0.pop();
        }
        let lhs_generic_map = {
            let symbol = symbol_table::resolve(lhs_identifier.as_ref()).unwrap();
            self.get_interface_generic_map(&symbol.found)
        };

        let assign_operator = if self.in_always_ff { "<=" } else { "=" };

        self.str("begin");
        self.newline_push();
        if let Some((ports, _)) = operation.get_ports_with_expression() {
            for (i, (port, _)) in ports.iter().enumerate() {
                if i > 0 {
                    self.newline();
                    self.force_duplicated = true;
                }

                self.align_start(align_kind::IDENTIFIER);
                self.emit_connect_expression_operand(&lhs_identifier, port);
                self.align_finish(align_kind::IDENTIFIER);

                self.space(1);
                self.token(&operator.diamond_operator_token.replace(assign_operator));
                self.space(1);

                let cast_emitted =
                    self.emit_cast_for_connect_operand(token, port, &lhs_generic_map, None, None);
                self.expression(expression);

                if cast_emitted {
                    self.str(")");
                }
                self.semicolon(&arg.semicolon);
            }

            self.force_duplicated = false;
        } else {
            let mut rhs_identifier = expression.unwrap_identifier().unwrap().clone();
            if operation.is_rhs_instance() {
                // remove modport path
                rhs_identifier.expression_identifier_list0.pop();
            }
            let rhs_generic_map = {
                let symbol = symbol_table::resolve(&rhs_identifier).unwrap();
                self.get_interface_generic_map(&symbol.found)
            };

            for (i, (lhs_symbol, lhs_direction, rhs_symbol, _)) in
                operation.get_connection_pairs().iter().enumerate()
            {
                if i > 0 {
                    self.newline();
                    self.force_duplicated = true;
                }

                self.align_start(align_kind::IDENTIFIER);
                let (target, target_map, driver, driver_map) =
                    if matches!(lhs_direction, SymDirection::Output) {
                        self.emit_connect_expression_operand(&lhs_identifier, lhs_symbol);
                        (&lhs_symbol, &lhs_generic_map, &rhs_symbol, &rhs_generic_map)
                    } else {
                        self.emit_connect_expression_operand(&rhs_identifier, rhs_symbol);
                        (&rhs_symbol, &rhs_generic_map, &lhs_symbol, &lhs_generic_map)
                    };
                self.align_finish(align_kind::IDENTIFIER);

                self.space(1);
                self.token(&operator.diamond_operator_token.replace(assign_operator));
                self.space(1);

                let cast_emitted = self.emit_cast_for_connect_operand(
                    token,
                    target,
                    target_map,
                    Some(driver),
                    Some(driver_map),
                );
                if matches!(lhs_direction, SymDirection::Input) {
                    self.emit_connect_expression_operand(&lhs_identifier, lhs_symbol);
                } else {
                    self.emit_connect_expression_operand(&rhs_identifier, rhs_symbol);
                }

                if cast_emitted {
                    self.str(")");
                }
                self.semicolon(&arg.semicolon);
            }

            self.force_duplicated = false;
        }
        self.newline_pop();
        self.str("end");

        true
    }

    fn get_interface_generic_map(&self, symbol: &Symbol) -> Vec<GenericMap> {
        match &symbol.kind {
            SymbolKind::Port(x) => {
                if let Some(x) = x.r#type.get_user_defined()
                    && let (Ok(symbol), _) =
                        self.resolve_generic_path(&x.path, Some(&symbol.namespace))
                {
                    // symbol for interface is parent symbol because
                    // resolved symbol is for modport
                    let parent = symbol.found.get_parent().unwrap();
                    return parent.generic_maps();
                }
            }
            SymbolKind::Instance(x) => {
                if let (Ok(symbol), _) =
                    self.resolve_generic_path(&x.type_name, Some(&symbol.namespace))
                {
                    return symbol.found.generic_maps();
                }
            }
            _ => {}
        }

        vec![]
    }

    fn emit_connect_expression_operand(
        &mut self,
        identifier: &ExpressionIdentifier,
        member: &Symbol,
    ) {
        let port_identifier = identifier.scoped_identifier.identifier();

        let mut expanded_modport = None;
        if let Some(table) = self.modport_ports_table.as_ref() {
            expanded_modport = table.get_modport_member(&port_identifier.token, &member.token, &[]);
        }

        if let Some(expanded_modport) = expanded_modport {
            let text = expanded_modport.identifier.to_string();
            self.veryl_token(&port_identifier.replace(&text));
        } else {
            self.expression_identifier(identifier);
            self.emit_connect_operand_member_identifier(member);
        };
    }

    fn emit_connect_hierarchical_operand(
        &mut self,
        identifier: &HierarchicalIdentifier,
        member: &Symbol,
    ) {
        let port_identifier = &identifier.identifier.identifier_token;

        let mut expanded_modport = None;
        if let Some(table) = self.modport_ports_table.as_ref() {
            expanded_modport = table.get_modport_member(&port_identifier.token, &member.token, &[]);
        }

        if let Some(expanded_modport) = expanded_modport {
            let text = expanded_modport.identifier.to_string();
            self.veryl_token(&port_identifier.replace(&text));
        } else {
            self.hierarchical_identifier(identifier);
            self.emit_connect_operand_member_identifier(member);
        };
    }

    fn emit_connect_operand_member_identifier(&mut self, symbol: &Symbol) {
        let last_token = self.last_token.as_ref().unwrap();
        let member_token = last_token.replace(&format!(".{}", symbol.token));
        self.duplicated_token(&member_token);
    }

    fn emit_cast_for_connect_operand(
        &mut self,
        token: &VerylToken,
        target: &Symbol,
        target_map: &[GenericMap],
        driver: Option<&Symbol>,
        driver_map: Option<&Vec<GenericMap>>,
    ) -> bool {
        fn get_type_symbol(
            symbol: &Symbol,
            map: &[GenericMap],
        ) -> Option<(Symbol, Vec<SymbolId>, GenericTables, Vec<GenericMap>)> {
            // A cast to the named type would not fit a packed or unpacked array of it.
            let r#type = symbol.kind.get_type()?;
            if !r#type.width.is_empty() || !r#type.array.is_empty() {
                return None;
            }

            let user_defined = r#type.get_user_defined()?;
            let mut map = map.to_vec();
            map.extend(symbol_table::mixin_member_map(symbol.id, &map));
            let (type_symbol, _) = resolve_generic_path(
                &user_defined.path,
                scope::intern_namespace(&symbol.namespace),
                &symbol.namespace.define_context,
                Some(&map),
                None,
            );
            type_symbol.ok().map(|x| {
                (
                    (*x.found).clone(),
                    x.full_path.clone(),
                    x.generic_tables.clone(),
                    map,
                )
            })
        }

        let Some((target_type, target_path, target_tables, target_map)) =
            get_type_symbol(target, target_map)
        else {
            return false;
        };

        if let (Some(driver), Some(driver_map)) = (driver, driver_map)
            && let Some((driver_type, _, _, _)) = get_type_symbol(driver, driver_map)
            && target_type.id == driver_type.id
        {
            return false;
        }

        let context = SymbolContext {
            project_name: self.project_name,
            build_opt: self.build_opt.clone(),
            in_import: false,
            in_direction_modport: false,
            emit_package_prefix: false,
            generic_map: target_map,
            bound_namespace: self.bound_namespace.clone(),
        };
        let text = symbol_string(
            token,
            &target_type,
            &target_type.namespace,
            &target_path,
            &target_tables,
            &context,
            1,
        );
        self.str(&text);
        self.str("'(");

        true
    }

    fn emit_global_functions(&mut self, component_symbol: &Symbol) {
        let Some(func_paths) = symbol_table::get_reference_functions(component_symbol.id) else {
            unreachable!()
        };
        if func_paths.is_empty() {
            return;
        }

        let src_line = self.src_line;
        self.bound_namespace = Some(component_symbol.inner_namespace());
        if let Some(generic_inst) = self.current_generic_instance() {
            self.bound_symbol = Some(generic_inst);
        } else {
            self.bound_symbol = Some(component_symbol.id);
        }

        let mut emitted_functions = Vec::new();
        for path in &func_paths {
            self.emit_global_function(path, &mut emitted_functions);
        }

        self.bound_namespace = None;
        self.bound_symbol = None;
        self.src_line = src_line;
    }

    fn emit_global_function(
        &mut self,
        path: &GenericSymbolPath,
        emitted_functions: &mut Vec<SymbolId>,
    ) {
        let (Ok(func_symbol), _) = self.resolve_generic_path(path, None) else {
            return;
        };

        if !func_symbol.found.is_global_function() {
            return;
        }

        let (func_id, definition, generic_map) = match &func_symbol.found.kind {
            SymbolKind::Function(x) => (func_symbol.found.id, x.definition, vec![]),
            SymbolKind::GenericInstance(x) => {
                if let Some(base_symbol) = symbol_table::get(x.base)
                    && let SymbolKind::Function(base_func) = &base_symbol.kind
                {
                    let maps = func_symbol.found.generic_maps();
                    (base_symbol.id, base_func.definition, maps)
                } else {
                    return;
                }
            }
            _ => return,
        };

        if emitted_functions.is_empty() {
            self.newline();
        }

        if emitted_functions.contains(&func_id) {
            // The given function has already been emitted.
            // Nothing to do.
            return;
        }
        emitted_functions.push(func_id);

        if let Some(func_paths) = &symbol_table::get_reference_functions(func_id) {
            self.generic_map.push(generic_map);
            for func_path in func_paths {
                self.emit_global_function(func_path, emitted_functions);
            }
            self.generic_map.pop();
        }

        let definition = definition_table::get(definition.unwrap()).unwrap();
        let Definition::Function(definition) = definition.as_ref() else {
            unreachable!();
        };

        self.newline();
        self.clear_adjust_line();
        self.function_declaration(definition);
    }

    fn emit_function_call(
        &mut self,
        identifier: &ExpressionIdentifier,
        function_call: &FunctionCall,
    ) {
        let (defined_ports, generic_map, namespace) = {
            let symbol =
                if let (Ok(symbol), _) = self.resolve_generic_path(&identifier.into(), None) {
                    Rc::clone(&symbol.found)
                } else if let (Ok(symbol), _) =
                    self.resolve_scoped_idnetifier(&identifier.scoped_identifier)
                    && let SymbolKind::Port(port) = &symbol.found.kind
                    && port.direction == SymDirection::Interface
                {
                    Rc::clone(&symbol.found)
                } else {
                    unreachable!()
                };

            match &symbol.kind {
                SymbolKind::Function(x) => (x.ports.clone(), Vec::new(), symbol.namespace.clone()),
                SymbolKind::ModportFunctionMember(x) => {
                    let symbol = symbol_table::get(x.function).unwrap();
                    let SymbolKind::Function(x) = symbol.kind else {
                        unreachable!();
                    };
                    (x.ports.clone(), Vec::new(), symbol.namespace)
                }
                SymbolKind::GenericInstance(x) => {
                    let base = symbol_table::get(x.base).unwrap();
                    match base.kind {
                        SymbolKind::Function(ref x) => {
                            (x.ports.clone(), symbol.generic_maps(), base.namespace)
                        }
                        _ => (Vec::new(), Vec::new(), base.namespace),
                    }
                }
                _ => (Vec::new(), Vec::new(), symbol.namespace.clone()),
            }
        };

        let in_named_argument = if let Some(ref x) = function_call.function_call_opt {
            let list: Vec<_> = x.argument_list.as_ref().into();
            list.iter().any(|x| x.argument_item_opt.is_some())
        } else {
            false
        };

        self.in_named_argument.push(in_named_argument);
        if in_named_argument {
            self.token_will_push(&function_call.l_paren.l_paren_token);
            self.newline_push();
            self.align_reset();
        } else {
            self.group_begin();
            self.l_paren(&function_call.l_paren);
            self.group_nest_begin();
            self.soft_break();
        }
        let n_args = if let Some(ref x) = function_call.function_call_opt {
            let modport_connections_table =
                ExpandModportConnectionsTable::create_from_argument_list(
                    &defined_ports,
                    &x.argument_list,
                    &generic_map,
                    &namespace,
                );
            self.modport_connections_tables
                .push(modport_connections_table);
            self.argument_list(&x.argument_list);
            1 + x.argument_list.argument_list_list.len()
        } else {
            0
        };

        self.generic_map.push(generic_map);

        let unconnected_ports = defined_ports.iter().skip(n_args);
        for (i, port) in unconnected_ports.enumerate() {
            if i >= 1 || n_args >= 1 {
                self.str(",");
                self.soft_line();
            }

            let property = port.property();
            self.expression(&property.default_value.unwrap());
        }

        self.generic_map.pop();
        if in_named_argument {
            self.newline_pop();
            self.r_paren(&function_call.r_paren);
        } else {
            self.group_nest_end();
            self.soft_break();
            self.r_paren(&function_call.r_paren);
            self.group_end();
        }
        self.in_named_argument.pop();
        self.modport_connections_tables.pop();
    }

    fn emit_argument_item(&mut self, arg: &ArgumentItem, port_index: usize) {
        let modport_entry =
            if let Some(identifier) = arg.argument_expression.expression.unwrap_identifier() {
                if let Some(table) = self.modport_connections_tables.last_mut() {
                    if arg.argument_item_opt.is_some() {
                        table.remove(identifier.identifier())
                    } else {
                        table.pop_front(port_index)
                    }
                } else {
                    None
                }
            } else {
                None
            };

        if let Some(x) = modport_entry {
            let src_line = self.src_line;
            self.aligner.disable_auto_finish();
            self.clear_adjust_line();

            let connections: Vec<_> = x
                .connections
                .iter()
                .flat_map(|x| x.connections.iter())
                .collect();
            let last = connections.len().saturating_sub(1);
            for (i, connection) in connections.iter().enumerate() {
                if i > 0 {
                    // A directive needs a line of its own even where the
                    // arguments would otherwise be packed onto one line.
                    if *self.in_named_argument.last().unwrap()
                        || !connection.defines.is_empty()
                        || !connections[i - 1].defines.is_empty()
                    {
                        self.newline();
                    } else {
                        self.space(1);
                    }
                }
                self.defines_begin(&connection.defines);

                if arg.argument_item_opt.is_some() {
                    self.str(".");
                    self.align_start(align_kind::IDENTIFIER);
                    self.duplicated_token(&connection.port_target);
                    self.align_finish(align_kind::IDENTIFIER);
                    self.space(1);

                    self.str("(");
                    self.align_start(align_kind::EXPRESSION);
                    self.duplicated_token(&connection.interface_target);
                    self.align_finish(align_kind::EXPRESSION);
                    self.str(")");
                } else {
                    self.duplicated_token(&connection.interface_target);
                }

                if i != last {
                    self.str(",");
                }
                self.defines_end(&connection.defines);
                self.clear_adjust_line();
            }

            self.aligner.enable_auto_finish();
            self.src_line = src_line;
        } else if let Some(ref x) = arg.argument_item_opt {
            self.str(".");
            self.align_start(align_kind::IDENTIFIER);
            // Directly emittion because named argument can't be resolved and emitted by symbol_string
            let token = VerylToken::new(arg.argument_expression.expression.first());
            self.token(&token);
            self.align_finish(align_kind::IDENTIFIER);
            self.space(1);
            self.str("(");
            self.align_start(align_kind::EXPRESSION);
            self.expression(&x.expression);
            self.align_finish(align_kind::EXPRESSION);
            self.str(")");
        } else {
            self.argument_expression(&arg.argument_expression);
        }
    }

    fn emit_imports_in_interface(&mut self, import_declarations: &[ImportDeclaration]) {
        if import_declarations.is_empty() {
            return;
        }

        for (i, x) in import_declarations.iter().enumerate() {
            if i != 0 {
                self.newline();
            }
            self.emit_import_declaration(x, true);
        }
    }

    fn emit_interface_body(
        &mut self,
        arg: &InterfaceDeclaration,
        symbol: &Symbol,
        import_declarations: &[ImportDeclaration],
        in_mixin: bool,
    ) {
        let emit_bodies = !arg.interface_declaration_list.is_empty();
        let emit_imports = !import_declarations.is_empty() && !symbol.kind.has_parameters();

        // The typedefs come first, and `newline_list(0)` opens the indented body
        // just as `newline_push` does, so they open it themselves when present.
        let n_typedefs = if in_mixin {
            0
        } else {
            self.emit_generic_type_typedefs(symbol)
        };
        let push_indent = !in_mixin && (emit_bodies || emit_imports || n_typedefs != 0);

        if push_indent && n_typedefs == 0 {
            self.newline_push();
        }
        if n_typedefs != 0 && (emit_imports || emit_bodies) {
            self.newline();
        }

        if emit_imports {
            self.emit_imports_in_interface(import_declarations);
            self.clear_adjust_line();
        }

        for (i, x) in arg.interface_declaration_list.iter().enumerate() {
            if i != 0 {
                self.newline();
            }
            self.interface_group(&x.interface_group);
        }
        self.emit_global_functions(symbol);

        if push_indent {
            self.newline_pop();
        } else if !in_mixin {
            self.newline();
        }
    }

    fn emit_mixin_interface(&mut self, source_symbol: &Symbol, source_path: &GenericSymbolPath) {
        let (source_id, source_def, has_mixin_sources) = match &source_symbol.kind {
            SymbolKind::Interface(x) => (
                source_symbol.id,
                x.definition,
                source_symbol.kind.has_mixin_sources(),
            ),
            SymbolKind::GenericInstance(x) => {
                if let Some(base) = symbol_table::get(x.base)
                    && let SymbolKind::Interface(x) = &base.kind
                {
                    (base.id, x.definition, base.kind.has_mixin_sources())
                } else {
                    unreachable!()
                }
            }
            _ => unreachable!(),
        };

        if has_mixin_sources {
            // Skip a mixin source that has mixin sources to avoid infinite recursion on
            // self/cyclic mixin.
            // TODO: this relies on nested mixin being unsupported; once it is
            // supported, the mixin tree must be traversed to detect cycles instead.
            return;
        }

        let source_def = definition_table::get(source_def.unwrap()).unwrap();
        let Definition::Interface(source_def) = source_def.as_ref() else {
            unreachable!();
        };

        let source_map_valid = {
            let mut maps = source_path.to_generic_maps();
            if let Some(mut map) = maps.pop() {
                if matches!(source_symbol.kind, SymbolKind::GenericInstance(_)) {
                    map.id = Some(source_symbol.id);
                }
                self.push_generic_map(map);
                true
            } else {
                false
            }
        };

        let src_line = self.src_line;
        let emit_package_prefix = self.emit_package_prefix;
        self.emit_package_prefix = true;
        self.clear_adjust_line();

        let source_symbol = symbol_table::get(source_id).unwrap();
        self.emit_interface_body(source_def, &source_symbol, &[], true);

        if source_map_valid {
            self.pop_generic_map();
        }

        self.src_line = src_line;
        self.emit_package_prefix = emit_package_prefix;
        self.align_reset();
    }

    fn get_inline_function(&self, identifier: &ExpressionIdentifier) -> Option<Rc<Symbol>> {
        let symbol = if let (Ok(symbol), _) = self.resolve_generic_path(&identifier.into(), None) {
            symbol
        } else {
            symbol_table::resolve(identifier).ok()?
        };
        // A function reached through an instance has the namespace of the instance's interface,
        // so get the function from the symbol table to refer to the interface declaring it.
        let symbol = match &symbol.found.kind {
            SymbolKind::Function(_) => Rc::new(symbol_table::get(symbol.found.id)?),
            SymbolKind::ModportFunctionMember(x) => Rc::new(symbol_table::get(x.function)?),
            _ => return None,
        };
        attribute_table::contains(&symbol.token, Attr::Inline).then_some(symbol)
    }

    /// Returns the generic map of `interface` declaring the inlined function
    /// reached through the interface `found` which mixes `interface` in.
    fn get_mixin_source_map(
        found: &Symbol,
        map: GenericMap,
        interface: &Symbol,
    ) -> Option<GenericMap> {
        let base = match &found.kind {
            SymbolKind::Interface(_) => found.clone(),
            SymbolKind::GenericInstance(x) => symbol_table::get(x.base)?,
            _ => return None,
        };
        if base.id == interface.id {
            return Some(map);
        }

        let maps = vec![map];
        for source in base.kind.get_mixin_sources() {
            let (scope, define_context) = scope::token_scope(source.paths[0].base.id)?;
            let (Ok(source_symbol), source_path) =
                resolve_generic_path(source, scope, &define_context, Some(&maps), None)
            else {
                continue;
            };
            match &source_symbol.found.kind {
                SymbolKind::Interface(_) if source_symbol.found.id == interface.id => {
                    return Some(GenericMap::default());
                }
                SymbolKind::GenericInstance(x) if x.base == interface.id => {
                    let mut map = source_path.to_generic_maps().pop()?;
                    map.id = Some(source_symbol.found.id);
                    return Some(map);
                }
                _ => {}
            }
        }

        None
    }

    /// Returns the generic map of `interface` referred by `identifier` like `a_if` of `a_if.f()`
    fn get_inline_interface_map(
        &self,
        identifier: &ExpressionIdentifier,
        interface: &Symbol,
    ) -> Option<GenericMap> {
        let symbol = symbol_table::resolve(identifier).ok()?;
        let mut path = match &symbol.found.kind {
            SymbolKind::Port(x) => match &x.r#type.kind {
                TypeKind::UserDefined(x) => x.path.clone(),
                _ => return None,
            },
            SymbolKind::Instance(x) => x.type_name.clone(),
            _ => return None,
        };

        while !path.paths.is_empty() {
            let (Ok(found), _) = self.resolve_generic_path(&path, Some(&symbol.found.namespace))
            else {
                return None;
            };
            match &found.found.kind {
                SymbolKind::Interface(_) => {
                    return Self::get_mixin_source_map(
                        &found.found,
                        GenericMap::default(),
                        interface,
                    );
                }
                SymbolKind::GenericInstance(_) => {
                    let map = found.found.generic_maps().pop()?;
                    return Self::get_mixin_source_map(&found.found, map, interface);
                }
                // `a_if: modport InterfaceA::slave`
                SymbolKind::Modport(_) => {
                    path.paths.pop();
                }
                _ => return None,
            }
        }

        None
    }

    /// Returns the generic map of `interface` declaring the inlined function
    /// if it is called inside another interface which mixes `interface` in.
    fn get_caller_interface_map(
        &self,
        identifier: &ExpressionIdentifier,
        interface: &Symbol,
    ) -> Option<GenericMap> {
        // A function reached through a mixin has the namespace of the interface mixing it in.
        let caller = symbol_table::resolve(identifier).ok()?.found.get_parent()?;
        if caller.id == interface.id {
            return None;
        }

        let map = self.get_current_interface_map(&caller);
        let found = map
            .id
            .and_then(symbol_table::get)
            .unwrap_or_else(|| (*caller).clone());
        Self::get_mixin_source_map(&found, map, interface)
    }

    /// Returns the generic map of the given interface which is currently emitted
    fn get_current_interface_map(&self, interface: &Symbol) -> GenericMap {
        // The map of the function being emitted may be pushed above the map of the interface
        self.generic_map
            .iter()
            .rev()
            .flatten()
            .find(|x| {
                x.id.and_then(symbol_table::get).is_some_and(
                    |x| matches!(&x.kind, SymbolKind::GenericInstance(x) if x.base == interface.id),
                )
            })
            .cloned()
            .unwrap_or_default()
    }

    fn inline_types_package_name(&mut self, interface: &Symbol, map: &GenericMap) -> String {
        let name = if map.generic() {
            let name = map.name(true, self.build_opt.hashed_mangled_name);
            let name = if self.build_opt.omit_project_prefix {
                let project_name = format!("{}_", self.project_name.unwrap());
                name.strip_prefix(&project_name)
                    .map(|x| x.to_string())
                    .unwrap_or(name)
            } else {
                name
            };
            name.replace("$std_", "__std_")
        } else {
            let context: SymbolContext = self.into();
            format!(
                "{}__{}",
                namespace_string(&interface.namespace, &GenericTables::default(), &context),
                interface.token
            )
        };
        format!("{name}__inline_types")
    }

    /// Emits the call of an `#[inline]` function as its expression.
    /// Returns false if the given function is not an `#[inline]` function.
    fn emit_inline_function_call(&mut self, identifier: &ExpressionIdentifier) -> bool {
        let Some(function) = self.get_inline_function(identifier) else {
            return false;
        };
        let Some(interface) = function.get_parent() else {
            return false;
        };
        let Some(expression) = get_inline_expression(&function) else {
            return false;
        };

        let (prefix, map) = if let Some(last) = identifier.expression_identifier_list0.last() {
            let mut prefix = identifier.clone();
            prefix.expression_identifier_list0.pop();
            let Some(map) = self.get_inline_interface_map(&prefix, &interface) else {
                return false;
            };
            (Some((prefix, *last.dot.clone())), Some(map))
        } else if let Some(context) = self.inline_contexts.last() {
            // nested call in an inlined expression
            let map = self.get_caller_interface_map(identifier, &interface);
            (context.prefix.clone(), map)
        } else {
            // call inside the interface
            (None, self.get_caller_interface_map(identifier, &interface))
        };

        let current_map = map
            .clone()
            .unwrap_or_else(|| self.get_current_interface_map(&interface));
        let package = self.inline_types_package_name(&interface, &current_map);
        self.str(&format!("{package}::{}_ret_t'(", function.token));

        let map_pushed = map.is_some();
        if let Some(map) = map {
            self.push_generic_map(map);
        }

        let src_line = self.src_line;
        let emit_package_prefix = self.emit_package_prefix;
        self.emit_package_prefix = true;
        self.clear_adjust_line();
        self.inline_contexts.push(InlineContext {
            interface: interface.inner_namespace(),
            prefix,
        });

        self.expression(&expression);

        self.inline_contexts.pop();
        self.src_line = src_line;
        self.emit_package_prefix = emit_package_prefix;

        if map_pushed {
            self.pop_generic_map();
        }

        self.str(")");
        true
    }

    /// Returns the identifier prefixed by the interface identifier of the call site
    /// if `arg` refers to a member of the interface in an inlined expression.
    fn get_inline_member_identifier(
        &self,
        arg: &ExpressionIdentifier,
    ) -> Option<ExpressionIdentifier> {
        let context = self.inline_contexts.last()?;
        let (prefix, dot) = context.prefix.as_ref()?;

        let symbol = symbol_table::resolve(arg.scoped_identifier.as_ref()).ok()?;
        let is_member = matches!(
            symbol.found.kind,
            SymbolKind::Variable(_) | SymbolKind::Function(_)
        ) && symbol.found.namespace.matched(&context.interface);
        if !is_member {
            return None;
        }

        let mut ret = prefix.clone();
        ret.expression_identifier_list0
            .push(ExpressionIdentifierList0 {
                dot: Box::new(dot.clone()),
                identifier: Box::new(Identifier {
                    identifier_token: arg.identifier().clone(),
                }),
                expression_identifier_list0_list: arg
                    .expression_identifier_list
                    .iter()
                    .map(|x| ExpressionIdentifierList0List {
                        select: x.select.clone(),
                    })
                    .collect(),
            });
        ret.expression_identifier_list0
            .extend(arg.expression_identifier_list0.iter().cloned());
        Some(ret)
    }

    fn emit_inline_types_package(
        &mut self,
        arg: &InterfaceDeclaration,
        interface: &Symbol,
        map: &GenericMap,
    ) {
        let functions = collect_inline_functions(arg);
        if functions.is_empty() {
            return;
        }

        // Emit the blank line before the interface ahead of the package
        self.consume_adjust_line(&arg.interface.interface_token.token);

        let name = self.inline_types_package_name(interface, map);
        self.str(&format!("package {name};"));
        self.newline_push();

        let src_line = self.src_line;
        let emit_package_prefix = self.emit_package_prefix;
        self.emit_package_prefix = true;
        for (i, function) in functions.iter().enumerate() {
            let Some(ret) = &function.function_declaration_opt1 else {
                continue;
            };
            if i != 0 {
                self.newline();
            }
            self.clear_adjust_line();
            self.str("typedef ");
            self.emit_scalar_type(&ret.scalar_type, false);
            self.str(&format!(" {}_ret_t;", function.identifier.identifier_token));
        }
        self.src_line = src_line;
        self.emit_package_prefix = emit_package_prefix;

        self.newline_pop();
        self.str("endpackage");
        self.newline();
        self.clear_adjust_line();
    }

    fn emit_modport_default_member(&mut self, arg: &ModportDeclaration) {
        if let Ok(symbol) = symbol_table::resolve(arg.identifier.as_ref()) {
            if let SymbolKind::Modport(x) = &symbol.found.kind {
                // Generated members have no source position, so their guards come
                // from the declarations they were generated from.
                let members: Vec<_> = x
                    .members
                    .iter()
                    .filter_map(|id| {
                        let symbol = symbol_table::get(*id)?;
                        if !matches!(symbol.token.source, TokenSource::Generated(_)) {
                            return None;
                        }
                        let direction = match symbol.kind {
                            SymbolKind::ModportVariableMember(ref x) => x.direction,
                            SymbolKind::ModportFunctionMember(_) => SymDirection::Import,
                            _ => return None,
                        };
                        let defines = symbol_table::modport_member_conditions(&symbol);
                        Some((symbol, direction, defines))
                    })
                    .collect();
                // Each member carries its comma inside its own guard so the comma
                // vanishes with it. The last member has no comma to vanish, so a
                // guarded one there is rejected in `link_modports` instead.
                let last = members.len().saturating_sub(1);
                let token = &arg
                    .modport_declaration_opt0
                    .as_ref()
                    .unwrap()
                    .dot_dot
                    .dot_dot_token;

                for (n, (symbol, direction, defines)) in members.iter().enumerate() {
                    let has_prev = n != 0 || arg.modport_declaration_opt.is_some();

                    if has_prev {
                        if n == 0 {
                            self.str(",");
                        }
                        self.newline();
                    }

                    self.defines_begin(defines);
                    self.align_start(align_kind::DIRECTION);
                    self.duplicated_token(&token.replace(&direction.to_string()));
                    self.align_finish(align_kind::DIRECTION);
                    self.space(1);
                    self.align_start(align_kind::IDENTIFIER);
                    self.duplicated_token(&token.replace(&symbol.token.text.to_string()));
                    self.align_finish(align_kind::IDENTIFIER);
                    if n != last {
                        self.str(",");
                    }
                    self.defines_end(defines);
                }
            } else {
                unreachable!();
            }
        }
    }

    /// SystemVerilog has no cast to an unnamed type, so a cast through a `type`
    /// bound generic parameter or `gen` declaration names the `typedef` emitted
    /// for it instead of expanding into the type itself.
    /// (refs: veryl-lang/veryl#3479)
    fn casting_user_defined_type(&mut self, arg: &UserDefinedType) {
        let (result, path) = self.resolve_scoped_idnetifier(&arg.scoped_identifier);
        if result.is_err() && is_anonymous_type(&path) {
            let identifier_token = arg.scoped_identifier.identifier().clone();
            self.identifier(&Identifier { identifier_token });
        } else {
            self.user_defined_type(arg);
        }
    }

    /// The SystemVerilog spelling of the anonymous type bound to `name` in the
    /// generic map of the scope being emitted, for the `typedef` naming it, or
    /// `None` if nothing is bound to it, or what is bound already has a name.
    fn anonymous_type_string(&self, name: StrId) -> Option<String> {
        let map = self.generic_map.last().and_then(|x| x.last())?;
        let path = map.map.get(&name)?;
        if !is_anonymous_type(path) {
            return None;
        }

        let Literal::Type(x) = path.to_literal().unwrap() else {
            unreachable!("`is_anonymous_type` has already matched the type literal");
        };

        let mut ret = x.to_sv_string();
        if let GenericSymbolPathKind::VariableType(width) = &path.kind
            && !width.is_empty()
        {
            ret.push(' ');
            for w in width {
                ret.push_str(&format!("[{w}-1:0]"));
            }
        }

        Some(ret)
    }

    /// The type a `gen` declaration names with a `typedef`, or `None` when it
    /// declares a value, or a type which already has a name of its own.
    fn gen_declaration_type(&self, arg: &GenDeclaration) -> Option<String> {
        if !matches!(
            arg.gen_declaration_group.as_ref(),
            GenDeclarationGroup::Type(_)
        ) {
            return None;
        }

        // A `gen` declaration takes part in the generic map of its scope, under
        // the name it declares, just as a generic parameter does.
        self.anonymous_type_string(arg.identifier.identifier_token.token.text)
    }

    /// Emits one `typedef` per `type` bound generic parameter of the generic
    /// instance being emitted, in declaration order, at the head of its body,
    /// and answers how many it wrote. A parameter bound to a type which already
    /// has a name needs none.
    fn emit_generic_type_typedefs(&mut self, symbol: &Symbol) -> usize {
        let typedefs: Vec<_> = symbol
            .generic_parameters()
            .iter()
            .filter_map(|(name, _)| {
                let r#type = self.anonymous_type_string(*name)?;
                Some(format!("typedef {type} {name};"))
            })
            .collect();

        for (i, x) in typedefs.iter().enumerate() {
            self.newline_list(i);
            self.str(x);
        }

        typedefs.len()
    }

    fn resolve_scoped_idnetifier(
        &self,
        arg: &ScopedIdentifier,
    ) -> (Result<Rc<ResolveResult>, ResolveError>, GenericSymbolPath) {
        let path: GenericSymbolPath = arg.into();

        // Generic arguments are seen from the caller namespace, other names from
        // where they are written.
        let is_generic_arg = self.generic_map.last().is_some_and(|maps| {
            maps.iter()
                .any(|x| x.argument(&path.paths[0].base).is_some())
        });
        let namespace = self.bound_namespace.as_ref().filter(|_| is_generic_arg);
        self.resolve_generic_path(&path, namespace)
    }

    fn resolve_generic_path(
        &self,
        path: &GenericSymbolPath,
        namespace: Option<&Namespace>,
    ) -> (Result<Rc<ResolveResult>, ResolveError>, GenericSymbolPath) {
        let generic_map = self.generic_map.last();
        if let Some(namespace) = namespace {
            resolve_generic_path(
                path,
                scope::intern_namespace(namespace),
                &namespace.define_context,
                generic_map,
                self.bound_namespace.as_ref(),
            )
        } else {
            let (scope, define_context) = scope::token_scope(path.paths[0].base.id).unwrap();
            resolve_generic_path(
                path,
                scope,
                &define_context,
                generic_map,
                self.bound_namespace.as_ref(),
            )
        }
    }

    fn push_resolved_identifier(&mut self, x: &str) {
        if let Some(identifier) = self.resolved_identifier.last_mut() {
            identifier.push_str(x);
        }
    }

    fn current_generic_instance(&self) -> Option<SymbolId> {
        if let Some(maps) = self.generic_map.last()
            && let Some(map) = maps.last()
        {
            map.id
        } else {
            None
        }
    }

    fn get_generic_maps(&self, symbol: &Symbol) -> Vec<GenericMap> {
        let is_global_func = symbol.is_global_function();

        let associated_component = if is_global_func {
            self.bound_symbol
        } else {
            self.current_generic_instance()
        };

        // The given symbol is a top level symbol or
        // the parent symbol is a non generic object.
        if associated_component.is_none() {
            return symbol.generic_maps();
        }

        let associated_component = associated_component.unwrap();
        symbol
            .generic_maps()
            .into_iter()
            .filter(|x| {
                if let Some(id) = x.id {
                    let symbol = symbol_table::get(id).unwrap();
                    let SymbolKind::GenericInstance(inst) = &symbol.kind else {
                        unreachable!();
                    };

                    if inst.affiliation_symbols.contains(&associated_component) {
                        true
                    } else if let Some(associated_symbol) = symbol_table::get(associated_component)
                        && let SymbolKind::GenericInstance(associated_inst) = associated_symbol.kind
                    {
                        inst.affiliation_symbols.contains(&associated_inst.base)
                    } else {
                        false
                    }
                } else {
                    true
                }
            })
            .collect()
    }

    fn push_generic_map(&mut self, map: GenericMap) {
        if let Some(maps) = self.generic_map.last_mut() {
            maps.push(map);
        } else {
            self.generic_map.push(vec![map]);
        }
    }

    fn get_generic_map(&self) -> Vec<GenericMap> {
        if let Some(map) = self.generic_map.last() {
            map.clone()
        } else {
            vec![]
        }
    }

    fn pop_generic_map(&mut self) {
        if let Some(maps) = self.generic_map.last_mut() {
            maps.pop();
        }
    }

    fn emit_generic_instance_name_comment(&mut self, generic_map: &GenericMap) {
        if generic_map.generic() && self.build_opt.hashed_mangled_name {
            let name = generic_map.name(false, false);
            self.str(&format!("// {name}"));
            self.newline();
        }
    }

    fn emit_generic_instance_name(
        &mut self,
        token: &VerylToken,
        generic_map: &GenericMap,
        omit_project_prefix: bool,
    ) {
        let name = generic_map.name(true, self.build_opt.hashed_mangled_name);
        let name = if self.build_opt.omit_project_prefix || omit_project_prefix {
            let project_name = format!("{}_", self.project_name.unwrap());
            if let Some(x) = name.strip_prefix(&project_name) {
                x
            } else {
                &name
            }
        } else {
            &name
        };
        let name = name.replace("$std_", "__std_");

        self.token(&token.replace(&name));
    }
}

impl VerylWalker for Emitter {
    /// Semantic action for non-terminal 'VerylToken'
    fn veryl_token(&mut self, arg: &VerylToken) {
        self.token(arg);
    }

    /// Semantic action for non-terminal 'Based'
    fn based(&mut self, arg: &Based) {
        let token = &arg.based_token;
        let text = token.to_string();
        let (width, tail) = text.split_once('\'').unwrap();

        if width.is_empty() {
            // Skip the optional signed marker (`'sd3`); the lexer allows it
            // together with an omitted width.
            let signed = &tail[0..1] == "s";
            let tail = if signed { &tail[1..] } else { tail };
            let s = if signed { "s" } else { "" };
            let base = &tail[0..1];
            let base_num = match base {
                "b" => 2,
                "o" => 8,
                "d" => 10,
                "h" => 16,
                _ => unreachable!(),
            };
            let number = &tail[1..];

            let text = if let Some(actual_width) = calc_emitted_width(number, base_num) {
                format!("{actual_width}'{s}{base}{number}")
            } else {
                // If width can't be calculated, emit it as is (e.g. `'h0`)
                format!("'{s}{base}{number}")
            };
            self.veryl_token(&arg.based_token.replace(&text));
        } else {
            self.veryl_token(&arg.based_token);
        }
    }

    /// Semantic action for non-terminal 'AllBit'
    fn all_bit(&mut self, arg: &AllBit) {
        let text = &arg.all_bit_token.to_string();
        let (width, tail) = text.split_once('\'').unwrap();

        if width.is_empty() {
            self.veryl_token(&arg.all_bit_token);
        } else if let Ok(width) = width.replace('_', "").parse::<usize>() {
            let text = format!("{width}'b{}", tail.repeat(width));
            self.veryl_token(&arg.all_bit_token.replace(&text));
        } else {
            // Degenerate width that overflows usize: emit verbatim instead of
            // panicking.
            self.veryl_token(&arg.all_bit_token);
        }
    }

    /// Semantic action for non-terminal 'Comma'
    fn comma(&mut self, arg: &Comma) {
        let popped = self.pop_trailing_endif_chain();
        self.veryl_token(&arg.comma_token);
        for d in popped.into_iter().rev() {
            self.emit_doc(d);
        }
    }

    /// Semantic action for non-terminal 'BBool'
    fn b_bool(&mut self, arg: &BBool) {
        let literal: TypeLiteral = arg.into();
        self.veryl_token(&arg.b_bool_token.replace(&literal.to_sv_string()));
    }

    /// Semantic action for non-terminal 'LBool'
    fn l_bool(&mut self, arg: &LBool) {
        let literal: TypeLiteral = arg.into();
        self.veryl_token(&arg.l_bool_token.replace(&literal.to_sv_string()));
    }

    /// Semantic action for non-terminal 'Clock'
    fn clock(&mut self, arg: &Clock) {
        self.veryl_token(&arg.clock_token.replace("logic"));
    }

    /// Semantic action for non-terminal 'ClockPosedge'
    fn clock_posedge(&mut self, arg: &ClockPosedge) {
        self.veryl_token(&arg.clock_posedge_token.replace("logic"));
    }

    /// Semantic action for non-terminal 'ClockNegedge'
    fn clock_negedge(&mut self, arg: &ClockNegedge) {
        self.veryl_token(&arg.clock_negedge_token.replace("logic"));
    }

    /// Semantic action for non-terminal 'Const'
    fn r#const(&mut self, arg: &Const) {
        self.veryl_token(&arg.const_token.replace("localparam"));
    }

    /// Semantic action for non-terminal 'Reset'
    fn reset(&mut self, arg: &Reset) {
        self.veryl_token(&arg.reset_token.replace("logic"));
    }

    /// Semantic action for non-terminal 'ResetAsyncHigh'
    fn reset_async_high(&mut self, arg: &ResetAsyncHigh) {
        self.veryl_token(&arg.reset_async_high_token.replace("logic"));
    }

    /// Semantic action for non-terminal 'ResetAsyncLow'
    fn reset_async_low(&mut self, arg: &ResetAsyncLow) {
        self.veryl_token(&arg.reset_async_low_token.replace("logic"));
    }

    /// Semantic action for non-terminal 'ResetSyncHigh'
    fn reset_sync_high(&mut self, arg: &ResetSyncHigh) {
        self.veryl_token(&arg.reset_sync_high_token.replace("logic"));
    }

    /// Semantic action for non-terminal 'ResetSyncLow'
    fn reset_sync_low(&mut self, arg: &ResetSyncLow) {
        self.veryl_token(&arg.reset_sync_low_token.replace("logic"));
    }

    /// Semantic action for non-terminal 'F32'
    fn f32(&mut self, arg: &F32) {
        let literal: TypeLiteral = arg.into();
        self.veryl_token(&arg.f32_token.replace(&literal.to_sv_string()));
    }

    /// Semantic action for non-terminal 'F64'
    fn f64(&mut self, arg: &F64) {
        let literal: TypeLiteral = arg.into();
        self.veryl_token(&arg.f64_token.replace(&literal.to_sv_string()));
    }

    /// Semantic action for non-terminal 'False'
    fn r#false(&mut self, arg: &False) {
        self.veryl_token(&arg.false_token.replace("1'b0"));
    }

    /// Semantic action for non-terminal 'I8'
    fn i8(&mut self, arg: &I8) {
        let literal: TypeLiteral = arg.into();
        self.veryl_token(&arg.i8_token.replace(&literal.to_sv_string()));
    }

    /// Semantic action for non-terminal 'I16'
    fn i16(&mut self, arg: &I16) {
        let literal: TypeLiteral = arg.into();
        self.veryl_token(&arg.i16_token.replace(&literal.to_sv_string()));
    }

    /// Semantic action for non-terminal 'I32'
    fn i32(&mut self, arg: &I32) {
        let literal: TypeLiteral = arg.into();
        self.veryl_token(&arg.i32_token.replace(&literal.to_sv_string()));
    }

    /// Semantic action for non-terminal 'I64'
    fn i64(&mut self, arg: &I64) {
        let literal: TypeLiteral = arg.into();
        self.veryl_token(&arg.i64_token.replace(&literal.to_sv_string()));
    }

    /// Semantic action for non-terminal 'Lsb'
    fn lsb(&mut self, arg: &Lsb) {
        self.token(&arg.lsb_token.replace("0"));
    }

    /// Semantic action for non-terminal 'Msb'
    fn msb(&mut self, arg: &Msb) {
        let identifier = self.resolved_identifier.last().unwrap();
        let text = match msb_table::get(arg.msb_token.token.id).unwrap() {
            MsbDimension::Bits(selects) => {
                let selects = "[0]".repeat(selects);
                format!("($bits({identifier}{selects}) - 1)")
            }
            MsbDimension::Size(number) => format!("($size({identifier}, {number}) - 1)"),
        };
        self.token(&arg.msb_token.replace(&text));
    }

    /// Semantic action for non-terminal 'ResetActive'
    fn reset_active(&mut self, arg: &ResetActive) {
        let token = &arg.reset_active_token;
        let text = self.reset_value_text(token, true);
        self.veryl_token(&token.replace(text));
    }

    /// Semantic action for non-terminal 'ResetInactive'
    fn reset_inactive(&mut self, arg: &ResetInactive) {
        let token = &arg.reset_inactive_token;
        let text = self.reset_value_text(token, false);
        self.veryl_token(&token.replace(text));
    }

    /// Semantic action for non-terminal 'Param'
    fn param(&mut self, arg: &Param) {
        self.veryl_token(&arg.param_token.replace("parameter"));
    }

    /// Semantic action for non-terminal 'Switch'
    fn switch(&mut self, arg: &Switch) {
        self.veryl_token(&arg.switch_token.replace("case"));
    }

    /// Semantic action for non-terminal 'True'
    fn r#true(&mut self, arg: &True) {
        self.veryl_token(&arg.true_token.replace("1'b1"));
    }

    /// Semantic action for non-terminal 'U8'
    fn u8(&mut self, arg: &U8) {
        let literal: TypeLiteral = arg.into();
        self.veryl_token(&arg.u8_token.replace(&literal.to_sv_string()));
    }

    /// Semantic action for non-terminal 'U16'
    fn u16(&mut self, arg: &U16) {
        let literal: TypeLiteral = arg.into();
        self.veryl_token(&arg.u16_token.replace(&literal.to_sv_string()));
    }

    /// Semantic action for non-terminal 'U32'
    fn u32(&mut self, arg: &U32) {
        let literal: TypeLiteral = arg.into();
        self.veryl_token(&arg.u32_token.replace(&literal.to_sv_string()));
    }

    /// Semantic action for non-terminal 'U64'
    fn u64(&mut self, arg: &U64) {
        let literal: TypeLiteral = arg.into();
        self.veryl_token(&arg.u64_token.replace(&literal.to_sv_string()));
    }

    /// Semantic action for non-terminal 'P8'
    fn p8(&mut self, arg: &P8) {
        self.veryl_token(&arg.p8_token.replace("byte unsigned"));
    }

    /// Semantic action for non-terminal 'P16'
    fn p16(&mut self, arg: &P16) {
        self.veryl_token(&arg.p16_token.replace("shortint unsigned"));
    }

    /// Semantic action for non-terminal 'P32'
    fn p32(&mut self, arg: &P32) {
        self.veryl_token(&arg.p32_token.replace("int unsigned"));
    }

    /// Semantic action for non-terminal 'P64'
    fn p64(&mut self, arg: &P64) {
        self.veryl_token(&arg.p64_token.replace("longint unsigned"));
    }

    /// Semantic action for non-terminal 'Identifier'
    fn identifier(&mut self, arg: &Identifier) {
        let symbol = symbol_table::resolve(arg).ok().map(|x| Rc::clone(&x.found));
        self.emit_identifier(arg, symbol.as_deref());
    }

    /// Semantic action for non-terminal 'Number'
    fn number(&mut self, arg: &Number) {
        let align = !self.align_any() && attribute_table::is_align(&arg.first(), AlignItem::Number);
        if align {
            self.align_start(align_kind::NUMBER);
        }
        match arg {
            Number::IntegralNumber(x) => self.integral_number(&x.integral_number),
            Number::RealNumber(x) => self.real_number(&x.real_number),
        };
        if align {
            self.align_finish(align_kind::NUMBER);
        }
    }

    /// Semantic action for non-terminal 'HierarchicalIdentifier'
    fn hierarchical_identifier(&mut self, arg: &HierarchicalIdentifier) {
        let array_size = if self.build_opt.flatten_array_interface
            && !arg.hierarchical_identifier_list.is_empty()
        {
            self.get_inst_modport_array_size(&arg.identifier.as_ref().into())
        } else {
            vec![]
        };

        let symbols = Self::hierarchical_identifier_symbols(arg);
        self.emit_identifier(&arg.identifier, symbols[0].as_deref());

        if array_size.len() > 1 {
            let select: Vec<_> = arg
                .hierarchical_identifier_list
                .iter()
                .map(|x| x.select.clone())
                .collect();
            self.emit_flattened_select(&select, &array_size);
        } else {
            for x in &arg.hierarchical_identifier_list {
                self.select(&x.select);
            }
        }

        for (i, x) in arg.hierarchical_identifier_list0.iter().enumerate() {
            self.dot(&x.dot);
            self.emit_identifier(&x.identifier, symbols[i + 1].as_deref());
            for x in &x.hierarchical_identifier_list0_list {
                self.select(&x.select);
            }
        }
    }

    /// Semantic action for non-terminal 'Operator02'
    fn operator02(&mut self, arg: &Operator02) {
        match arg.operator02_token.to_string().as_str() {
            "<:" => self.str("<"),
            ">:" => self.str(">"),
            _ => self.veryl_token(&arg.operator02_token),
        }
    }

    /// Semantic action for non-terminal 'ScopedIdentifier'
    fn scoped_identifier(&mut self, arg: &ScopedIdentifier) {
        if is_anonymous_token(&arg.identifier().token) {
            self.veryl_token(&arg.identifier().replace(""));
        } else {
            match self.resolve_scoped_idnetifier(arg) {
                (Ok(symbol), _) => {
                    let context: SymbolContext = self.into();
                    let text = symbol_string(
                        arg.identifier(),
                        &symbol.found,
                        &symbol.found.namespace,
                        &symbol.full_path,
                        &symbol.generic_tables,
                        &context,
                        arg.get_scope_depth(),
                    );
                    self.identifier(&Identifier {
                        identifier_token: arg.identifier().replace(&text),
                    });
                }
                (Err(_), path) if !path.is_resolvable() => {
                    // emit literal by generics
                    let text = if let Some(x) = path.to_literal() {
                        match x {
                            Literal::Value(_) => path.base_path(0).0[0].to_string(),
                            Literal::Type(x) => x.to_sv_string(),
                            Literal::Boolean(x) => if x { "1'b1" } else { "1'b0" }.to_string(),
                            Literal::String(x) => x.to_string(),
                        }
                    } else {
                        path.base_path(0).0[0].to_string()
                    };
                    self.identifier(&Identifier {
                        identifier_token: arg.identifier().replace(&text),
                    });

                    if let GenericSymbolPathKind::VariableType(width) = &path.kind {
                        self.emit_sign();
                        self.align_finish(align_kind::TYPE);
                        self.align_start(align_kind::WIDTH);

                        if self.scalar_type_width.is_some() || !width.is_empty() {
                            let mut text = String::new();
                            for w in width {
                                text.push_str(&format!("[{}-1:0]", w));
                            }

                            self.space(1);
                            if let Some(type_width) = self.scalar_type_width.take() {
                                self.width(&type_width);
                            }
                            self.veryl_token(&arg.identifier().replace(&text));
                        } else {
                            let loc = self.align_last_location(align_kind::TYPE);
                            self.align_dummy_location(align_kind::WIDTH, loc);
                        }

                        self.scalar_type_emitted = true;
                    }
                }
                // The analyzer resolves every identifier before emission, so a
                // resolvable path failing here means the symbol table and the
                // emitted code disagree. Emitting nothing would silently produce
                // broken SystemVerilog -- an empty type or an empty expression.
                _ => unreachable!(),
            }
        }
    }

    /// Semantic action for non-terminal 'ExpressionIdentifier'
    fn expression_identifier(&mut self, arg: &ExpressionIdentifier) {
        if let Some(x) = self.get_inline_member_identifier(arg) {
            // The prefix is an identifier of the call site, so emit it outside the inline context
            let context = self.inline_contexts.pop();
            self.expression_identifier(&x);
            self.inline_contexts.extend(context);
            return;
        }

        let mut expanded_modport = None;
        if let Some(table) = self.modport_ports_table.as_ref()
            && let Some(member_identifier) = arg.expression_identifier_list0.first()
        {
            let port_identifier = arg.scoped_identifier.identifier();
            expanded_modport = table
                .get_modport_member(
                    &port_identifier.token,
                    &member_identifier.identifier.identifier_token.token,
                    &[],
                )
                .map(|x| (port_identifier, x));
        }

        let array_size = if self.build_opt.flatten_array_interface
            && !arg.expression_identifier_list.is_empty()
            && expanded_modport.is_none()
        {
            self.get_inst_modport_array_size(&arg.scoped_identifier.as_ref().into())
        } else {
            vec![]
        };

        self.resolved_identifier.push("".to_string());
        if let Some((token, modport_member)) = expanded_modport.as_ref() {
            let text = modport_member.identifier.to_string();
            self.veryl_token(&token.replace(&text));
            self.push_resolved_identifier(&text);
        } else if array_size.len() > 1 {
            let select: Vec<_> = arg
                .expression_identifier_list
                .iter()
                .map(|x| x.select.clone())
                .collect();
            self.scoped_identifier(&arg.scoped_identifier);
            self.emit_flattened_select(&select, &array_size);
            self.push_resolved_identifier("[0]");
        } else {
            self.scoped_identifier(&arg.scoped_identifier);
            // Only a type has a width here.
            if let Some(ref x) = arg.expression_identifier_opt {
                self.space(1);
                self.width(&x.width);
            }
            for x in &arg.expression_identifier_list {
                self.select(&x.select);
            }
            for _x in &arg.expression_identifier_list {
                self.push_resolved_identifier("[0]");
            }
        }

        for (i, x) in arg.expression_identifier_list0.iter().enumerate() {
            if i > 0 || expanded_modport.is_none() {
                self.dot(&x.dot);
                self.push_resolved_identifier(".");
                if (i + 1) < arg.expression_identifier_list0.len() {
                    self.emit_identifier(&x.identifier, None);
                } else {
                    let symbol = symbol_table::resolve(arg).ok().map(|x| Rc::clone(&x.found));
                    self.emit_identifier(&x.identifier, symbol.as_deref());
                }
            }

            for x in &x.expression_identifier_list0_list {
                self.select(&x.select);
            }
            for _x in &x.expression_identifier_list0_list {
                self.push_resolved_identifier("[0]");
            }
        }
        self.resolved_identifier.pop();
    }

    /// Semantic action for non-terminal 'Expression'
    fn expression(&mut self, arg: &Expression) {
        self.in_expression.push(());
        self.if_expression(&arg.if_expression);
        self.in_expression.pop();
    }

    /// Semantic action for non-terminal 'IfExpression'
    fn if_expression(&mut self, arg: &IfExpression) {
        if arg.if_expression_list.is_empty() {
            self.expression01(&arg.expression01);
            return;
        }

        let compact = attribute_table::is_format(&arg.first(), FormatItem::Compact);

        // `#[fmt(compact)]` wraps in `Doc::ForceFlat` so the construct
        // stays on a single line regardless of `max_width`. `buf_begin` /
        // `buf_end_concat` are no-ops outside `Mode::Build`.
        if compact {
            self.buf_begin();
        }

        // Each `cond ? expr0` pair sits in its own nest so the consequent
        // breaks under width pressure. The trailing else branch sits in
        // its own nest so it lays out next to the chain when flat or under
        // it on a fresh line when broken.
        self.group_begin();
        for (i, x) in arg.if_expression_list.iter().enumerate() {
            if i == 0 {
                self.token(&x.r#if.if_token.replace("(("));
            } else {
                self.token(&x.r#if.if_token.replace("("));
            }
            self.expression(&x.expression);
            self.token(&x.question.question_token.replace(") ? ("));

            self.group_nest_begin();
            self.soft_line();
            self.expression(&x.expression0);
            self.group_nest_end();
            self.soft_line();

            if (i + 1) < arg.if_expression_list.len() {
                self.token(&x.colon.colon_token.replace(") : "));
            } else {
                self.token(&x.colon.colon_token.replace(") : ("));
            }
        }
        self.group_nest_begin();
        self.soft_line();
        self.expression01(&arg.expression01);
        self.group_nest_end();
        self.soft_line();
        self.str("))");
        self.group_end();

        if compact {
            let inner = self.buf_end_concat();
            self.emit_doc(doc::force_flat(inner));
        }
    }

    /// Semantic action for non-terminal 'Expression01'
    // Add `#[inline(never)]` to `expression*` as a workaround for long time compilation
    // https://github.com/rust-lang/rust/issues/106211
    #[inline(never)]
    fn expression01(&mut self, arg: &Expression01) {
        if arg.expression01_list.is_empty() {
            self.expression02(&arg.expression02);
            return;
        }
        // Each "<op> <rhs>" segment lives in its own group with a leading
        // soft line, wrapped in an outer group + nest so continuation
        // lines indent one level past the surrounding statement.
        self.group_begin();
        self.group_nest_begin();
        self.expression02(&arg.expression02);
        for x in &arg.expression01_list {
            self.group_begin();
            self.soft_line();
            self.expression01_op(&x.expression01_op);
            self.space(1);
            self.expression02(&x.expression02);
            self.group_end();
        }
        self.group_nest_end();
        self.group_end();
    }

    /// Semantic action for non-terminal 'Expression01Op'
    #[inline(never)]
    fn expression01_op(&mut self, arg: &Expression01Op) {
        match arg {
            Expression01Op::Operator01(x) => self.operator01(&x.operator01),
            Expression01Op::Operator02(x) => self.operator02(&x.operator02),
            Expression01Op::Operator03(x) => self.operator03(&x.operator03),
            Expression01Op::Operator04(x) => self.operator04(&x.operator04),
            Expression01Op::Operator05(x) => self.operator05(&x.operator05),
            Expression01Op::Operator06(x) => self.operator06(&x.operator06),
            Expression01Op::Operator07(x) => self.operator07(&x.operator07),
            Expression01Op::Star(x) => self.star(&x.star),
            Expression01Op::Operator08(x) => self.operator08(&x.operator08),
        }
    }

    /// Semantic action for non-terminal 'Expression02'
    #[inline(never)]
    fn expression02(&mut self, arg: &Expression02) {
        if let Some(x) = &arg.expression02_opt {
            match x.casting_type.as_ref() {
                CastingType::U8(_) | CastingType::P8(_) => self.str("unsigned'(byte'("),
                CastingType::U16(_) | CastingType::P16(_) => self.str("unsigned'(shortint'("),
                CastingType::U32(_) | CastingType::P32(_) => self.str("unsigned'(int'("),
                CastingType::U64(_) | CastingType::P64(_) => self.str("unsigned'(longint'("),
                CastingType::I8(_) => self.str("byte'("),
                CastingType::I16(_) => self.str("shortint'("),
                CastingType::I32(_) => self.str("int'("),
                CastingType::I64(_) => self.str("longint'("),
                CastingType::F32(x) => {
                    self.f32(&x.f32);
                    self.str("'(");
                }
                CastingType::F64(x) => {
                    self.f64(&x.f64);
                    self.str("'(");
                }
                CastingType::BBool(_) | CastingType::LBool(_) => self.str("(("),
                CastingType::UserDefinedType(x) => {
                    self.casting_user_defined_type(&x.user_defined_type);
                    self.str("'(");
                }
                CastingType::Based(x) => {
                    self.based(&x.based);
                    self.str("'(");
                }
                CastingType::BaseLess(x) => {
                    self.base_less(&x.base_less);
                    self.str("'(");
                }
                CastingType::LParenExpressionRParen(x) => {
                    self.l_paren(&x.l_paren);
                    self.expression(&x.expression);
                    self.r_paren(&x.r_paren);
                    self.str("'(");
                }
                // casting to clock type doesn't change polarity
                CastingType::Clock(_)
                | CastingType::ClockPosedge(_)
                | CastingType::ClockNegedge(_) => (),
                CastingType::Reset(_)
                | CastingType::ResetAsyncHigh(_)
                | CastingType::ResetAsyncLow(_)
                | CastingType::ResetSyncHigh(_)
                | CastingType::ResetSyncLow(_) => {
                    let mut context = Context::default();
                    let expr: IrResult<ir::Expression> =
                        Conv::conv(&mut context, arg.factor.as_ref());
                    let src_kind = if let Ok(mut expr) = expr {
                        let comptime = expr.eval_comptime(&mut context, None);
                        Some(comptime.r#type.kind.clone())
                    } else {
                        None
                    };

                    let dst = x.casting_type.as_ref();
                    let reset_type = self.build_opt.reset_type;

                    let src_is_high = matches!(
                        (&src_kind, reset_type),
                        (Some(ir::TypeKind::Reset), ResetType::AsyncHigh)
                    ) | matches!(
                        (&src_kind, reset_type),
                        (Some(ir::TypeKind::Reset), ResetType::SyncHigh)
                    ) | matches!(&src_kind, Some(ir::TypeKind::ResetAsyncHigh))
                        | matches!(src_kind, Some(ir::TypeKind::ResetSyncHigh));

                    let src_is_low = matches!(
                        (&src_kind, reset_type),
                        (Some(ir::TypeKind::Reset), ResetType::AsyncLow)
                    ) | matches!(
                        (&src_kind, reset_type),
                        (Some(ir::TypeKind::Reset), ResetType::SyncLow)
                    ) | matches!(&src_kind, Some(ir::TypeKind::ResetAsyncLow))
                        | matches!(&src_kind, Some(ir::TypeKind::ResetSyncLow));

                    let dst_is_high = matches!(
                        (dst, reset_type),
                        (CastingType::Reset(_), ResetType::AsyncHigh)
                    ) | matches!(
                        (dst, reset_type),
                        (CastingType::Reset(_), ResetType::SyncHigh)
                    ) | matches!(dst, CastingType::ResetAsyncHigh(_))
                        | matches!(dst, CastingType::ResetSyncHigh(_));

                    let dst_is_low = matches!(
                        (dst, reset_type),
                        (CastingType::Reset(_), ResetType::AsyncLow)
                    ) | matches!(
                        (dst, reset_type),
                        (CastingType::Reset(_), ResetType::SyncLow)
                    ) | matches!(dst, CastingType::ResetAsyncLow(_))
                        | matches!(dst, CastingType::ResetSyncLow(_));

                    if (src_is_high && dst_is_low) || (src_is_low && dst_is_high) {
                        self.str("~")
                    }
                }
            }
        }
        for x in &arg.expression02_list {
            self.expression02_op(&x.expression02_op);
        }
        self.factor(&arg.factor);
        if let Some(x) = &arg.expression02_opt {
            match x.casting_type.as_ref() {
                CastingType::U8(_)
                | CastingType::U16(_)
                | CastingType::U32(_)
                | CastingType::U64(_)
                | CastingType::P8(_)
                | CastingType::P16(_)
                | CastingType::P32(_)
                | CastingType::P64(_) => self.str("))"),
                CastingType::I8(_)
                | CastingType::I16(_)
                | CastingType::I32(_)
                | CastingType::I64(_)
                | CastingType::F32(_)
                | CastingType::F64(_)
                | CastingType::UserDefinedType(_)
                | CastingType::Based(_)
                | CastingType::BaseLess(_)
                | CastingType::LParenExpressionRParen(_) => self.str(")"),
                CastingType::BBool(_) | CastingType::LBool(_) => self.str(") != 1'b0)"),
                // casting to clock/reset emits no surrounding cast wrapper
                CastingType::Clock(_)
                | CastingType::ClockPosedge(_)
                | CastingType::ClockNegedge(_)
                | CastingType::Reset(_)
                | CastingType::ResetAsyncHigh(_)
                | CastingType::ResetAsyncLow(_)
                | CastingType::ResetSyncHigh(_)
                | CastingType::ResetSyncLow(_) => (),
            }
        }
    }

    /// Semantic action for non-terminal 'Factor'
    fn factor(&mut self, arg: &Factor) {
        match arg {
            Factor::Number(x) => self.number(&x.number),
            Factor::BooleanLiteral(x) => self.boolean_literal(&x.boolean_literal),
            Factor::ResetValueLiteral(x) => self.reset_value_literal(&x.reset_value_literal),
            Factor::IdentifierFactor(x) => self.identifier_factor(&x.identifier_factor),
            Factor::LParenExpressionRParen(x) => {
                self.l_paren(&x.l_paren);
                self.expression(&x.expression);
                self.r_paren(&x.r_paren);
            }
            Factor::LBraceConcatenationListRBrace(x) => {
                let remove_brace = {
                    let single_concat = x.concatenation_list.concatenation_list_list.is_empty();
                    let factor = x
                        .concatenation_list
                        .concatenation_item
                        .expression
                        .unwrap_factor();
                    let is_concat =
                        matches!(factor, Some(Factor::LBraceConcatenationListRBrace(_)));
                    let is_repeat = x
                        .concatenation_list
                        .concatenation_item
                        .concatenation_item_opt
                        .is_some();

                    single_concat && (is_concat || is_repeat)
                };
                if remove_brace {
                    self.concatenation_list(&x.concatenation_list);
                } else {
                    self.group_begin();
                    self.l_brace(&x.l_brace);
                    self.group_nest_begin();
                    self.soft_break();
                    self.concatenation_list(&x.concatenation_list);
                    self.group_nest_end();
                    self.soft_break();
                    self.r_brace(&x.r_brace);
                    self.group_end();
                }
            }
            Factor::QuoteLBraceArrayLiteralListRBrace(x) => {
                self.group_begin();
                self.quote_l_brace(&x.quote_l_brace);
                self.group_nest_begin();
                self.soft_break();
                self.array_literal_list(&x.array_literal_list);
                self.group_nest_end();
                self.soft_break();
                self.r_brace(&x.r_brace);
                self.group_end();
            }
            Factor::CaseExpression(x) => {
                self.case_expression(&x.case_expression);
            }
            Factor::SwitchExpression(x) => {
                self.switch_expression(&x.switch_expression);
            }
            Factor::StringLiteral(x) => {
                self.string_literal(&x.string_literal);
            }
            Factor::FactorGroup(x) => match &*x.factor_group {
                FactorGroup::Msb(x) => self.msb(&x.msb),
                FactorGroup::Lsb(x) => self.lsb(&x.lsb),
            },
            Factor::InsideExpression(x) => {
                self.inside_expression(&x.inside_expression);
            }
            Factor::OutsideExpression(x) => {
                self.outside_expression(&x.outside_expression);
            }
            Factor::TypeExpression(x) => {
                self.type_expression(&x.type_expression);
            }
            Factor::FactorTypeFactor(x) => {
                self.factor_type_factor(&x.factor_type_factor);
            }
        }
    }

    /// Semantic action for non-terminal 'IdentifierFactor'
    fn identifier_factor(&mut self, arg: &IdentifierFactor) {
        if let Some(ref x) = arg.identifier_factor_opt {
            match x.identifier_factor_opt_group.as_ref() {
                IdentifierFactorOptGroup::FunctionCall(x) => {
                    if !self.emit_inline_function_call(&arg.expression_identifier) {
                        self.expression_identifier(&arg.expression_identifier);
                        self.emit_function_call(&arg.expression_identifier, &x.function_call);
                    }
                }
                IdentifierFactorOptGroup::StructConstructor(x) => {
                    self.expression_identifier(&arg.expression_identifier);
                    self.struct_constructor(&x.struct_constructor);
                }
            }
        } else {
            self.expression_identifier(&arg.expression_identifier);
        }
    }

    /// Semantic action for non-terminal 'ArgumentList'
    fn argument_list(&mut self, arg: &ArgumentList) {
        // No trailing comma here even when the list breaks — SystemVerilog
        // syntax doesn't allow it in argument lists (unlike Veryl, which
        // the formatter emits as `if_break(",")`).
        self.emit_argument_item(&arg.argument_item, 0);
        for (i, x) in arg.argument_list_list.iter().enumerate() {
            self.comma(&x.comma);
            if *self.in_named_argument.last().unwrap() {
                self.newline();
            } else {
                self.soft_line();
            }
            self.emit_argument_item(&x.argument_item, i + 1);
        }
    }

    /// Semantic action for non-terminal 'StructConstructor'
    fn struct_constructor(&mut self, arg: &StructConstructor) {
        // Width-driven stacked-or-flat layout, matching the formatter
        // and keeping cross-item alignment meaningful when the
        // constructor wraps.
        self.group_begin();
        self.quote_l_brace(&arg.quote_l_brace);
        self.group_nest_begin();
        self.soft_break();
        self.struct_constructor_list(&arg.struct_constructor_list);
        if let Some(ref x) = arg.struct_constructor_opt {
            self.str(",");
            self.soft_line();
            self.defaul(&x.defaul);
            self.str(":");
            self.space(1);
            self.expression(&x.expression);
        }
        self.group_nest_end();
        self.soft_break();
        self.r_brace(&arg.r_brace);
        self.group_end();
    }

    /// Semantic action for non-terminal 'StructConstructorList'
    fn struct_constructor_list(&mut self, arg: &StructConstructorList) {
        // Stacked-or-flat: the surrounding constructor's group decides
        // for the whole list, so columns line up when it breaks.
        self.struct_constructor_item(&arg.struct_constructor_item);
        for x in &arg.struct_constructor_list_list {
            self.comma(&x.comma);
            self.soft_line();
            self.struct_constructor_item(&x.struct_constructor_item);
        }
    }

    /// Semantic action for non-terminal 'StructConstructorItem'
    fn struct_constructor_item(&mut self, arg: &StructConstructorItem) {
        // Break-gated so a single-line constructor in the SV output
        // doesn't pick up visually meaningless padding (matches the
        // formatter's struct_constructor_item).
        self.align_start_break_gated(align_kind::IDENTIFIER);
        self.identifier(&arg.identifier);
        self.align_finish(align_kind::IDENTIFIER);
        self.colon(&arg.colon);
        self.space(1);
        self.align_start_break_gated(align_kind::EXPRESSION);
        self.expression(&arg.expression);
        self.align_finish(align_kind::EXPRESSION);
    }

    /// Semantic action for non-terminal 'ConcatenationList'
    fn concatenation_list(&mut self, arg: &ConcatenationList) {
        self.concatenation_item(&arg.concatenation_item);
        for x in &arg.concatenation_list_list {
            // Fill mode: each ",<sep>item" segment is its own group so a
            // long concatenation can wrap purely by max_width.
            self.group_begin();
            self.comma(&x.comma);
            self.soft_line();
            self.concatenation_item(&x.concatenation_item);
            self.group_end();
        }
    }

    /// Semantic action for non-terminal 'ConcatenationItem'
    fn concatenation_item(&mut self, arg: &ConcatenationItem) {
        if let Some(ref x) = arg.concatenation_item_opt {
            self.str("{");
            self.expression(&x.expression);
            self.str("{");
            self.expression(&arg.expression);
            self.str("}");
            self.str("}");
        } else {
            self.expression(&arg.expression);
        }
    }

    /// Semantic action for non-terminal 'ArrayLiteralList'
    fn array_literal_list(&mut self, arg: &ArrayLiteralList) {
        let mut items = vec![arg.array_literal_item.as_ref()];
        items.extend(
            arg.array_literal_list_list
                .iter()
                .map(|x| x.array_literal_item.as_ref()),
        );

        let has_default = items.iter().any(|item| {
            matches!(
                item.array_literal_item_group.as_ref(),
                ArrayLiteralItemGroup::DefaulColonExpression(_)
            )
        });
        let has_repeat = items.iter().any(|item| {
            matches!(
                item.array_literal_item_group.as_ref(),
                ArrayLiteralItemGroup::ExpressionArrayLiteralItemOpt(x)
                    if x.array_literal_item_opt.is_some()
            )
        });

        // SystemVerilog allows either positional items, keyed items, or one
        // replication of the whole pattern. Veryl array literals also allow a
        // repeat on an individual item, so expand such repeats when they are
        // combined with other items. A default item makes the pattern keyed.
        let rewrite_pattern = (has_default && items.len() > 1) || (has_repeat && items.len() > 1);
        if rewrite_pattern {
            let mut values = Vec::new();
            let mut default = None;
            for item in &items {
                match item.array_literal_item_group.as_ref() {
                    ArrayLiteralItemGroup::ExpressionArrayLiteralItemOpt(x) => {
                        let repeat = if let Some(repeat) = &x.array_literal_item_opt {
                            array_literal_repeat_count(self.generic_map.last(), &repeat.expression)
                        } else {
                            Some(1)
                        };
                        let Some(repeat) = repeat else {
                            // Semantic analysis reports non-constant repeat
                            // counts. Preserve the existing output if analysis
                            // did not reject one for some other reason.
                            array_literal_list_original(self, arg);
                            return;
                        };
                        values.extend(std::iter::repeat_n(x.expression.as_ref(), repeat));
                    }
                    ArrayLiteralItemGroup::DefaulColonExpression(_) => default = Some(*item),
                }
            }

            let mut first = true;
            for (index, value) in values.into_iter().enumerate() {
                if !first {
                    self.group_begin();
                    self.str(",");
                    self.soft_line();
                }
                if has_default {
                    self.str(&format!("{index}:"));
                    self.space(1);
                }
                self.expression(value);
                if !first {
                    self.group_end();
                }
                first = false;
            }

            if let Some(default) = default {
                if !first {
                    self.group_begin();
                    self.str(",");
                    self.soft_line();
                }
                self.array_literal_item(default);
                if !first {
                    self.group_end();
                }
            }
        } else {
            array_literal_list_original(self, arg);
        }
    }

    /// Semantic action for non-terminal 'ArrayLiteralItem'
    fn array_literal_item(&mut self, arg: &ArrayLiteralItem) {
        match &*arg.array_literal_item_group {
            ArrayLiteralItemGroup::ExpressionArrayLiteralItemOpt(x) => {
                if let Some(ref y) = x.array_literal_item_opt {
                    self.expression(&y.expression);
                    self.str("{");
                    self.expression(&x.expression);
                    self.str("}");
                } else {
                    self.expression(&x.expression);
                }
            }
            ArrayLiteralItemGroup::DefaulColonExpression(x) => {
                self.defaul(&x.defaul);
                self.colon(&x.colon);
                self.space(1);
                self.expression(&x.expression);
            }
        }
    }

    /// Semantic action for non-terminal 'CaseExpression'
    fn case_expression(&mut self, arg: &CaseExpression) {
        let simple = Self::is_simple_case_expression(arg);
        self.token(&arg.case.case_token.replace("(("));
        self.case_expression_condition(&arg.expression, &arg.case_condition.range_item, simple);
        self.str(") ? (");
        self.newline_push();
        self.expression(&arg.expression0);
        self.newline_pop();
        for x in &arg.case_condition.case_condition_list {
            self.token(&x.comma.comma_token.replace(")"));
            self.space(1);
            self.str(": (");
            self.case_expression_condition(&arg.expression, &x.range_item, simple);
            self.str(") ? (");
            self.newline_push();
            self.expression(&arg.expression0);
            self.newline_pop();
        }
        self.str(")");
        self.space(1);
        for x in &arg.case_expression_list {
            self.str(": (");
            self.case_expression_condition(&arg.expression, &x.case_condition.range_item, simple);
            self.str(") ? (");
            self.newline_push();
            self.expression(&x.expression);
            self.newline_pop();
            for y in &x.case_condition.case_condition_list {
                self.token(&y.comma.comma_token.replace(")"));
                self.space(1);
                self.str(": (");
                self.case_expression_condition(&arg.expression, &y.range_item, simple);
                self.str(") ? (");
                self.newline_push();
                self.expression(&x.expression);
                self.newline_pop();
            }
            self.token(&x.comma.comma_token.replace(")"));
            self.space(1);
        }
        self.str(": (");
        self.newline_push();
        self.expression(&arg.expression1);
        self.newline_pop();
        self.token(&arg.r_brace.r_brace_token.replace("))"));
    }

    /// Semantic action for non-terminal 'SwitchExpression'
    fn switch_expression(&mut self, arg: &SwitchExpression) {
        self.token(&arg.switch.switch_token.replace("((("));
        self.expression(&arg.switch_condition.expression);
        self.str(")");
        self.space(1);
        self.str("== 1'b1) ? (");
        self.newline_push();
        self.expression(&arg.expression);
        self.newline_pop();
        for x in &arg.switch_condition.switch_condition_list {
            self.token(&x.comma.comma_token.replace(")"));
            self.space(1);
            self.str(": ((");
            self.expression(&x.expression);
            self.str(")");
            self.space(1);
            self.str("== 1'b1) ? (");
            self.newline_push();
            self.expression(&arg.expression);
            self.newline_pop();
        }
        self.str(")");
        self.space(1);
        for x in &arg.switch_expression_list {
            self.str(": ((");
            self.expression(&x.switch_condition.expression);
            self.str(")");
            self.space(1);
            self.str("== 1'b1) ? (");
            self.newline_push();
            self.expression(&x.expression);
            self.newline_pop();
            for y in &x.switch_condition.switch_condition_list {
                self.token(&y.comma.comma_token.replace(")"));
                self.space(1);
                self.str(": ((");
                self.expression(&y.expression);
                self.str(")");
                self.space(1);
                self.str("== 1'b1) ? (");
                self.newline_push();
                self.expression(&x.expression);
                self.newline_pop();
            }
            self.token(&x.comma.comma_token.replace(")"));
            self.space(1);
        }
        self.str(": (");
        self.newline_push();
        self.expression(&arg.expression0);
        self.newline_pop();
        self.token(&arg.r_brace.r_brace_token.replace("))"));
    }

    /// Semantic action for non-terminal 'InsideExpression'
    fn inside_expression(&mut self, arg: &InsideExpression) {
        if self.build_opt.expand_inside_operation {
            self.inside_expanded_expression(arg);
        } else {
            self.inside_normal_expression(arg);
        }
    }

    /// Semantic action for non-terminal 'OutsideExpression'
    fn outside_expression(&mut self, arg: &OutsideExpression) {
        if self.build_opt.expand_inside_operation {
            self.outside_expanded_expression(arg);
        } else {
            self.outside_normal_expression(arg);
        }
    }

    /// Semantic action for non-terminal 'RangeList'
    fn range_list(&mut self, arg: &RangeList) {
        self.range_item(&arg.range_item);
        for x in &arg.range_list_list {
            self.group_begin();
            self.comma(&x.comma);
            self.soft_line();
            self.range_item(&x.range_item);
            self.group_end();
        }
    }

    /// Semantic action for non-terminal 'Select'
    fn select(&mut self, arg: &Select) {
        let step = arg
            .select_opt
            .as_ref()
            .is_some_and(|x| matches!(&*x.select_operator, SelectOperator::Step(_)));
        self.l_bracket(&arg.l_bracket);
        if step && arg.expression.unwrap_factor().is_none() {
            self.str("(");
            self.expression(&arg.expression);
            self.str(")");
        } else {
            self.expression(&arg.expression);
        }
        if let Some(ref x) = arg.select_opt {
            match &*x.select_operator {
                SelectOperator::Step(_) => {
                    self.str("*(");
                    self.expression(&x.expression);
                    self.str(")+:(");
                    self.expression(&x.expression);
                    self.str(")");
                }
                _ => {
                    self.select_operator(&x.select_operator);
                    self.expression(&x.expression);
                }
            }
        }
        self.r_bracket(&arg.r_bracket);
    }

    /// Semantic action for non-terminal 'Width'
    fn width(&mut self, arg: &Width) {
        self.token(&arg.l_angle.l_angle_token.replace("["));
        if arg.width_list.is_empty() && arg.expression.is_anonymous_expression() {
            self.str(&self.scalar_width.to_string());
            self.str("-1:0");
        } else {
            self.emit_width(&arg.expression);
        }
        for x in &arg.width_list {
            self.token(&x.comma.comma_token.replace("]["));
            self.emit_width(&x.expression);
        }
        self.token(&arg.r_angle.r_angle_token.replace("]"));
    }

    /// Semantic action for non-terminal 'Array'
    fn array(&mut self, arg: &Array) {
        let flatten = self.in_direction_modport && self.build_opt.flatten_array_interface;
        self.emit_array(arg, flatten);
    }

    /// Semantic action for non-terminal 'Range'
    fn range(&mut self, arg: &Range) {
        if let Some(ref x) = arg.range_opt {
            self.str("[");
            self.expression(&arg.expression);
            self.str(":");
            match &*x.range_operator {
                RangeOperator::DotDot(_) => {
                    self.str("(");
                    self.expression(&x.expression);
                    self.str(")-1");
                }
                RangeOperator::DotDotEqu(_) => {
                    self.expression(&x.expression);
                }
            }
            self.str("]");
        } else {
            self.expression(&arg.expression);
        }
    }

    /// Semantic action for non-terminal 'TypeModifier'
    fn type_modifier(&mut self, arg: &TypeModifier) {
        match arg {
            TypeModifier::Tri(x) => {
                self.tri(&x.tri);
                self.space(1);
            }
            TypeModifier::Signed(_) => self.signed = true,
            TypeModifier::Defaul(x) => {
                self.token(&x.defaul.default_token.replace(""));
            }
        }
    }

    /// Semantic action for non-terminal 'FactorType'
    fn factor_type(&mut self, arg: &FactorType) {
        match arg.factor_type_group.as_ref() {
            FactorTypeGroup::VariableTypeFactorTypeOpt(x) => {
                self.variable_type(&x.variable_type);
                self.emit_sign();
                if self.in_scalar_type {
                    self.align_finish(align_kind::TYPE);
                    self.align_start(align_kind::WIDTH);
                }
                if let Some(ref x) = x.factor_type_opt {
                    self.space(1);
                    self.width(&x.width);
                } else if self.in_scalar_type {
                    let loc = self.align_last_location(align_kind::TYPE);
                    self.align_dummy_location(align_kind::WIDTH, loc);
                }
            }
            FactorTypeGroup::FixedType(x) => {
                self.fixed_type(&x.fixed_type);
                if self.in_scalar_type {
                    self.align_finish(align_kind::TYPE);
                    self.align_start(align_kind::WIDTH);
                    let loc = self.align_last_location(align_kind::TYPE);
                    self.align_dummy_location(align_kind::WIDTH, loc);
                }
            }
        }
    }

    /// Semantic action for non-terminal 'ScalarType'
    fn scalar_type(&mut self, arg: &ScalarType) {
        // disable align in Expression
        let enable_align = self.in_expression.is_empty();
        self.emit_scalar_type(arg, enable_align);
    }

    /// Semantic action for non-terminal 'StatementBlock'
    fn statement_block(&mut self, arg: &StatementBlock) {
        self.emit_statement_block(arg, "begin", "end", None);
    }

    /// Semantic action for non-terminal 'LetStatement'
    fn let_statement(&mut self, arg: &LetStatement) {
        // Variable declaration is hoisted; see `emit_declaration_in_statement_block`.
        self.align_start(align_kind::IDENTIFIER);
        self.identifier(&arg.identifier);
        self.align_finish(align_kind::IDENTIFIER);
        self.space(1);
        self.equ(&arg.equ);
        self.space(1);
        self.expression(&arg.expression);
        self.semicolon(&arg.semicolon);
    }

    /// Semantic action for non-terminal 'IdentifierStatement'
    fn identifier_statement(&mut self, arg: &IdentifierStatement) {
        let connect_statement_emitted = self.emit_connect_statement(arg);
        if !connect_statement_emitted {
            // Aligning a call statement would pad its `(` out to the widest name.
            let align = matches!(
                &*arg.identifier_statement_group,
                IdentifierStatementGroup::Assignment(_)
            );
            if align {
                self.align_start(align_kind::IDENTIFIER);
            }
            self.expression_identifier(&arg.expression_identifier);
            self.assignment_lefthand_side = Some(*arg.expression_identifier.clone());
            if align {
                self.align_finish(align_kind::IDENTIFIER);
            }
            match &*arg.identifier_statement_group {
                IdentifierStatementGroup::FunctionCall(x) => {
                    self.emit_function_call(&arg.expression_identifier, &x.function_call);
                }
                IdentifierStatementGroup::Assignment(x) => {
                    self.assignment(&x.assignment);
                }
            }
            self.semicolon(&arg.semicolon);
        }
    }

    /// Semantic action for non-terminal 'ConcatenationAssignment'
    fn concatenation_assignment(&mut self, arg: &ConcatenationAssignment) {
        let list = &arg.assign_concatenation_list;
        let is_nba = self.in_always_ff
            && std::iter::once(&*list.assign_concatenation_item)
                .chain(
                    list.assign_concatenation_list_list
                        .iter()
                        .map(|x| &*x.assign_concatenation_item),
                )
                .any(|item| is_nba_target(item.hierarchical_identifier.identifier.as_ref()));

        self.align_start(align_kind::IDENTIFIER);
        self.l_brace(&arg.l_brace);
        self.assign_concatenation_list(&arg.assign_concatenation_list);
        self.r_brace(&arg.r_brace);
        self.align_finish(align_kind::IDENTIFIER);
        self.space(1);
        self.align_start(align_kind::ASSIGNMENT);
        if is_nba {
            self.str("<");
        }
        self.equ(&arg.equ);
        self.align_finish(align_kind::ASSIGNMENT);
        self.space(1);
        self.expression(&arg.expression);
        self.semicolon(&arg.semicolon);
    }

    /// Semantic action for non-terminal 'Assignment'
    fn assignment(&mut self, arg: &Assignment) {
        let is_nba = self.in_always_ff
            && match &self.assignment_lefthand_side {
                Some(lhs) => is_nba_target(lhs.scoped_identifier.as_ref()),
                None => true,
            };

        self.space(1);
        if is_nba {
            self.align_start(align_kind::ASSIGNMENT);
            self.str("<");
            match &*arg.assignment_group {
                AssignmentGroup::Equ(x) => {
                    self.equ(&x.equ);
                    self.align_finish(align_kind::ASSIGNMENT);
                }
                AssignmentGroup::AssignmentOperator(x) => {
                    let token = format!(
                        "{}",
                        x.assignment_operator.assignment_operator_token.token.text
                    );
                    // remove trailing `=` from assignment operator
                    let token = &token[0..token.len() - 1];
                    self.token(&x.assignment_operator.assignment_operator_token.replace("="));
                    self.align_finish(align_kind::ASSIGNMENT);
                    self.space(1);
                    let identifier = self.assignment_lefthand_side.take().unwrap();
                    self.expression_identifier(&identifier);
                    self.space(1);
                    self.str(token);
                }
                _ => unreachable!(),
            }
            self.space(1);
            if let AssignmentGroup::AssignmentOperator(_) = &*arg.assignment_group {
                self.str("(");
                self.expression(&arg.expression);
                self.str(")");
            } else {
                self.expression(&arg.expression);
            }
        } else {
            self.align_start(align_kind::ASSIGNMENT);
            match &*arg.assignment_group {
                AssignmentGroup::Equ(x) => self.equ(&x.equ),
                AssignmentGroup::AssignmentOperator(x) => {
                    self.assignment_operator(&x.assignment_operator)
                }
                _ => unreachable!(),
            }
            self.align_finish(align_kind::ASSIGNMENT);
            self.space(1);
            self.expression(&arg.expression);
        }
    }

    /// Semantic action for non-terminal 'IfStatement'
    fn if_statement(&mut self, arg: &IfStatement) {
        let (prefix, force_last_item_default) = self.cond_type_prefix(&arg.r#if.if_token.token);
        self.token(&arg.r#if.if_token.append(&prefix, &None));
        self.space(1);
        self.str("(");
        self.expression(&arg.expression);
        self.str(")");
        self.space(1);
        self.statement_block(&arg.statement_block);
        let len = arg.if_statement_list.len();
        for (i, x) in arg.if_statement_list.iter().enumerate() {
            let force_default =
                force_last_item_default & (i == (len - 1)) & arg.if_statement_opt.is_none();
            if force_default {
                self.space(1);
                self.str("else");
                self.space(1);
            } else {
                self.space(1);
                self.r#else(&x.r#else);
                self.space(1);
                self.r#if(&x.r#if);
                self.space(1);
                self.str("(");
                self.expression(&x.expression);
                self.str(")");
                self.space(1);
            }
            self.statement_block(&x.statement_block);
        }
        if let Some(ref x) = arg.if_statement_opt {
            self.space(1);
            self.r#else(&x.r#else);
            self.space(1);
            self.statement_block(&x.statement_block);
        }
    }

    /// Semantic action for non-terminal 'IfResetStatement'
    fn if_reset_statement(&mut self, arg: &IfResetStatement) {
        let (prefix, force_last_item_default) =
            self.cond_type_prefix(&arg.if_reset.if_reset_token.token);
        self.token(
            &arg.if_reset
                .if_reset_token
                .replace("if")
                .append(&prefix, &None),
        );
        self.space(1);
        self.str("(");
        if self.reset_active_low {
            self.str("!");
        }
        self.duplicated_token(&self.reset_signal.clone().unwrap());
        self.str(")");
        self.space(1);
        self.statement_block(&arg.statement_block);
        let len = arg.if_reset_statement_list.len();
        for (i, x) in arg.if_reset_statement_list.iter().enumerate() {
            let force_default =
                force_last_item_default & (i == (len - 1)) & arg.if_reset_statement_opt.is_none();
            if force_default {
                self.space(1);
                self.str("else");
                self.space(1);
            } else {
                self.space(1);
                self.r#else(&x.r#else);
                self.space(1);
                self.r#if(&x.r#if);
                self.space(1);
                self.str("(");
                self.expression(&x.expression);
                self.str(")");
                self.space(1);
            }
            self.statement_block(&x.statement_block);
        }
        if let Some(ref x) = arg.if_reset_statement_opt {
            self.space(1);
            self.r#else(&x.r#else);
            self.space(1);
            self.statement_block(&x.statement_block);
        }
    }

    /// Semantic action for non-terminal 'ReturnStatement'
    fn return_statement(&mut self, arg: &ReturnStatement) {
        self.r#return(&arg.r#return);
        self.space(1);
        self.expression(&arg.expression);
        self.semicolon(&arg.semicolon);
    }

    /// Semantic action for non-terminal 'BreakStatement'
    fn break_statement(&mut self, arg: &BreakStatement) {
        self.r#break(&arg.r#break);
        self.semicolon(&arg.semicolon);
    }

    /// Semantic action for non-terminal 'ForStatement'
    fn for_statement(&mut self, arg: &ForStatement) {
        let ascending_order = arg.for_statement_opt.is_none();
        let include_end = if let Some(x) = &arg.range.range_opt {
            matches!(*x.range_operator, RangeOperator::DotDotEqu(_))
        } else {
            true
        };
        let (beg, end) = if let Some(x) = &arg.range.range_opt {
            if ascending_order {
                (&arg.range.expression, &x.expression)
            } else {
                (&x.expression, &arg.range.expression)
            }
        } else {
            (&arg.range.expression, &arg.range.expression)
        };

        self.r#for(&arg.r#for);
        self.space(1);
        self.str("(");
        self.str("int");
        self.space(1);
        self.identifier(&arg.identifier);
        self.space(1);
        self.str("=");
        self.space(1);
        if !ascending_order && !include_end {
            if beg.unwrap_factor().is_none() {
                self.str("(");
                self.expression(beg);
                self.str(") - 1");
            } else {
                self.expression(beg);
                self.str(" - 1");
            }
        } else {
            self.expression(beg);
        }
        self.str(";");
        self.space(1);
        self.identifier(&arg.identifier);
        self.space(1);
        match (ascending_order, include_end) {
            (true, true) => self.str("<="),
            (true, false) => self.str("<"),
            _ => self.str(">="),
        }
        self.space(1);
        self.expression(end);
        self.str(";");
        self.space(1);
        if let Some(ref x) = arg.for_statement_opt0 {
            self.identifier(&arg.identifier);
            self.space(1);
            if ascending_order {
                self.assignment_operator(&x.assignment_operator);
            } else {
                // A reverse loop starts at the high bound with a `>=` guard, so
                // an additive step must be inverted to descend toward the bound;
                // emitting it verbatim would produce a non-terminating loop.
                let tok = &x.assignment_operator.assignment_operator_token;
                match tok.to_string().as_str() {
                    "+=" => self.token(&tok.replace("-=")),
                    "-=" => self.token(&tok.replace("+=")),
                    _ => self.assignment_operator(&x.assignment_operator),
                }
            }
            self.space(1);
            self.expression(&x.expression);
        } else {
            self.identifier(&arg.identifier);
            if ascending_order {
                self.str("++");
            } else {
                self.str("--");
            }
        }
        self.str(")");
        self.space(1);
        self.statement_block(&arg.statement_block);
    }

    /// Semantic action for non-terminal 'CaseStatement'
    fn case_statement(&mut self, arg: &CaseStatement) {
        if self.build_opt.expand_inside_operation {
            self.emit_expanded_case_statement(arg);
        } else {
            self.emit_case_statement(arg);
        }
    }

    /// Semantic action for non-terminal 'SwitchStatement'
    fn switch_statement(&mut self, arg: &SwitchStatement) {
        self.switch(&arg.switch);
        self.space(1);
        self.token_will_push(&arg.l_brace.l_brace_token.replace("(1'b1)"));
        // See `emit_case_statement`.
        self.align_reset();
        if self.mode == Mode::Align {
            self.aligner.disable_auto_finish_for(align_kind::EXPRESSION);
        }
        for (i, x) in arg.switch_statement_list.iter().enumerate() {
            self.newline_list(i);
            self.switch_item(&x.switch_item);
        }
        if self.mode == Mode::Align {
            self.aligner.enable_auto_finish_for(align_kind::EXPRESSION);
        }
        self.newline_list_post(arg.switch_statement_list.is_empty());
        self.token(&arg.r_brace.r_brace_token.replace("endcase"));
    }

    /// Semantic action for non-terminal 'SwitchItem'
    fn switch_item(&mut self, arg: &SwitchItem) {
        // See `formatter::case_item`.
        let estimate = match &*arg.switch_item_group {
            SwitchItemGroup::SwitchCondition(x) => {
                estimated_switch_condition_width(&x.switch_condition)
            }
            SwitchItemGroup::Defaul(_) => 0,
        };
        let isolate = estimate > self.wrap_isolation_threshold();
        if isolate {
            self.align_reset();
        }
        self.align_start(align_kind::EXPRESSION);
        match &*arg.switch_item_group {
            SwitchItemGroup::SwitchCondition(x) => {
                // See `formatter::case_condition`.
                self.expression(&x.switch_condition.expression);
                for x in &x.switch_condition.switch_condition_list {
                    self.group_begin();
                    self.comma(&x.comma);
                    self.soft_line();
                    self.expression(&x.expression);
                    self.group_end();
                }
            }
            SwitchItemGroup::Defaul(x) => self.defaul(&x.defaul),
        }
        self.align_finish(align_kind::EXPRESSION);
        if isolate {
            self.align_reset();
        }
        self.colon(&arg.colon);
        self.space(1);
        match &*arg.switch_item_group0 {
            SwitchItemGroup0::Statement(x) => self.statement(&x.statement),
            SwitchItemGroup0::StatementBlock(x) => {
                self.statement_block(&x.statement_block);
                // See `formatter::case_item`.
                self.align_reset();
            }
        }
    }

    /// Semantic action for non-terminal 'Attribute'
    fn attribute(&mut self, arg: &Attribute) {
        self.in_attribute = true;
        let identifier = arg.identifier.identifier_token.to_string();
        match identifier.as_str() {
            "ifdef" | "ifndef" | "elsif" | "else" => {
                let elsif_else = matches!(identifier.as_str(), "elsif" | "else");
                // For `elsif` / `else`, swallow the preceding
                // `[Hardline, "`endif"]` (optionally followed by a
                // trailing `Hardline`) so this branch lands directly
                // after the previous body.
                if elsif_else && matches!(self.mode, Mode::Build) {
                    let buf = self.doc_buffer.last_mut().unwrap();
                    let n = buf.len();
                    let pattern_at = |i: usize| -> bool {
                        i + 2 < buf.len()
                            && matches!(&buf[i], Doc::Hardline)
                            && matches!(&buf[i + 1], Doc::Text(s) if s.as_ref() == "`endif")
                    };
                    if n >= 3 && pattern_at(n - 3) && matches!(&buf[n - 1], Doc::Hardline) {
                        // [Hardline, Text("`endif"), Hardline_trailing]
                        // Remove the inner two; keep the trailing Hardline.
                        buf.remove(n - 3);
                        buf.remove(n - 3);
                    } else if n >= 2
                        && matches!(&buf[n - 1], Doc::Text(s) if s.as_ref() == "`endif")
                        && matches!(&buf[n - 2], Doc::Hardline)
                    {
                        // [Hardline, Text("`endif")] without trailing
                        // Hardline — drop the pair and emit a fresh
                        // Hardline so the elsif starts a new line.
                        buf.pop();
                        buf.pop();
                        buf.push(Doc::Hardline);
                    }
                }

                self.consume_adjust_line(&arg.identifier.identifier_token.token);
                self.str("`");
                self.identifier(&arg.identifier);

                if let Some(ref x) = arg.attribute_opt {
                    self.space(1);
                    if let AttributeItem::Identifier(x) = &*x.attribute_list.attribute_item {
                        self.identifier(&x.identifier);
                    }
                }

                self.newline();
                self.attribute.push(AttributeType::Ifdef);

                self.clear_adjust_line();
            }
            "sv" => {
                if let Some(ref x) = arg.attribute_opt
                    && let AttributeItem::StringLiteral(x) = &*x.attribute_list.attribute_item
                {
                    // Flush any deferred blank-line newline before the `(*`
                    // prefix so it does not land between `(*` and the text.
                    self.consume_adjust_line(&x.string_literal.string_literal_token.token);
                    self.str("(*");
                    self.space(1);
                    // Decode all string-literal escapes via the shared decoder
                    // (\\ \" \/ \b \f \n \r \t \uXXXX); a manual copy here
                    // previously decoded only \", doubling backslashes.
                    let raw = x.string_literal.string_literal_token.to_string();
                    let text = veryl_analyzer::value::unescape_string_literal_to_string(&raw);
                    self.token(&x.string_literal.string_literal_token.replace(&text));
                    self.space(1);
                    self.str("*)");
                    self.newline();
                }
            }
            "test" => {
                if let Some(ref x) = arg.attribute_opt
                    && let AttributeItem::Identifier(x) = &*x.attribute_list.attribute_item
                {
                    let test_name = x.identifier.identifier_token.to_string();
                    let text = format!(
                        "`ifdef __veryl_test_{}_{}__",
                        self.project_name.unwrap(),
                        test_name
                    );
                    self.token(&arg.hash_l_bracket.hash_l_bracket_token.replace(&text));
                    self.newline();
                    let mut wavedump = format!(
                        r##"    `ifdef __veryl_wavedump_{}_{}__
        module __veryl_wavedump;
            initial begin
                $dumpfile("{}.vcd");
                $dumpvars();
            end
        endmodule
    `endif
"##,
                        self.project_name.unwrap(),
                        test_name,
                        test_name
                    );

                    if self.newline != "\n" {
                        wavedump = wavedump.replace("\n", self.newline);
                    }

                    self.str(&wavedump);
                    self.attribute.push(AttributeType::Test);
                }
            }
            _ => (),
        }
        self.in_attribute = false;
    }

    /// Semantic action for non-terminal 'LetDeclaration'
    fn let_declaration(&mut self, arg: &LetDeclaration) {
        let is_tri = arg
            .let_declaration_opt
            .as_ref()
            .map(|opt| {
                opt.array_type
                    .scalar_type
                    .scalar_type_list
                    .iter()
                    .any(|x| matches!(x.type_modifier.as_ref(), TypeModifier::Tri(_)))
            })
            .unwrap_or(false);

        if let Some(ref opt) = arg.let_declaration_opt {
            self.scalar_type(&opt.array_type.scalar_type);
            self.space(1);
            self.align_start(align_kind::IDENTIFIER);
            self.identifier(&arg.identifier);
            self.align_finish(align_kind::IDENTIFIER);
            self.align_start(align_kind::ARRAY);
            if let Some(ref x) = opt.array_type.array_type_opt {
                self.space(1);
                self.array(&x.array);
            } else {
                let loc = self.align_last_location(align_kind::IDENTIFIER);
                self.align_dummy_location(align_kind::ARRAY, loc);
            }
            self.align_finish(align_kind::ARRAY);
        } else {
            self.emit_inferred_type(arg.identifier.identifier_token.token.id);
            self.space(1);
            self.align_start(align_kind::IDENTIFIER);
            self.identifier(&arg.identifier);
            self.align_finish(align_kind::IDENTIFIER);
            self.emit_inferred_array(arg.identifier.identifier_token.token.id);
            self.align_start(align_kind::ARRAY);
            let loc = self.align_last_location(align_kind::IDENTIFIER);
            self.align_dummy_location(align_kind::ARRAY, loc);
            self.align_finish(align_kind::ARRAY);
        }
        self.str(";");
        self.space(1);
        if is_tri {
            self.str("assign");
        } else {
            self.str("always_comb");
        }
        self.space(1);
        self.identifier(&arg.identifier);
        self.space(1);
        self.equ(&arg.equ);
        self.space(1);
        self.expression(&arg.expression);
        self.semicolon(&arg.semicolon);
    }

    /// Semantic action for non-terminal 'VarDeclaration'
    fn var_declaration(&mut self, arg: &VarDeclaration) {
        if let Some(ref opt) = arg.var_declaration_opt {
            self.scalar_type(&opt.array_type.scalar_type);
            self.space(1);
            self.align_start(align_kind::IDENTIFIER);
            self.identifier(&arg.identifier);
            self.align_finish(align_kind::IDENTIFIER);
            self.align_start(align_kind::ARRAY);
            if let Some(ref x) = opt.array_type.array_type_opt {
                self.space(1);
                self.array(&x.array);
            } else {
                let loc = self.align_last_location(align_kind::IDENTIFIER);
                self.align_dummy_location(align_kind::ARRAY, loc);
            }
            self.align_finish(align_kind::ARRAY);
        } else {
            self.emit_inferred_type(arg.identifier.identifier_token.token.id);
            self.space(1);
            self.align_start(align_kind::IDENTIFIER);
            self.identifier(&arg.identifier);
            self.align_finish(align_kind::IDENTIFIER);
            self.emit_inferred_array(arg.identifier.identifier_token.token.id);
        }
        self.semicolon(&arg.semicolon);
    }

    /// Semantic action for non-terminal 'ConstDeclaration'
    fn const_declaration(&mut self, arg: &ConstDeclaration) {
        self.r#const(&arg.r#const);
        self.space(1);
        let Some(ref opt) = arg.const_declaration_opt else {
            self.emit_inferred_type(arg.identifier.identifier_token.token.id);
            self.space(1);
            self.align_start(align_kind::IDENTIFIER);
            self.identifier(&arg.identifier);
            self.align_finish(align_kind::IDENTIFIER);
            self.emit_inferred_array(arg.identifier.identifier_token.token.id);
            self.space(1);
            self.equ(&arg.equ);
            self.space(1);
            self.expression(&arg.expression);
            self.semicolon(&arg.semicolon);
            return;
        };
        match &*opt.const_declaration_opt_group {
            ConstDeclarationOptGroup::ArrayType(x) => {
                if !self.is_implicit_scalar_type(&x.array_type.scalar_type) {
                    self.scalar_type(&x.array_type.scalar_type);
                    self.space(1);
                } else {
                    self.align_start(align_kind::TYPE);
                    self.align_dummy_location(
                        align_kind::TYPE,
                        Some(arg.r#const.const_token.token.into()),
                    );
                    self.align_finish(align_kind::TYPE);
                }
                self.align_start(align_kind::IDENTIFIER);
                self.identifier(&arg.identifier);
                self.align_finish(align_kind::IDENTIFIER);
                self.align_start(align_kind::ARRAY);
                if let Some(ref x) = x.array_type.array_type_opt {
                    self.space(1);
                    self.array(&x.array);
                } else {
                    let loc = self.align_last_location(align_kind::IDENTIFIER);
                    self.align_dummy_location(align_kind::ARRAY, loc);
                }
                self.align_finish(align_kind::ARRAY);
            }
            ConstDeclarationOptGroup::Type(x) => {
                self.align_start(align_kind::TYPE);
                if !self.is_implicit_type() {
                    self.r#type(&x.r#type);
                    self.space(1);
                } else {
                    self.align_dummy_location(
                        align_kind::TYPE,
                        Some(arg.r#const.const_token.token.into()),
                    );
                }
                self.align_finish(align_kind::TYPE);
                self.align_start(align_kind::IDENTIFIER);
                self.identifier(&arg.identifier);
                self.align_finish(align_kind::IDENTIFIER);
            }
        }
        self.space(1);
        self.equ(&arg.equ);
        self.space(1);
        self.expression(&arg.expression);
        self.semicolon(&arg.semicolon);
    }

    fn gen_declaration(&mut self, arg: &GenDeclaration) {
        let Some(r#type) = self.gen_declaration_type(arg) else {
            return;
        };

        self.token(&arg.r#gen.gen_token.replace("typedef"));
        self.space(1);
        self.str(&r#type);
        self.space(1);
        self.identifier(&arg.identifier);
        self.semicolon(&arg.semicolon);
    }

    /// Semantic action for non-terminal 'TypeDefDeclaration'
    fn type_def_declaration(&mut self, arg: &TypeDefDeclaration) {
        self.token(&arg.r#type.type_token.replace("typedef"));
        self.space(1);
        self.scalar_type(&arg.array_type.scalar_type);
        self.space(1);
        self.align_start(align_kind::IDENTIFIER);
        self.identifier(&arg.identifier);
        self.align_finish(align_kind::IDENTIFIER);
        if let Some(ato) = &arg.array_type.array_type_opt {
            self.space(1);
            self.align_start(align_kind::ARRAY);
            self.array(&ato.array);
            self.align_finish(align_kind::ARRAY);
        }
        self.semicolon(&arg.semicolon);
    }

    /// Semantic action for non-terminal 'AlwaysFfDeclaration'
    fn always_ff_declaration(&mut self, arg: &AlwaysFfDeclaration) {
        self.in_always_ff = true;
        if drives_non_portable_variable(arg) {
            self.token(&arg.always_ff.always_ff_token.replace("always"));
        } else {
            self.always_ff(&arg.always_ff);
        }
        self.space(1);
        self.str("@");
        self.space(1);
        if let Some(ref x) = arg.always_ff_declaration_opt {
            self.always_ff_explicit_event_list(&x.always_ff_event_list, arg);
        } else {
            self.always_ff_implicit_event_list(arg);
        }
        self.space(1);
        self.statement_block(&arg.statement_block);
        self.in_always_ff = false;
    }

    /// Semantic action for non-terminal 'AlwaysFfClock'
    fn always_ff_clock(&mut self, arg: &AlwaysFfClock) {
        if let Ok(symbol) = symbol_table::resolve(arg.hierarchical_identifier.as_ref()) {
            let clock_type = get_variable_type_kind(&symbol.found)
                .map(|x| match x {
                    TypeKind::ClockPosedge => ClockType::PosEdge,
                    TypeKind::ClockNegedge => ClockType::NegEdge,
                    TypeKind::Clock => self.build_opt.clock_type,
                    _ => unreachable!(),
                })
                .unwrap();

            match clock_type {
                ClockType::PosEdge => self.str("posedge"),
                ClockType::NegEdge => self.str("negedge"),
            }
            self.space(1);
            self.hierarchical_identifier(&arg.hierarchical_identifier);
        } else {
            unreachable!()
        }
    }

    /// Semantic action for non-terminal 'AlwaysFfReset'
    fn always_ff_reset(&mut self, arg: &AlwaysFfReset) {
        if let Ok(found) = symbol_table::resolve(arg.hierarchical_identifier.as_ref()) {
            let reset_type = get_variable_type_kind(&found.found)
                .map(|x| match x {
                    TypeKind::ResetAsyncHigh => ResetType::AsyncHigh,
                    TypeKind::ResetAsyncLow => ResetType::AsyncLow,
                    TypeKind::ResetSyncHigh => ResetType::SyncHigh,
                    TypeKind::ResetSyncLow => ResetType::SyncLow,
                    TypeKind::Reset => self.build_opt.reset_type,
                    _ => unreachable!(),
                })
                .unwrap();

            match reset_type {
                ResetType::AsyncHigh => {
                    self.str("posedge");
                    self.space(1);
                    self.hierarchical_identifier(&arg.hierarchical_identifier);
                }
                ResetType::AsyncLow => {
                    self.str("negedge");
                    self.space(1);
                    self.hierarchical_identifier(&arg.hierarchical_identifier);
                }
                _ => {}
            };

            let text = self.hierarchical_identifier_text(&arg.hierarchical_identifier);
            let token = arg
                .hierarchical_identifier
                .identifier
                .identifier_token
                .replace(&text);

            self.reset_signal = Some(token);
            self.reset_active_low = matches!(reset_type, ResetType::AsyncLow | ResetType::SyncLow);
        } else {
            unreachable!()
        }
    }

    /// Semantic action for non-terminal 'AlwaysCombDeclaration'
    fn always_comb_declaration(&mut self, arg: &AlwaysCombDeclaration) {
        self.always_comb(&arg.always_comb);
        self.space(1);
        self.statement_block(&arg.statement_block);
    }

    /// Semantic action for non-terminal 'AssignDeclaration'
    fn assign_declaration(&mut self, arg: &AssignDeclaration) {
        let idents: Vec<_> = arg.assign_destination.as_ref().into();
        let mut emit_assign = false;
        for ident in idents {
            if let Ok(symbol) = symbol_table::resolve(ident) {
                match &symbol.found.kind {
                    SymbolKind::Variable(x) if x.r#type.has_modifier(&SymTypeModifierKind::Tri) => {
                        emit_assign = true;
                    }
                    SymbolKind::Port(x) if x.r#type.has_modifier(&SymTypeModifierKind::Tri) => {
                        emit_assign = true;
                    }
                    _ => (),
                }
            } else {
                // External symbols may be tri-state
                emit_assign = true;
            }
        }
        if emit_assign {
            self.assign(&arg.assign);
        } else {
            self.token(&arg.assign.assign_token.replace("always_comb"));
        }
        self.space(1);
        self.assign_destination(&arg.assign_destination);
        self.space(1);
        self.equ(&arg.equ);
        self.space(1);
        self.expression(&arg.expression);
        self.semicolon(&arg.semicolon);
    }

    /// Semantic action for non-terminal 'AssignDestination'
    fn assign_destination(&mut self, arg: &AssignDestination) {
        match arg {
            AssignDestination::HierarchicalIdentifier(x) => {
                self.align_start(align_kind::IDENTIFIER);
                self.hierarchical_identifier(&x.hierarchical_identifier);
                self.align_finish(align_kind::IDENTIFIER);
            }
            AssignDestination::LBraceAssignConcatenationListRBrace(x) => {
                self.l_brace(&x.l_brace);
                self.assign_concatenation_list(&x.assign_concatenation_list);
                self.r_brace(&x.r_brace);
            }
        }
    }

    /// Semantic action for non-terminal 'AssignConcatenationList'
    fn assign_concatenation_list(&mut self, arg: &AssignConcatenationList) {
        self.assign_concatenation_item(&arg.assign_concatenation_item);
        for x in &arg.assign_concatenation_list_list {
            self.group_begin();
            self.comma(&x.comma);
            self.soft_line();
            self.assign_concatenation_item(&x.assign_concatenation_item);
            self.group_end();
        }
        if let Some(ref x) = arg.assign_concatenation_list_opt {
            self.comma(&x.comma);
        }
    }

    /// Semantic action for non-terminal 'ConnectDeclaration'
    fn connect_declaration(&mut self, arg: &ConnectDeclaration) {
        let token = &arg.hierarchical_identifier.identifier.identifier_token;
        let operation = connect_operation_table::get(&token.token).unwrap();

        let mut lhs_identifier = arg.hierarchical_identifier.clone();
        if operation.is_lhs_instance() {
            // remove modport path
            lhs_identifier.hierarchical_identifier_list0.pop();
        }
        let lhs_generic_map = {
            let symbol = symbol_table::resolve(lhs_identifier.as_ref()).unwrap();
            self.get_interface_generic_map(&symbol.found)
        };

        if let Some((ports, _)) = operation.get_ports_with_expression() {
            let output_ports: Vec<_> = ports
                .iter()
                .filter(|(_, direction)| matches!(direction, SymDirection::Output))
                .collect();
            let inout_ports: Vec<_> = ports
                .iter()
                .filter(|(_, direction)| matches!(direction, SymDirection::Inout))
                .collect();

            for (i, (port, _)) in output_ports.iter().enumerate() {
                if i == 0 {
                    self.token_will_push(&arg.connect.connect_token.replace("always_comb begin"));
                    self.newline_push();
                } else {
                    self.newline();
                    self.force_duplicated = true;
                }

                self.align_start(align_kind::IDENTIFIER);
                self.emit_connect_hierarchical_operand(&lhs_identifier, port);
                self.align_finish(align_kind::IDENTIFIER);

                self.space(1);
                self.token(&arg.diamond_operator.diamond_operator_token.replace("="));
                self.space(1);

                let cast_emitted =
                    self.emit_cast_for_connect_operand(token, port, &lhs_generic_map, None, None);
                self.expression(&arg.expression);

                if cast_emitted {
                    self.str(")");
                }
                self.semicolon(&arg.semicolon);

                if (i + 1) == output_ports.len() {
                    self.newline_pop();
                    self.str("end");
                }
            }
            self.align_reset();

            for (i, (port, _)) in inout_ports.iter().enumerate() {
                if i > 0 || !output_ports.is_empty() {
                    self.newline();
                    self.force_duplicated = true;
                }

                self.token(&arg.connect.connect_token.replace("assign"));
                self.space(1);

                self.align_start(align_kind::IDENTIFIER);
                self.emit_connect_hierarchical_operand(&lhs_identifier, port);
                self.align_finish(align_kind::IDENTIFIER);

                self.space(1);
                self.token(&arg.diamond_operator.diamond_operator_token.replace("="));
                self.space(1);

                let cast_emitted =
                    self.emit_cast_for_connect_operand(token, port, &lhs_generic_map, None, None);
                self.expression(&arg.expression);

                if cast_emitted {
                    self.str(")");
                }
                self.semicolon(&arg.semicolon);
            }

            self.align_reset();
            self.force_duplicated = false;
        } else {
            let connect_pairs = operation.get_connection_pairs();
            let input_output_pairs: Vec<_> = connect_pairs
                .iter()
                .filter(|x| matches!(x.1, SymDirection::Input | SymDirection::Output))
                .collect();
            let inout_piars: Vec<_> = connect_pairs
                .iter()
                .filter(|x| matches!(x.1, SymDirection::Inout))
                .collect();

            let mut rhs_identifier = arg.expression.unwrap_identifier().unwrap().clone();
            if operation.is_rhs_instance() {
                // remove modport path
                rhs_identifier.expression_identifier_list0.pop();
            }
            let rhs_generic_map = {
                let symbol = symbol_table::resolve(&rhs_identifier).unwrap();
                self.get_interface_generic_map(&symbol.found)
            };

            for (i, (lhs_symbol, lhs_direction, rhs_symbol, _)) in
                input_output_pairs.iter().enumerate()
            {
                if i == 0 {
                    self.token_will_push(&arg.connect.connect_token.replace("always_comb begin"));
                    self.newline_push();
                } else {
                    self.newline();
                    self.force_duplicated = true;
                }

                self.align_start(align_kind::IDENTIFIER);
                let (target, target_map, driver, driver_map) =
                    if matches!(lhs_direction, SymDirection::Output) {
                        self.emit_connect_hierarchical_operand(&lhs_identifier, lhs_symbol);
                        (&lhs_symbol, &lhs_generic_map, &rhs_symbol, &rhs_generic_map)
                    } else {
                        self.emit_connect_expression_operand(&rhs_identifier, rhs_symbol);
                        (&rhs_symbol, &rhs_generic_map, &lhs_symbol, &lhs_generic_map)
                    };
                self.align_finish(align_kind::IDENTIFIER);

                self.space(1);
                self.token(&arg.diamond_operator.diamond_operator_token.replace("="));
                self.space(1);

                let cast_emitted = self.emit_cast_for_connect_operand(
                    token,
                    target,
                    target_map,
                    Some(driver),
                    Some(driver_map),
                );
                if matches!(lhs_direction, SymDirection::Input) {
                    self.emit_connect_hierarchical_operand(&lhs_identifier, lhs_symbol);
                } else {
                    self.emit_connect_expression_operand(&rhs_identifier, rhs_symbol);
                }

                if cast_emitted {
                    self.str(")");
                }
                self.semicolon(&arg.semicolon);

                if (i + 1) == input_output_pairs.len() {
                    self.newline_pop();
                    self.str("end");
                }
            }
            self.align_reset();

            for (i, (lhs_symbol, _, rhs_symbol, _)) in inout_piars.iter().enumerate() {
                if i > 0 || !input_output_pairs.is_empty() {
                    self.newline();
                    self.force_duplicated = true;
                }

                self.token(&arg.connect.connect_token.replace("tran ("));
                self.emit_connect_hierarchical_operand(&lhs_identifier, lhs_symbol);
                self.str(",");
                self.space(1);
                self.emit_connect_expression_operand(&rhs_identifier, rhs_symbol);
                self.str(")");
                self.semicolon(&arg.semicolon);
            }

            self.force_duplicated = false;
        }
    }

    /// Semantic action for non-terminal 'ModportDeclaration'
    fn modport_declaration(&mut self, arg: &ModportDeclaration) {
        self.modport(&arg.modport);
        self.space(1);
        self.identifier(&arg.identifier);
        self.space(1);
        self.token_will_push(&arg.l_brace.l_brace_token.replace("("));
        self.newline_push();
        if let Some(ref x) = arg.modport_declaration_opt {
            self.modport_list(&x.modport_list);
        }
        if arg.modport_declaration_opt0.is_some() {
            self.emit_modport_default_member(arg);
        }
        self.newline_pop();
        self.clear_adjust_line();
        self.token(&arg.r_brace.r_brace_token.replace(")"));
        self.str(";");
    }

    /// Semantic action for non-terminal 'ModportList'
    fn modport_list(&mut self, arg: &ModportList) {
        self.modport_group(&arg.modport_group);
        for x in &arg.modport_list_list {
            self.comma(&x.comma);
            self.newline();
            self.modport_group(&x.modport_group);
        }
        if let Some(ref x) = arg.modport_list_opt {
            self.token(&x.comma.comma_token.replace(""));
        }
    }

    /// Semantic action for non-terminal 'ModportGroup'
    fn modport_group(&mut self, arg: &ModportGroup) {
        let pushed =
            self.emit_attributes(arg.modport_group_list.iter().map(|x| x.attribute.as_ref()));
        match &*arg.modport_group_group {
            ModportGroupGroup::LBraceModportListRBrace(x) => {
                self.modport_list(&x.modport_list);
            }
            ModportGroupGroup::ModportItem(x) => self.modport_item(&x.modport_item),
        }
        for _ in 0..pushed {
            self.attribute_end();
        }
    }

    /// Semantic action for non-terminal 'ModportItem'
    fn modport_item(&mut self, arg: &ModportItem) {
        self.direction(&arg.direction);
        self.space(1);
        self.align_start(align_kind::IDENTIFIER);
        self.identifier(&arg.identifier);
        self.align_finish(align_kind::IDENTIFIER);
    }

    /// Semantic action for non-terminal 'EnumDeclaration'
    fn enum_declaration(&mut self, arg: &EnumDeclaration) {
        let enum_symbol = symbol_table::resolve(arg.identifier.as_ref()).unwrap();
        let SymbolKind::Enum(ref r#enum) = enum_symbol.found.kind else {
            unreachable!();
        };
        self.enum_width = r#enum.width;
        self.emit_enum_implicit_valiant = matches!(
            r#enum.encoding,
            EnumEncodingItem::Onehot | EnumEncodingItem::Gray
        ) || enum_list_has_conditional_attribute(&arg.enum_list);

        self.token(
            &arg.r#enum
                .enum_token
                .append(&Some(String::from("typedef ")), &None),
        );
        self.space(1);
        if let Some(ref x) = arg.enum_declaration_opt {
            self.enum_type = Some(x.scalar_type.as_ref().clone());
            self.scalar_width = self.enum_width;
            self.emit_scalar_type(&x.scalar_type, false);
        } else {
            self.str(&format!("logic [{}-1:0]", self.enum_width));
        }
        self.space(1);
        self.token_will_push(&arg.l_brace.l_brace_token);
        self.newline_push();
        self.enum_list(&arg.enum_list);
        self.newline_pop();
        self.str("}");
        self.space(1);
        self.identifier(&arg.identifier);
        self.str(";");
        self.token(&arg.r_brace.r_brace_token.replace(""));

        self.enum_type = None;
    }

    /// Semantic action for non-terminal 'EnumList'
    fn enum_list(&mut self, arg: &EnumList) {
        self.enum_group(&arg.enum_group);
        for x in &arg.enum_list_list {
            self.comma(&x.comma);
            self.newline();
            self.enum_group(&x.enum_group);
        }
        if let Some(ref x) = arg.enum_list_opt {
            self.token(&x.comma.comma_token.replace(""));
        }
    }

    /// Semantic action for non-terminal 'EnumGroup'
    fn enum_group(&mut self, arg: &EnumGroup) {
        let pushed = self.emit_attributes(arg.enum_group_list.iter().map(|x| x.attribute.as_ref()));
        match &*arg.enum_group_group {
            EnumGroupGroup::LBraceEnumListRBrace(x) => {
                self.enum_list(&x.enum_list);
            }
            EnumGroupGroup::EnumItem(x) => self.enum_item(&x.enum_item),
        }
        for _ in 0..pushed {
            self.attribute_end();
        }
    }

    /// Semantic action for non-terminal 'EnumItem'
    fn enum_item(&mut self, arg: &EnumItem) {
        let member_symbol = symbol_table::resolve(arg.identifier.as_ref()).unwrap();
        let (prefix, value) = if let SymbolKind::EnumMember(member) = &member_symbol.found.kind {
            (member.prefix.clone(), member.value.clone())
        } else {
            unreachable!();
        };

        let token = identifier_token_with_prefix_suffix(
            &arg.identifier.identifier_token,
            &Some(format!("{prefix}_")),
            &None,
        );
        self.veryl_token(&token);
        if let Some(ref x) = arg.enum_item_opt {
            self.space(1);
            self.equ(&x.equ);
            self.space(1);
            if let Some(enum_type) = self.enum_type.as_ref().cloned() {
                self.str("$bits(");
                self.scalar_width = self.enum_width;
                self.force_duplicated = true;
                self.emit_scalar_type(&enum_type, false);
                self.force_duplicated = false;
                self.str(")");
            } else {
                self.str(&self.enum_width.to_string());
            }
            self.str("'(");
            self.expression(&x.expression);
            self.str(")");
        } else if self.emit_enum_implicit_valiant {
            self.str(&format!(
                " = {}'d{}",
                self.enum_width,
                value
                    .value()
                    .map(|x| x.to_string())
                    .unwrap_or_else(|| "0".to_string()),
            ));
        }
    }

    /// Semantic action for non-terminal 'StructUnionDeclaration'
    fn struct_union_declaration(&mut self, arg: &StructUnionDeclaration) {
        let symbol = symbol_table::resolve(arg.identifier.as_ref()).unwrap();
        let maps = self.get_generic_maps(&symbol.found);

        for (i, map) in maps.iter().enumerate() {
            if i != 0 {
                self.newline();
            }
            self.push_generic_map(map.clone());

            self.emit_generic_instance_name_comment(map);
            match &*arg.struct_union {
                StructUnion::Struct(x) => {
                    let prefix = Some(String::from("typedef "));
                    let suffix = Some(String::from(" packed"));
                    self.token(&x.r#struct.struct_token.append(&prefix, &suffix));
                }
                StructUnion::Union(x) => {
                    let prefix = Some(String::from("typedef "));
                    let suffix = Some(String::from(" packed"));
                    self.token(&x.union.union_token.append(&prefix, &suffix));
                }
            }
            self.space(1);
            self.token_will_push(&arg.l_brace.l_brace_token);
            self.newline_push();
            self.struct_union_list(&arg.struct_union_list);
            self.newline_pop();
            self.str("}");
            self.space(1);
            if map.generic() {
                self.emit_generic_instance_name(&arg.identifier.identifier_token, map, true);
            } else {
                self.identifier(&arg.identifier);
            }
            self.str(";");
            self.token(&arg.r_brace.r_brace_token.replace(""));

            self.pop_generic_map();
        }
    }

    /// Semantic action for non-terminal 'StructUnionList'
    fn struct_union_list(&mut self, arg: &StructUnionList) {
        // The ';' separators must land inside a member's `ifdef guard, like
        // comma() does — after `endif the preprocessor would keep a stray
        // ';' when the define is off.
        self.struct_union_group(&arg.struct_union_group);
        for x in &arg.struct_union_list_list {
            let popped = self.pop_trailing_endif_chain();
            self.token(&x.comma.comma_token.replace(";"));
            for d in popped.into_iter().rev() {
                self.emit_doc(d);
            }
            self.newline();
            self.struct_union_group(&x.struct_union_group);
        }
        let popped = self.pop_trailing_endif_chain();
        if let Some(ref x) = arg.struct_union_list_opt {
            self.token(&x.comma.comma_token.replace(";"));
        } else {
            self.str(";");
        }
        for d in popped.into_iter().rev() {
            self.emit_doc(d);
        }
    }

    /// Semantic action for non-terminal 'StructUnionGroup'
    fn struct_union_group(&mut self, arg: &StructUnionGroup) {
        let pushed = self.emit_attributes(
            arg.struct_union_group_list
                .iter()
                .map(|x| x.attribute.as_ref()),
        );
        match &*arg.struct_union_group_group {
            StructUnionGroupGroup::LBraceStructUnionListRBrace(x) => {
                self.struct_union_list(&x.struct_union_list);
            }
            StructUnionGroupGroup::StructUnionItem(x) => {
                self.struct_union_item(&x.struct_union_item)
            }
        }
        for _ in 0..pushed {
            self.attribute_end();
        }
    }

    /// Semantic action for non-terminal 'StructUnionItem'
    fn struct_union_item(&mut self, arg: &StructUnionItem) {
        self.scalar_type(&arg.scalar_type);
        self.space(1);
        self.align_start(align_kind::IDENTIFIER);
        self.identifier(&arg.identifier);
        self.align_finish(align_kind::IDENTIFIER);
    }

    /// Semantic action for non-terminal 'InitialDeclaration'
    fn initial_declaration(&mut self, arg: &InitialDeclaration) {
        self.initial(&arg.initial);
        self.space(1);
        self.statement_block(&arg.statement_block);
    }

    /// Semantic action for non-terminal 'FinalDeclaration'
    fn final_declaration(&mut self, arg: &FinalDeclaration) {
        self.r#final(&arg.r#final);
        self.space(1);
        self.statement_block(&arg.statement_block);
    }

    /// Semantic action for non-terminal 'InstDeclaration'
    fn inst_declaration(&mut self, arg: &InstDeclaration) {
        self.token(&arg.inst.inst_token.replace(""));
        self.emit_inst(
            &arg.inst.inst_token,
            &arg.component_instantiation,
            &arg.semicolon,
        );
    }

    /// Semantic action for non-terminal 'BindDeclaration'
    fn bind_declaration(&mut self, arg: &BindDeclaration) {
        self.bind(&arg.bind);
        self.space(1);
        self.scoped_identifier(&arg.scoped_identifier);
        self.space(1);
        self.emit_inst(
            &arg.bind.bind_token,
            &arg.component_instantiation,
            &arg.semicolon,
        );
    }

    /// Semantic action for non-terminal 'InstParameter'
    fn inst_parameter(&mut self, arg: &InstParameter) {
        self.hash(&arg.hash);
        self.token_will_push(&arg.l_paren.l_paren_token);
        self.newline_push();
        if let Some(ref x) = arg.inst_parameter_opt {
            self.inst_parameter_list(&x.inst_parameter_list);
        }
        self.newline_pop();
        self.r_paren(&arg.r_paren);
    }

    /// Semantic action for non-terminal 'InstParameterList'
    fn inst_parameter_list(&mut self, arg: &InstParameterList) {
        self.inst_parameter_group(&arg.inst_parameter_group);
        for x in &arg.inst_parameter_list_list {
            self.comma(&x.comma);
            self.newline();
            self.inst_parameter_group(&x.inst_parameter_group);
        }
        if let Some(ref x) = arg.inst_parameter_list_opt {
            self.token(&x.comma.comma_token.replace(""));
        }
    }

    /// Semantic action for non-terminal 'InstParameterGroup'
    fn inst_parameter_group(&mut self, arg: &InstParameterGroup) {
        let pushed = self.emit_attributes(
            arg.inst_parameter_group_list
                .iter()
                .map(|x| x.attribute.as_ref()),
        );
        match &*arg.inst_parameter_group_group {
            InstParameterGroupGroup::LBraceInstParameterListRBrace(x) => {
                self.inst_parameter_list(&x.inst_parameter_list);
            }
            InstParameterGroupGroup::InstParameterItem(x) => {
                self.inst_parameter_item(&x.inst_parameter_item)
            }
        }
        for _ in 0..pushed {
            self.attribute_end();
        }
    }

    /// Semantic action for non-terminal 'InstParameterItem'
    fn inst_parameter_item(&mut self, arg: &InstParameterItem) {
        self.str(".");
        self.align_start(align_kind::IDENTIFIER);
        self.identifier(&arg.identifier);
        self.align_finish(align_kind::IDENTIFIER);
        self.space(1);
        self.str("(");
        if let Some(ref x) = arg.inst_parameter_item_opt {
            self.token(&x.colon.colon_token.replace(""));
            self.align_start(align_kind::EXPRESSION);
            self.expression(&x.expression);
            self.align_finish(align_kind::EXPRESSION);
        } else {
            self.emit_inst_param_port_item_assigned_by_name(&arg.identifier);
        }
        self.str(")");
    }

    /// Semantic action for non-terminal 'InstPortList'
    fn inst_port_list(&mut self, arg: &InstPortList) {
        self.inst_port_group(&arg.inst_port_group);
        for x in &arg.inst_port_list_list {
            self.comma(&x.comma);
            self.newline();
            self.inst_port_group(&x.inst_port_group);
        }
        if let Some(ref x) = arg.inst_port_list_opt {
            self.token(&x.comma.comma_token.replace(""));
        }
    }

    /// Semantic action for non-terminal 'InstPortGroup'
    fn inst_port_group(&mut self, arg: &InstPortGroup) {
        let pushed = self.emit_attributes(
            arg.inst_port_group_list
                .iter()
                .map(|x| x.attribute.as_ref()),
        );
        match &*arg.inst_port_group_group {
            InstPortGroupGroup::LBraceInstPortListRBrace(x) => {
                self.inst_port_list(&x.inst_port_list);
            }
            InstPortGroupGroup::InstPortItem(x) => self.inst_port_item(&x.inst_port_item),
        }
        for _ in 0..pushed {
            self.attribute_end();
        }
    }

    /// Semantic action for non-terminal 'InstPortItem'
    fn inst_port_item(&mut self, arg: &InstPortItem) {
        let modport_entry = if let Some(table) = self.modport_connections_tables.last_mut() {
            table.remove(&arg.identifier.identifier_token)
        } else {
            None
        };

        if let Some(x) = modport_entry {
            let src_line = self.src_line;
            self.aligner.disable_auto_finish();
            self.clear_adjust_line();

            let connections: Vec<_> = x
                .connections
                .iter()
                .flat_map(|x| x.connections.iter())
                .collect();
            let last = connections.len().saturating_sub(1);
            for (i, connection) in connections.iter().enumerate() {
                if i > 0 {
                    self.newline();
                }
                self.defines_begin(&connection.defines);

                self.str(".");
                self.align_start(align_kind::IDENTIFIER);
                self.duplicated_token(&connection.port_target);
                self.align_finish(align_kind::IDENTIFIER);
                self.space(1);

                self.str("(");
                self.align_start(align_kind::EXPRESSION);
                self.duplicated_token(&connection.interface_target);
                self.align_finish(align_kind::EXPRESSION);
                self.str(")");

                if i != last {
                    self.str(",");
                }
                self.defines_end(&connection.defines);
                self.clear_adjust_line();
            }

            self.aligner.enable_auto_finish();
            self.src_line = src_line;
        } else {
            self.str(".");
            self.align_start(align_kind::IDENTIFIER);
            self.emit_port_identifier(&arg.identifier);
            self.align_finish(align_kind::IDENTIFIER);
            self.space(1);
            self.str("(");
            if let Some(ref x) = arg.inst_port_item_opt {
                self.token(&x.colon.colon_token.replace(""));
                self.align_start(align_kind::EXPRESSION);
                self.expression(&x.expression);
                self.align_finish(align_kind::EXPRESSION);
            } else {
                self.emit_inst_param_port_item_assigned_by_name(&arg.identifier);
            }
            self.str(")");
        }
    }

    /// Semantic action for non-terminal 'WithParameter'
    fn with_parameter(&mut self, arg: &WithParameter) {
        if let Some(ref x) = arg.with_parameter_opt {
            self.hash(&arg.hash);
            self.token_will_push(&arg.l_paren.l_paren_token);
            self.newline_push();
            self.with_parameter_list(&x.with_parameter_list);
            self.newline_pop();
            self.r_paren(&arg.r_paren);
        } else {
            self.hash(&arg.hash);
            self.l_paren(&arg.l_paren);
            self.r_paren(&arg.r_paren);
        }
    }

    /// Semantic action for non-terminal 'WithParameterList'
    fn with_parameter_list(&mut self, arg: &WithParameterList) {
        self.with_parameter_group(&arg.with_parameter_group);
        for x in &arg.with_parameter_list_list {
            self.comma(&x.comma);
            self.newline();
            self.with_parameter_group(&x.with_parameter_group);
        }
        if let Some(ref x) = arg.with_parameter_list_opt {
            self.token(&x.comma.comma_token.replace(""));
        }
    }

    /// Semantic action for non-terminal 'WithParameterGroup'
    fn with_parameter_group(&mut self, arg: &WithParameterGroup) {
        let pushed = self.emit_attributes(
            arg.with_parameter_group_list
                .iter()
                .map(|x| x.attribute.as_ref()),
        );
        match &*arg.with_parameter_group_group {
            WithParameterGroupGroup::LBraceWithParameterListRBrace(x) => {
                self.with_parameter_list(&x.with_parameter_list);
            }
            WithParameterGroupGroup::WithParameterItem(x) => {
                self.with_parameter_item(&x.with_parameter_item)
            }
        }
        for _ in 0..pushed {
            self.attribute_end();
        }
    }

    /// Semantic action for non-terminal 'WithParameterItem'
    fn with_parameter_item(&mut self, arg: &WithParameterItem) {
        self.align_start(align_kind::PARAMETER);
        match &*arg.with_parameter_item_group {
            WithParameterItemGroup::Param(x) => self.param(&x.param),
            WithParameterItemGroup::Const(x) => self.r#const(&x.r#const),
        };
        self.align_finish(align_kind::PARAMETER);
        self.space(1);
        match &*arg.with_parameter_item_group0 {
            WithParameterItemGroup0::ArrayType(x) => {
                if !self.is_implicit_scalar_type(&x.array_type.scalar_type) {
                    self.scalar_type(&x.array_type.scalar_type);
                    self.space(1);
                } else {
                    self.align_start(align_kind::TYPE);
                    let loc = self.align_last_location(align_kind::PARAMETER);
                    self.align_dummy_location(align_kind::TYPE, loc);
                    self.align_finish(align_kind::TYPE);
                }
                self.align_start(align_kind::IDENTIFIER);
                self.identifier(&arg.identifier);
                self.align_finish(align_kind::IDENTIFIER);
                self.align_start(align_kind::ARRAY);
                if let Some(ref x) = x.array_type.array_type_opt {
                    self.space(1);
                    self.array(&x.array);
                } else {
                    let loc = self.align_last_location(align_kind::IDENTIFIER);
                    self.align_dummy_location(align_kind::ARRAY, loc);
                }
                self.align_finish(align_kind::ARRAY);
            }
            WithParameterItemGroup0::Type(x) => {
                self.align_start(align_kind::TYPE);
                if !self.is_implicit_type() {
                    self.r#type(&x.r#type);
                    self.space(1);
                } else {
                    let loc = self.align_last_location(align_kind::PARAMETER);
                    self.align_dummy_location(align_kind::TYPE, loc);
                }
                self.align_finish(align_kind::TYPE);
                self.align_start(align_kind::IDENTIFIER);
                self.identifier(&arg.identifier);
                self.align_finish(align_kind::IDENTIFIER);
            }
        }

        if let Some(ref x) = arg.with_parameter_item_opt {
            self.space(1);
            self.equ(&x.equ);
            self.space(1);
            self.align_start(align_kind::EXPRESSION);
            self.expression(&x.expression);
            self.align_finish(align_kind::EXPRESSION);
        }
    }

    /// Semantic action for non-terminal 'PortDeclaration'
    fn port_declaration(&mut self, arg: &PortDeclaration) {
        if let Some(ref x) = arg.port_declaration_opt {
            self.token_will_push(&arg.l_paren.l_paren_token);
            self.newline_push();
            self.port_declaration_list(&x.port_declaration_list);
            self.newline_pop();
            self.r_paren(&arg.r_paren);
        } else {
            self.l_paren(&arg.l_paren);
            self.r_paren(&arg.r_paren);
        }
        self.align_reset();
    }

    /// Semantic action for non-terminal 'PortDeclarationList'
    fn port_declaration_list(&mut self, arg: &PortDeclarationList) {
        self.port_declaration_group(&arg.port_declaration_group);
        for x in &arg.port_declaration_list_list {
            self.comma(&x.comma);
            self.newline();
            self.port_declaration_group(&x.port_declaration_group);
        }
        if let Some(ref x) = arg.port_declaration_list_opt {
            self.token(&x.comma.comma_token.replace(""));
        }
    }

    /// Semantic action for non-terminal 'PortDeclarationGroup'
    fn port_declaration_group(&mut self, arg: &PortDeclarationGroup) {
        let pushed = self.emit_attributes(
            arg.port_declaration_group_list
                .iter()
                .map(|x| x.attribute.as_ref()),
        );
        match &*arg.port_declaration_group_group {
            PortDeclarationGroupGroup::LBracePortDeclarationListRBrace(x) => {
                self.port_declaration_list(&x.port_declaration_list);
            }
            PortDeclarationGroupGroup::PortDeclarationItem(x) => {
                self.port_declaration_item(&x.port_declaration_item)
            }
        }
        for _ in 0..pushed {
            self.attribute_end();
        }
    }

    /// Semantic action for non-terminal 'PortDeclarationItem'
    fn port_declaration_item(&mut self, arg: &PortDeclarationItem) {
        match &*arg.port_declaration_item_group {
            PortDeclarationItemGroup::PortTypeConcrete(x) => {
                let modport_entry = if let Some(table) = &self.modport_ports_table {
                    table.get(&arg.identifier.identifier_token.token)
                } else {
                    None
                };

                if let Some(entry) = modport_entry {
                    self.generic_map.push(entry.generic_maps.to_owned());

                    let src_line = self.src_line;
                    let emit_package_prefix = self.emit_package_prefix;
                    self.aligner.disable_auto_finish();
                    self.clear_adjust_line();
                    self.in_direction_with_var = true;
                    self.emit_package_prefix = true;

                    // Each port carries its comma inside its own guard so the
                    // comma vanishes with it. A guarded last port has none, and is
                    // rejected as an unexpandable modport instead.
                    let ports: Vec<_> = entry.ports.iter().flat_map(|x| x.ports.iter()).collect();
                    let last = ports.len().saturating_sub(1);
                    for (i, port) in ports.iter().enumerate() {
                        if i > 0 {
                            self.newline();
                        }
                        self.defines_begin(&port.defines);
                        let array_type = port.r#type.array_type.as_ref().unwrap();

                        self.align_start(align_kind::DIRECTION);
                        self.duplicated_token(&port.direction_token);
                        self.align_finish(align_kind::DIRECTION);
                        self.space(1);

                        // The member's type and dimensions name the parameters
                        // of the interface it was mixed in from.
                        let mixin = port.mixin_map.clone();
                        if let Some(map) = &mixin {
                            self.generic_map.push(vec![map.clone()]);
                        }
                        self.scalar_type(&array_type.scalar_type);
                        self.space(1);

                        self.align_start(align_kind::IDENTIFIER);
                        self.duplicated_token(&port.identifier);
                        self.align_finish(align_kind::IDENTIFIER);

                        if let Some(ref x) = array_type.array_type_opt {
                            self.space(1);
                            self.array(&x.array);
                        } else {
                            let loc = self.align_last_location(align_kind::IDENTIFIER);
                            self.align_dummy_location(align_kind::ARRAY, loc);
                        }
                        self.align_finish(align_kind::ARRAY);
                        if mixin.is_some() {
                            self.generic_map.pop();
                        }

                        if i != last {
                            self.str(",");
                        }
                        self.defines_end(&port.defines);
                        self.clear_adjust_line();
                    }

                    self.generic_map.pop();
                    self.aligner.enable_auto_finish();
                    self.src_line = src_line;
                    self.in_direction_with_var = false;
                    self.emit_package_prefix = emit_package_prefix;
                } else {
                    let x = x.port_type_concrete.as_ref();
                    self.direction(&x.direction);
                    match x.direction.as_ref() {
                        Direction::Modport(_) => {
                            self.in_direction_modport = true;
                        }
                        Direction::Input(_) | Direction::Output(_) => {
                            self.in_direction_with_var = true;
                            self.space(1);
                        }
                        _ => {
                            self.space(1);
                        }
                    }
                    self.scalar_type(&x.array_type.scalar_type);
                    self.space(1);
                    self.align_start(align_kind::IDENTIFIER);
                    self.identifier(&arg.identifier);
                    self.align_finish(align_kind::IDENTIFIER);
                    self.align_start(align_kind::ARRAY);
                    if let Some(ref x) = x.array_type.array_type_opt {
                        self.space(1);
                        self.array(&x.array);
                    } else {
                        let loc = self.align_last_location(align_kind::IDENTIFIER);
                        self.align_dummy_location(align_kind::ARRAY, loc);
                    }
                    self.align_finish(align_kind::ARRAY);
                    self.in_direction_modport = false;
                    self.in_direction_with_var = false;
                }
            }
            PortDeclarationItemGroup::PortTypeAbstract(x) => {
                let x = x.port_type_abstract.as_ref();
                self.interface(&x.interface);
                if let Some(ref x) = x.port_type_abstract_opt0 {
                    self.str(".");
                    self.identifier(&x.identifier);
                }
                self.space(1);
                self.align_start(align_kind::IDENTIFIER);
                self.identifier(&arg.identifier);
                self.align_finish(align_kind::IDENTIFIER);
                self.align_start(align_kind::ARRAY);
                if let Some(ref x) = x.port_type_abstract_opt1 {
                    self.space(1);
                    self.array(&x.array);
                } else {
                    let loc = self.align_last_location(align_kind::IDENTIFIER);
                    self.align_dummy_location(align_kind::ARRAY, loc);
                }
                self.align_finish(align_kind::ARRAY);
            }
        }
    }

    /// Semantic action for non-terminal 'Direction'
    fn direction(&mut self, arg: &Direction) {
        if !matches!(arg, Direction::Modport(_)) {
            self.align_start(align_kind::DIRECTION);
        }
        match arg {
            Direction::Input(x) => self.input(&x.input),
            Direction::Output(x) => self.output(&x.output),
            Direction::Inout(x) => self.inout(&x.inout),
            Direction::Modport(_) => (),
            Direction::Import(x) => self.import(&x.import),
        };
        if !matches!(arg, Direction::Modport(_)) {
            self.align_finish(align_kind::DIRECTION);
        }
    }

    /// Semantic action for non-terminal 'FunctionDeclaration'
    fn function_declaration(&mut self, arg: &FunctionDeclaration) {
        let symbol = symbol_table::resolve(arg.identifier.as_ref()).unwrap();
        let maps = self.get_generic_maps(&symbol.found);

        for (i, map) in maps.iter().enumerate() {
            if i != 0 {
                self.newline();
            }
            self.push_generic_map(map.clone());

            if let SymbolKind::Function(ref x) = symbol.found.kind {
                let modport_ports_table = ExpandedModportPortTable::create(
                    &x.ports,
                    &self.get_generic_map(),
                    &arg.identifier.identifier_token,
                    &symbol.found.namespace,
                    true,
                    &self.into(),
                );
                if !modport_ports_table.is_empty() {
                    self.modport_ports_table = Some(modport_ports_table);
                }
            }

            self.emit_generic_instance_name_comment(map);
            self.function(&arg.function);
            self.space(1);
            self.str("automatic");
            self.space(1);
            if let Some(ref x) = arg.function_declaration_opt1 {
                self.emit_scalar_type(&x.scalar_type, false);
            } else {
                self.str("void");
            }
            self.space(1);
            if map.generic() {
                self.emit_generic_instance_name(&arg.identifier.identifier_token, map, true);
            } else {
                self.identifier(&arg.identifier);
            }
            if let Some(ref x) = arg.function_declaration_opt0 {
                self.port_declaration(&x.port_declaration);
                self.space(1);
            }
            if let Some(ref x) = arg.function_declaration_opt1 {
                self.token(&x.minus_g_t.minus_g_t_token.replace(""));
            }
            self.str(";");
            self.emit_statement_block(&arg.statement_block, "", "endfunction", Some(&symbol.found));

            self.pop_generic_map();
            self.align_reset();
        }

        self.modport_ports_table = None;
    }

    /// Semantic action for non-terminal 'ImportDeclaration'
    fn import_declaration(&mut self, arg: &ImportDeclaration) {
        if !self.in_generate_block.is_empty() {
            self.emit_import_declaration(arg, false);
        } else {
            // emit comments after import declaration which is moved.
            // We want `process_comment` to compute `leading_newlines` from
            // the semicolon's own line so `Doc::Comments` carries the
            // correct gap into the renderer.
            self.src_line = arg.semicolon.semicolon_token.token.line;
            self.deferred_comment(&arg.semicolon.semicolon_token.comments, false);
        }
    }

    /// Semantic action for non-terminal 'MixinDeclaration'
    fn mixin_declaration(&mut self, arg: &MixinDeclaration) {
        let path: GenericSymbolPath = arg.scoped_identifier.as_ref().into();

        let (source_symbol, source_path) = self.resolve_generic_path(&path, None);
        let source_symbol = source_symbol.unwrap();

        if source_symbol.found.is_interface(false) {
            self.emit_mixin_interface(&source_symbol.found, &source_path);
        } else {
            unreachable!();
        }
    }

    /// Semantic action for non-terminal 'UnsafeBlock'
    fn unsafe_block(&mut self, arg: &UnsafeBlock) {
        for (i, x) in arg.unsafe_block_list.iter().enumerate() {
            if i != 0 {
                self.newline();
            }
            self.generate_group(&x.generate_group);
        }
    }

    /// Semantic action for non-terminal 'ModuleDeclaration'
    fn module_declaration(&mut self, arg: &ModuleDeclaration) {
        let symbol = symbol_table::resolve(arg.identifier.as_ref()).unwrap();
        let ports = if let SymbolKind::Module(ref x) = symbol.found.kind {
            // Native test and testbench modules don't need SV output (simulator runs them directly via IR)
            if matches!(&x.test, Some(test) if matches!(test.r#type, TestType::Native))
                || x.testbench
            {
                return;
            }
            self.default_clock = x.default_clock;
            self.default_reset = x.default_reset;
            x.ports.clone()
        } else {
            unreachable!()
        };
        let empty_header =
            arg.module_declaration_opt1.is_none() && arg.module_declaration_opt2.is_none();

        let maps = self.get_generic_maps(&symbol.found);
        for (i, map) in maps.iter().enumerate() {
            if i != 0 {
                self.newline();
            }
            self.push_generic_map(map.clone());

            let modport_ports_table = ExpandedModportPortTable::create(
                &ports,
                &self.get_generic_map(),
                &arg.identifier.identifier_token,
                &symbol.found.inner_namespace(),
                false,
                &self.into(),
            );
            if !modport_ports_table.is_empty() {
                self.modport_ports_table = Some(modport_ports_table);
            }

            self.emit_generic_instance_name_comment(map);
            self.module(&arg.module);
            self.space(1);
            if map.generic() {
                self.emit_generic_instance_name(&arg.identifier.identifier_token, map, false);
            } else {
                let context: SymbolContext = self.into();
                let text = format!(
                    "{}{}",
                    namespace_string(&symbol.found.namespace, &symbol.generic_tables, &context),
                    arg.identifier.identifier_token
                );
                self.veryl_token(&arg.identifier.identifier_token.replace(&text));
            }

            let mut import_declarations = self.file_scope_import.clone();
            import_declarations.append(&mut arg.collect_import_declarations());
            if !import_declarations.is_empty() && !empty_header {
                self.newline_push();
                for (i, x) in import_declarations.iter().enumerate() {
                    if i != 0 {
                        self.newline();
                    }
                    self.emit_import_declaration(x, true);
                }
                self.newline_pop();
            }

            if let Some(ref x) = arg.module_declaration_opt1 {
                if import_declarations.is_empty() {
                    self.space(1);
                }
                self.with_parameter(&x.with_parameter);
            }
            if let Some(ref x) = arg.module_declaration_opt2 {
                if import_declarations.is_empty() || arg.module_declaration_opt1.is_some() {
                    self.space(1);
                }
                self.port_declaration(&x.port_declaration);
            }
            self.token_will_push(&arg.l_brace.l_brace_token.replace(";"));
            let n_typedefs = self.emit_generic_type_typedefs(&symbol.found);
            for (i, x) in arg.module_declaration_list.iter().enumerate() {
                self.newline_list(n_typedefs + i);
                if i == 0 && !import_declarations.is_empty() && empty_header {
                    for x in &import_declarations {
                        self.emit_import_declaration(x, true);
                        self.newline();
                    }
                }
                if i == 0 && self.modport_ports_table.is_some() {
                    self.emit_expanded_modport_connections();
                    self.modport_ports_table = None;
                }
                self.module_group(&x.module_group);
            }
            self.emit_global_functions(&symbol.found);
            self.newline_list_post(arg.module_declaration_list.is_empty() && n_typedefs == 0);
            self.token(&arg.r_brace.r_brace_token.replace("endmodule"));

            self.pop_generic_map();
            self.align_reset();
        }

        self.default_clock = None;
        self.default_reset = None;
    }

    /// Semantic action for non-terminal 'ModuleGroup'
    fn module_group(&mut self, arg: &ModuleGroup) {
        let pushed =
            self.emit_attributes(arg.module_group_list.iter().map(|x| x.attribute.as_ref()));
        match &*arg.module_group_group {
            ModuleGroupGroup::LBraceModuleGroupGroupListRBrace(x) => {
                for (i, x) in x.module_group_group_list.iter().enumerate() {
                    if i != 0 {
                        self.newline();
                    }
                    self.module_group(&x.module_group);
                }
            }
            ModuleGroupGroup::ModuleItem(x) => self.module_item(&x.module_item),
        }
        for _ in 0..pushed {
            self.attribute_end();
        }
    }

    /// Semantic action for non-terminal 'InterfaceDeclaration'
    fn interface_declaration(&mut self, arg: &InterfaceDeclaration) {
        let symbol = symbol_table::resolve(arg.identifier.as_ref()).unwrap();

        let maps = self.get_generic_maps(&symbol.found);
        for (i, map) in maps.iter().enumerate() {
            if i != 0 {
                self.newline();
            }
            self.push_generic_map(map.clone());

            self.emit_inline_types_package(arg, &symbol.found, map);
            self.emit_generic_instance_name_comment(map);
            self.interface(&arg.interface);
            self.space(1);
            if map.generic() {
                self.emit_generic_instance_name(&arg.identifier.identifier_token, map, false);
            } else {
                let context: SymbolContext = self.into();
                let text = format!(
                    "{}{}",
                    namespace_string(&symbol.found.namespace, &symbol.generic_tables, &context),
                    arg.identifier.identifier_token
                );
                self.veryl_token(&arg.identifier.identifier_token.replace(&text));
            }

            let mut import_declarations = self.file_scope_import.clone();
            import_declarations.append(&mut arg.collect_import_declarations());
            if !import_declarations.is_empty() && symbol.found.kind.has_parameters() {
                self.newline_push();
                self.emit_imports_in_interface(&import_declarations);
                self.newline_pop();
            }

            if let Some(ref x) = arg.interface_declaration_opt1 {
                if import_declarations.is_empty() {
                    self.space(1);
                }
                self.with_parameter(&x.with_parameter);
            }

            self.token_will_push(&arg.l_brace.l_brace_token.replace(";"));
            self.emit_interface_body(arg, &symbol.found, &import_declarations, false);
            self.token(&arg.r_brace.r_brace_token.replace("endinterface"));

            self.pop_generic_map();
            self.align_reset();
        }
    }

    /// Semantic action for non-terminal 'InterfaceGroup'
    fn interface_group(&mut self, arg: &InterfaceGroup) {
        let pushed = self.emit_attributes(
            arg.interface_group_list
                .iter()
                .map(|x| x.attribute.as_ref()),
        );
        match &*arg.interface_group_group {
            InterfaceGroupGroup::LBraceInterfaceGroupGroupListRBrace(x) => {
                for (i, x) in x.interface_group_group_list.iter().enumerate() {
                    if i != 0 {
                        self.newline();
                    }
                    self.interface_group(&x.interface_group);
                }
            }
            InterfaceGroupGroup::InterfaceItem(x) => self.interface_item(&x.interface_item),
        }
        for _ in 0..pushed {
            self.attribute_end();
        }
    }

    /// Semantic action for non-terminal 'GenerateIfDeclaration'
    fn generate_if_declaration(&mut self, arg: &GenerateIfDeclaration) {
        self.r#if(&arg.r#if);
        self.space(1);
        self.str("(");
        self.expression(&arg.expression);
        self.str(")");
        self.space(1);
        self.generate_named_block(&arg.generate_named_block);
        // An unlabeled branch takes the label of this `if`, not that of a
        // block nested in the previous branch. Comments stay with the `if`.
        let mut label = emitting_identifier_token(
            &arg.generate_named_block.identifier.identifier_token,
            None,
            &self.build_opt,
        );
        label.comments.clear();
        for x in &arg.generate_if_declaration_list {
            self.default_block = Some(label.clone());
            self.space(1);
            self.r#else(&x.r#else);
            self.space(1);
            self.r#if(&x.r#if);
            self.space(1);
            self.str("(");
            self.expression(&x.expression);
            self.str(")");
            self.space(1);
            self.generate_optional_named_block(&x.generate_optional_named_block);
        }
        if let Some(ref x) = arg.generate_if_declaration_opt {
            self.default_block = Some(label);
            self.space(1);
            self.r#else(&x.r#else);
            self.space(1);
            self.generate_optional_named_block(&x.generate_optional_named_block);
        }
    }

    /// Semantic action for non-terminal 'GenerateForDeclaration'
    fn generate_for_declaration(&mut self, arg: &GenerateForDeclaration) {
        let ascending_order = arg.generate_for_declaration_opt.is_none();
        let include_end = if let Some(x) = &arg.range.range_opt {
            matches!(*x.range_operator, RangeOperator::DotDotEqu(_))
        } else {
            true
        };
        let (beg, end) = if let Some(x) = &arg.range.range_opt {
            if ascending_order {
                (&arg.range.expression, &x.expression)
            } else {
                (&x.expression, &arg.range.expression)
            }
        } else {
            (&arg.range.expression, &arg.range.expression)
        };

        self.r#for(&arg.r#for);
        self.space(1);
        self.str("(");
        self.str("genvar");
        self.space(1);
        self.identifier(&arg.identifier);
        self.space(1);
        self.str("=");
        self.space(1);
        if !ascending_order && !include_end {
            if beg.unwrap_factor().is_none() {
                self.str("(");
                self.expression(beg);
                self.str(") - 1");
            } else {
                self.expression(beg);
                self.str(" - 1");
            }
        } else {
            self.expression(beg);
        }
        self.str(";");
        self.space(1);
        self.identifier(&arg.identifier);
        self.space(1);
        match (ascending_order, include_end) {
            (true, true) => self.str("<="),
            (true, false) => self.str("<"),
            _ => self.str(">="),
        }
        self.space(1);
        self.expression(end);
        self.str(";");
        self.space(1);
        if let Some(ref x) = arg.generate_for_declaration_opt0 {
            self.identifier(&arg.identifier);
            self.space(1);
            if ascending_order {
                self.assignment_operator(&x.assignment_operator);
            } else {
                // A reverse loop starts at the high bound with a `>=` guard, so
                // an additive step must be inverted to descend toward the bound;
                // emitting it verbatim would produce a non-terminating loop.
                let tok = &x.assignment_operator.assignment_operator_token;
                match tok.to_string().as_str() {
                    "+=" => self.token(&tok.replace("-=")),
                    "-=" => self.token(&tok.replace("+=")),
                    _ => self.assignment_operator(&x.assignment_operator),
                }
            }
            self.space(1);
            self.expression(&x.expression);
        } else {
            self.identifier(&arg.identifier);
            if ascending_order {
                self.str("++");
            } else {
                self.str("--");
            }
        }
        self.str(")");
        self.space(1);
        self.generate_named_block(&arg.generate_named_block);
    }

    /// Semantic action for non-terminal 'GenerateBlockDeclaration'
    fn generate_block_declaration(&mut self, arg: &GenerateBlockDeclaration) {
        self.emit_generate_named_block(&arg.generate_named_block, "if (1) ");
    }

    /// Semantic action for non-terminal 'GenerateNamedBlock'
    fn generate_named_block(&mut self, arg: &GenerateNamedBlock) {
        self.emit_generate_named_block(arg, "");
    }

    /// Semantic action for non-terminal 'GenerateOptionalNamedBlock'
    fn generate_optional_named_block(&mut self, arg: &GenerateOptionalNamedBlock) {
        self.in_generate_block.push(());

        self.str("begin");
        if let Some(ref x) = arg.generate_optional_named_block_opt {
            self.space(1);
            self.colon(&x.colon);
            self.identifier(&x.identifier);
        } else {
            self.space(1);
            self.str(":");
            self.veryl_token(&self.default_block.clone().unwrap());
        }
        self.token_will_push(&arg.l_brace.l_brace_token.replace(""));
        for (i, x) in arg.generate_optional_named_block_list.iter().enumerate() {
            self.newline_list(i);
            self.generate_group(&x.generate_group);
        }
        self.newline_list_post(arg.generate_optional_named_block_list.is_empty());
        self.token(&arg.r_brace.r_brace_token.replace("end"));

        self.in_generate_block.pop();
    }

    /// Semantic action for non-terminal 'GenerateGroup'
    fn generate_group(&mut self, arg: &GenerateGroup) {
        let pushed =
            self.emit_attributes(arg.generate_group_list.iter().map(|x| x.attribute.as_ref()));
        match &*arg.generate_group_group {
            GenerateGroupGroup::LBraceGenerateGroupGroupListRBrace(x) => {
                for (i, x) in x.generate_group_group_list.iter().enumerate() {
                    if i != 0 {
                        self.newline();
                    }
                    self.generate_group(&x.generate_group);
                }
            }
            GenerateGroupGroup::GenerateItem(x) => self.generate_item(&x.generate_item),
        }
        for _ in 0..pushed {
            self.attribute_end();
        }
    }

    /// Semantic action for non-terminal 'PackageDeclaration'
    fn package_declaration(&mut self, arg: &PackageDeclaration) {
        let symbol = symbol_table::resolve(arg.identifier.as_ref()).unwrap();
        let maps = self.get_generic_maps(&symbol.found);

        for (i, map) in maps.iter().enumerate() {
            if i != 0 {
                self.newline();
            }
            self.push_generic_map(map.clone());

            self.emit_generic_instance_name_comment(map);
            self.package(&arg.package);
            self.space(1);
            if map.generic() {
                self.emit_generic_instance_name(&arg.identifier.identifier_token, map, false);
            } else {
                let context: SymbolContext = self.into();
                let text = format!(
                    "{}{}",
                    namespace_string(&symbol.found.namespace, &symbol.generic_tables, &context),
                    arg.identifier.identifier_token
                );
                self.veryl_token(&arg.identifier.identifier_token.replace(&text));
            }
            self.token_will_push(&arg.l_brace.l_brace_token.replace(";"));
            let n_typedefs = self.emit_generic_type_typedefs(&symbol.found);
            for (i, x) in arg.package_declaration_list.iter().enumerate() {
                self.newline_list(n_typedefs + i);
                if i == 0 {
                    let mut import_declarations = self.file_scope_import.clone();
                    import_declarations.append(&mut arg.collect_import_declarations());
                    for x in import_declarations {
                        self.emit_import_declaration(&x, true);
                        self.newline();
                    }
                }
                self.package_group(&x.package_group);
            }
            self.emit_global_functions(&symbol.found);
            self.newline_list_post(arg.package_declaration_list.is_empty() && n_typedefs == 0);
            self.token(&arg.r_brace.r_brace_token.replace("endpackage"));

            self.pop_generic_map();
            self.align_reset();
        }
    }

    /// Semantic action for non-terminal 'PackageGroup'
    fn package_group(&mut self, arg: &PackageGroup) {
        let pushed =
            self.emit_attributes(arg.package_group_list.iter().map(|x| x.attribute.as_ref()));
        match &*arg.package_group_group {
            PackageGroupGroup::LBracePackageGroupGroupListRBrace(x) => {
                for (i, x) in x.package_group_group_list.iter().enumerate() {
                    if i != 0 {
                        self.newline();
                    }
                    self.package_group(&x.package_group);
                }
            }
            PackageGroupGroup::PackageItem(x) => self.package_item(&x.package_item),
        }
        for _ in 0..pushed {
            self.attribute_end();
        }
    }

    /// Semantic action for non-terminal 'AliasDeclaration'
    fn alias_declaration(&mut self, _arg: &AliasDeclaration) {
        // nothing to emit
    }

    /// Semantic action for non-terminal 'ProtoAliasDeclaration'
    fn proto_alias_declaration(&mut self, _arg: &ProtoAliasDeclaration) {
        // nothing to emit
    }

    /// Semantic action for non-terminal 'EmbedDeclaration'
    fn embed_declaration(&mut self, arg: &EmbedDeclaration) {
        if arg.identifier.identifier_token.to_string() == "inline" {
            let is_sv = arg.identifier0.identifier_token.to_string() == "sv";

            if is_sv {
                self.veryl_token(
                    &arg.embed_content
                        .triple_l_brace
                        .triple_l_brace_token
                        .replace("`ifndef SYNTHESIS"),
                );
            }

            self.keep_tail_newline = true;
            for x in &arg.embed_content.embed_content_list {
                self.embed_item(&x.embed_item);
            }
            self.keep_tail_newline = false;

            if is_sv {
                self.veryl_token(
                    &arg.embed_content
                        .triple_r_brace
                        .triple_r_brace_token
                        .replace("`endif"),
                );
            }
        }
    }

    /// Semantic action for non-terminal 'EmbedScopedIdentifier'
    fn embed_scoped_identifier(&mut self, arg: &EmbedScopedIdentifier) {
        self.scoped_identifier(&arg.scoped_identifier);
    }

    /// Semantic action for non-terminal 'IncludeDeclaration'
    fn include_declaration(&mut self, arg: &IncludeDeclaration) {
        if arg.identifier.identifier_token.to_string() == "inline" {
            let path = arg.string_literal.string_literal_token.to_string();
            let path = path.strip_prefix('"').unwrap();
            let path = path.strip_suffix('"').unwrap();
            if let TokenSource::File { path: x, .. } = arg.identifier.identifier_token.token.source
            {
                let base = resource_table::get_path_value(x).unwrap();
                let base = base.parent().unwrap();
                let path = base.join(path);
                // File existence is checked at analyzer
                let text = fs::read_to_string(path).unwrap();
                self.str(&text);
            }
        }
    }

    /// Semantic action for non-terminal 'DescriptionGroup'
    fn description_group(&mut self, arg: &DescriptionGroup) {
        // Dependency testbenches are skipped in the consumer's analysis, so
        // their symbols don't exist; skip their emission as well.
        if self.in_dependency && attribute::has_test_attribute(arg) {
            return;
        }
        let pushed = self.emit_attributes(
            arg.description_group_list
                .iter()
                .map(|x| x.attribute.as_ref()),
        );
        match &*arg.description_group_group {
            DescriptionGroupGroup::LBraceDescriptionGroupGroupListRBrace(x) => {
                for (i, x) in x.description_group_group_list.iter().enumerate() {
                    if i != 0 {
                        self.newline();
                    }
                    self.description_group(&x.description_group);
                }
            }
            DescriptionGroupGroup::DescriptionItem(x) => self.description_item(&x.description_item),
        }
        for _ in 0..pushed {
            self.attribute_end();
        }
    }

    /// Semantic action for non-terminal 'DescriptionItem'
    fn description_item(&mut self, arg: &DescriptionItem) {
        match arg {
            DescriptionItem::DescriptionItemOptPublicDescriptionItem(x) => {
                self.public_description_item(&x.public_description_item);
            }
            // file scope import is not emitted at SystemVerilog
            DescriptionItem::ImportDeclaration(_) => (),
            DescriptionItem::BindDeclaration(x) => self.bind_declaration(&x.bind_declaration),
            DescriptionItem::EmbedDeclaration(x) => self.embed_declaration(&x.embed_declaration),
            DescriptionItem::IncludeDeclaration(x) => {
                self.include_declaration(&x.include_declaration)
            }
        };
    }

    /// Semantic action for non-terminal 'PublicDescriptionItem'
    fn public_description_item(&mut self, arg: &PublicDescriptionItem) {
        match arg {
            PublicDescriptionItem::ModuleDeclaration(x) => {
                self.module_declaration(&x.module_declaration)
            }
            PublicDescriptionItem::InterfaceDeclaration(x) => {
                self.interface_declaration(&x.interface_declaration)
            }
            PublicDescriptionItem::PackageDeclaration(x) => {
                self.package_declaration(&x.package_declaration)
            }
            // alias, proto and unbound function are not emitted at SystemVerilog
            PublicDescriptionItem::AliasDeclaration(_)
            | PublicDescriptionItem::ProtoDeclaration(_)
            | PublicDescriptionItem::FunctionDeclaration(_) => (),
        };
    }

    /// Semantic action for non-terminal 'Veryl'
    fn veryl(&mut self, arg: &Veryl) {
        match self.mode {
            Mode::Build => {
                self.start(&arg.start);
                if !arg.start.start_token.comments.is_empty() {
                    self.newline();
                }
                for x in &arg.veryl_list {
                    let items: Vec<&DescriptionItem> = if self.in_dependency {
                        attribute::description_items_excluding_tests(&x.description_group)
                    } else {
                        x.description_group.as_ref().into()
                    };
                    for item in items {
                        if let DescriptionItem::ImportDeclaration(x) = item {
                            self.file_scope_import
                                .push(x.import_declaration.as_ref().clone());
                        }
                    }
                }
                for (i, x) in arg.veryl_list.iter().enumerate() {
                    if i != 0 {
                        self.newline();
                    }
                    self.description_group(&x.description_group);
                }
                self.newline();

                // The actual `SourceMap::build()` call happens in `emit()`
                // after the renderer collects anchors. Here we only insert
                // the link to the map file in the SV output.
                if self.build_opt.sourcemap_target != SourceMapTarget::None {
                    let link = self.source_map.as_ref().unwrap().get_link();
                    self.str(&link);
                    self.newline();
                }
            }
            Mode::Align => {
                self.start(&arg.start);
                for x in &arg.veryl_list {
                    self.description_group(&x.description_group);
                }
            }
        }
    }
}

pub struct SymbolContext {
    pub project_name: Option<StrId>,
    pub build_opt: Build,
    pub in_import: bool,
    pub in_direction_modport: bool,
    pub emit_package_prefix: bool,
    pub generic_map: Vec<GenericMap>,
    pub bound_namespace: Option<Namespace>,
}

impl From<&mut Emitter> for SymbolContext {
    fn from(value: &mut Emitter) -> Self {
        let generic_map = if let Some(maps) = value.generic_map.last() {
            maps.clone()
        } else {
            Vec::new()
        };
        SymbolContext {
            project_name: value.project_name,
            build_opt: value.build_opt.clone(),
            in_import: value.in_import,
            in_direction_modport: value.in_direction_modport,
            emit_package_prefix: value.emit_package_prefix,
            generic_map,
            bound_namespace: value.bound_namespace.clone(),
        }
    }
}

fn array_literal_list_original(emitter: &mut Emitter, arg: &ArrayLiteralList) {
    emitter.array_literal_item(&arg.array_literal_item);
    for x in &arg.array_literal_list_list {
        emitter.group_begin();
        emitter.comma(&x.comma);
        emitter.soft_line();
        emitter.array_literal_item(&x.array_literal_item);
        emitter.group_end();
    }
}

fn array_literal_repeat_count(
    generic_maps: Option<&Vec<GenericMap>>,
    expr: &Expression,
) -> Option<usize> {
    let token = expr.range();
    let mut context = Context::default();
    if let Some(maps) = generic_maps {
        context.push_generic_map(maps.clone());
    }
    let mut repeat: ir::Expression = Conv::conv(&mut context, expr).ok()?;
    let repeat = veryl_analyzer::conv::utils::eval_repeat(&mut context, &mut repeat)?;
    context.check_size(repeat.to_usize_saturating()?, token)
}

fn namespace_string(
    namespace: &Namespace,
    generic_tables: &GenericTables,
    context: &SymbolContext,
) -> String {
    let mut ret = String::from("");
    let mut resolve_namespace = Namespace::new();
    let mut in_sv_namespace = false;
    // Navigate the scope tree in parallel with the path: a namespace segment's
    // symbol is the owner of the scope the segment names, recovered structurally
    // without resolve-by-name. Synthetic `$sv` interop symbols own no scope, so
    // those segments fall back to name resolution (the permitted boundary).
    let mut struct_cursor: Option<scope::ScopeId> = Some(scope::ScopeId(0));
    for (i, path) in namespace.paths.iter().enumerate() {
        struct_cursor = struct_cursor.and_then(|s| scope::child(s, *path));
        if i == 0 {
            // top level namespace is always `_`
            let text = format!("{path}_");

            // "$sv" namespace should be removed
            if text == "$sv_" {
                in_sv_namespace = true;
            } else if text == "$define_" {
                // "$define" namespace is emitted as a macro reference
                ret.push('`');
                in_sv_namespace = true;
            } else {
                let emit_prj_prefix = if context.build_opt.omit_project_prefix {
                    context.project_name != Some(*path)
                } else {
                    true
                };

                if emit_prj_prefix {
                    ret.push_str(&text);
                }
            }
        } else {
            let found = match struct_cursor.and_then(scope::owner_of) {
                Some(id) => symbol_table::get_rc(id).unwrap(),
                None => {
                    let symbol_path = SymbolPath::new(&[*path]);
                    match symbol_table::resolve((&symbol_path, &resolve_namespace)) {
                        Ok(symbol) => symbol.found.clone(),
                        Err(_) => return format!("{namespace}"),
                    }
                }
            };
            let text = if let SymbolKind::GenericInstance(_) = found.kind {
                generic_instance_namespace_string(&found, context)
            } else if let Some(symbol) = get_generic_instance(&found, generic_tables) {
                generic_instance_namespace_string(&symbol, context)
            } else {
                let separator =
                    namespace_separator(&found, context.in_direction_modport, in_sv_namespace);
                format!("{path}{separator}")
            };
            ret.push_str(&text);
        }

        resolve_namespace.push(*path);
    }

    ret.replace("$std_", "__std_")
}

fn generic_instance_namespace_string(symbol: &Symbol, context: &SymbolContext) -> String {
    let SymbolKind::GenericInstance(ref inst) = symbol.kind else {
        unreachable!()
    };

    let base = symbol_table::get(inst.base).unwrap();
    let separator = namespace_separator(&base, context.in_direction_modport, false);
    if context.build_opt.hashed_mangled_name {
        let name = symbol
            .generic_maps()
            .first()
            .map(|x| x.name(false, true))
            .unwrap();
        format!("{name}{separator}")
    } else {
        format!("{}{}", symbol.token, separator)
    }
}

fn namespace_separator(
    symbol: &Symbol,
    in_direction_modport: bool,
    in_sv_namespace: bool,
) -> String {
    let separator = match symbol.kind {
        SymbolKind::Package(ref x) if !x.is_proto => "::",
        SymbolKind::Interface(_) => ".",
        SymbolKind::SystemVerilog if in_direction_modport => ".",
        _ if in_sv_namespace => "::",
        _ => "_",
    };
    separator.to_string()
}

fn get_generic_instance(symbol: &Symbol, generic_tables: &GenericTables) -> Option<Symbol> {
    let table = generic_tables.get(&(
        scope::inner_scope(symbol.scope, symbol.token.text),
        symbol.namespace.define_context.clone(),
    ))?;
    let params = symbol.generic_parameters();
    if params.is_empty() {
        return None;
    }

    let mut path: GenericSymbolPath = (&symbol.token).into();
    for (param, default_value) in &params {
        let arg = if let Some(x) = table.get(param) {
            x
        } else {
            default_value.default_value.as_ref().unwrap()
        };
        path.paths[0].arguments.push(arg.clone());
    }

    let resolved = symbol_table::resolve_generic_structural(&path, &symbol.namespace);
    resolved.ok().map(|x| (*x.found).clone())
}

/// Whether a path is a bare type, such as the argument given for a `type` bound
/// generic parameter. SystemVerilog has no name for such a type until a
/// `typedef` gives it one, so a cast through it cannot be emitted as it stands.
/// A path which names a type is not one of these.
fn is_anonymous_type(path: &GenericSymbolPath) -> bool {
    !path.is_resolvable() && matches!(path.to_literal(), Some(Literal::Type(_)))
}

pub fn symbol_string(
    token: &VerylToken,
    symbol: &Symbol,
    symbol_namespace: &Namespace,
    full_path: &[SymbolId],
    generic_tables: &GenericTables,
    context: &SymbolContext,
    scope_depth: usize,
) -> String {
    let mut ret = String::new();
    let (token_scope, token_define_context) = scope::token_scope(token.token.id).unwrap();
    let namespace = scope::namespace(token_scope, &token_define_context);

    let token_text = symbol.token.to_string();
    let token_text = if let Some(text) = token_text.strip_prefix("r#") {
        text.to_string()
    } else {
        token_text
    };

    match &symbol.kind {
        SymbolKind::Module(x) if x.is_proto => (),
        SymbolKind::Interface(x) if x.is_proto => (),
        SymbolKind::Package(x) if x.is_proto => (),
        SymbolKind::Module(_) | SymbolKind::Interface(_) | SymbolKind::Package(_) => {
            ret.push_str(&namespace_string(
                &symbol.namespace,
                generic_tables,
                context,
            ));
            ret.push_str(&token_text);
        }
        SymbolKind::Parameter(x) if x.is_proto => {
            unreachable!("proto parameter is not emitted as a symbol")
        }
        SymbolKind::Function(x) if x.is_proto => {
            unreachable!("proto function is not emitted as a symbol")
        }
        SymbolKind::TypeDef(x) if x.is_proto => {
            unreachable!("proto typedef is not emitted as a symbol")
        }
        SymbolKind::Parameter(_)
        | SymbolKind::Function(_)
        | SymbolKind::Struct(_)
        | SymbolKind::Union(_)
        | SymbolKind::TypeDef(_)
        | SymbolKind::Enum(_) => {
            let visible_local = if let Some(bound_namespace) = &context.bound_namespace {
                bound_namespace.included(symbol_namespace) || namespace.included(symbol_namespace)
            } else {
                namespace.included(symbol_namespace)
            };
            let is_imported = if context.emit_package_prefix {
                false
            } else {
                scope::is_imported(
                    &namespace,
                    symbol.id,
                    symbol.token.text,
                    &symbol.namespace.define_context,
                )
            };
            // A global function is copied into the component that references
            // it, so its emitted name follows that component, not the path the
            // reference spells; `global_function_identifier_token` names the
            // definition by the same rule.
            let global_function_visible_local =
                if let Some(bound_namespace) = &context.bound_namespace {
                    bound_namespace.included(symbol_namespace)
                } else {
                    namespace.included(symbol_namespace)
                };
            if symbol.is_global_function() {
                if !global_function_visible_local {
                    ret.push_str(&namespace_string(symbol_namespace, generic_tables, context));
                }
                ret.push_str(&token_text);
            } else if (scope_depth == 1) & (visible_local | is_imported) & !context.in_import {
                ret.push_str(&token_text);
            } else {
                ret.push_str(&namespace_string(symbol_namespace, generic_tables, context));
                ret.push_str(&token_text);
            }
        }
        SymbolKind::EnumMember(x) => {
            let mut enum_namespace = symbol_namespace.clone();
            enum_namespace.pop();

            // if enum definition is scoped or it is not visible, explicit namespace is required
            if scope_depth >= 3 || !namespace.included(&enum_namespace) {
                ret.push_str(&namespace_string(&enum_namespace, generic_tables, context));
            }
            ret.push_str(&x.prefix);
            ret.push('_');
            ret.push_str(&token_text);
        }
        SymbolKind::Modport(_) => {
            ret.push_str(&namespace_string(
                &symbol.namespace,
                generic_tables,
                context,
            ));
            ret.push_str(&token_text);
        }
        SymbolKind::SystemVerilog => {
            ret.push_str(&namespace_string(
                &symbol.namespace,
                generic_tables,
                context,
            ));
            ret.push_str(&token_text);
        }
        SymbolKind::GenericInstance(x) => {
            let base = symbol_table::get(x.base).unwrap();
            let visible_local = namespace.included(&base.namespace);
            let is_imported = if context.emit_package_prefix {
                false
            } else {
                scope::is_imported(
                    &namespace,
                    base.id,
                    base.token.text,
                    &base.namespace.define_context,
                )
            };
            let top_level = matches!(
                base.kind,
                SymbolKind::Module(_) | SymbolKind::Interface(_) | SymbolKind::Package(_)
            );
            // A generic instance carries its declaring project in the mangled
            // name, so here the emitting project decides whether the reference
            // needs the namespace — not the component the definition is copied
            // into, as it does for a plain global function.
            let global_func = base.namespace.paths[0] != context.project_name.unwrap()
                && base.is_global_function();

            let add_namespace =
                (scope_depth >= 2) | !(visible_local | is_imported) | top_level | global_func;
            if add_namespace {
                ret.push_str(&namespace_string(symbol_namespace, generic_tables, context));
            }
            if context.build_opt.hashed_mangled_name {
                let name = symbol
                    .generic_maps()
                    .first()
                    .map(|x| x.name(false, true)) // namespace has already been added
                    .unwrap();
                ret.push_str(&name);
            } else {
                ret.push_str(&token_text);
            }
        }
        SymbolKind::GenericParameter(_) | SymbolKind::GenericConst(_) => (),
        SymbolKind::Port(_) | SymbolKind::Variable(_) => {
            let (prefix, suffix) = get_variable_prefix_suffix(symbol, &context.build_opt);
            if let Some(ref x) = prefix {
                ret.push_str(x);
            }
            ret.push_str(&token_text);
            if let Some(ref x) = suffix {
                ret.push_str(x);
            }
        }
        SymbolKind::StructMember(_) | SymbolKind::UnionMember(_) => {
            // for this case, struct member/union member is given as generic argument
            let symbols: Vec<_> = full_path
                .iter()
                .enumerate()
                .filter(|(i, _)| (i + 1) < full_path.len())
                .map(|(_, id)| symbol_table::get(*id).unwrap())
                .collect();
            for (i, symbol) in symbols.iter().enumerate() {
                if !(matches!(symbol.kind, SymbolKind::Namespace) || symbol.is_package(false)) {
                    let symbol_namespace = if i == 0 {
                        &symbol.namespace
                    } else {
                        &symbols[i - 1].inner_namespace()
                    };
                    let text = symbol_string(
                        token,
                        symbol,
                        symbol_namespace,
                        &[],
                        &GenericTables::default(),
                        context,
                        1,
                    );
                    ret.push_str(&text);
                    ret.push('.');
                }
            }
            ret.push_str(&token_text);
        }
        SymbolKind::ProjectProperty(x) => {
            ret.push_str(&x.value.verilog_value_string());
        }
        SymbolKind::Instance(_)
        | SymbolKind::Block
        | SymbolKind::ModportVariableMember(_)
        | SymbolKind::ModportFunctionMember(_)
        | SymbolKind::Genvar
        | SymbolKind::Namespace
        | SymbolKind::SystemFunction(_) => ret.push_str(&token_text),
        SymbolKind::AliasModule(_)
        | SymbolKind::AliasInterface(_)
        | SymbolKind::AliasPackage(_)
        | SymbolKind::ClockDomain
        | SymbolKind::EnumMemberMangled
        | SymbolKind::Test(_)
        | SymbolKind::Embed
        | SymbolKind::TbComponent(_)
        | SymbolKind::PropNamespace => {
            unreachable!()
        }
    }

    ret.replace("$std_", "__std_")
}

fn get_variable_type_kind(symbol: &Symbol) -> Option<TypeKind> {
    match &symbol.kind {
        SymbolKind::Port(x) => Some(x.r#type.kind.clone()),
        SymbolKind::Variable(x) => Some(x.r#type.kind.clone()),
        SymbolKind::StructMember(x) => Some(x.r#type.kind.clone()),
        SymbolKind::ModportVariableMember(x) => {
            let symbol = symbol_table::get(x.variable).unwrap();
            get_variable_type_kind(&symbol)
        }
        _ => None,
    }
}

/// The clock/reset kind shared by all members of a struct type.
fn struct_clock_reset_kind(r#type: &SymType) -> Option<TypeKind> {
    let TypeKind::UserDefined(x) = &r#type.kind else {
        return None;
    };
    let symbol = symbol_table::get(x.symbol?)?;
    match &symbol.kind {
        SymbolKind::Struct(x) => x.clock_reset_kind(),
        SymbolKind::TypeDef(x) => struct_clock_reset_kind(x.r#type.as_ref()?),
        _ => None,
    }
}

/// Prefix and suffix added to the name of a clock/reset signal,
/// which follow the polarity given by the build option.
fn signal_prefix_suffix(kind: &TypeKind, build_opt: &Build) -> (Option<String>, Option<String>) {
    match kind {
        TypeKind::Clock => match build_opt.clock_type {
            ClockType::PosEdge => (
                build_opt.clock_posedge_prefix.clone(),
                build_opt.clock_posedge_suffix.clone(),
            ),
            ClockType::NegEdge => (
                build_opt.clock_negedge_prefix.clone(),
                build_opt.clock_negedge_suffix.clone(),
            ),
        },
        TypeKind::Reset => match build_opt.reset_type {
            ResetType::AsyncHigh | ResetType::SyncHigh => (
                build_opt.reset_high_prefix.clone(),
                build_opt.reset_high_suffix.clone(),
            ),
            ResetType::AsyncLow | ResetType::SyncLow => (
                build_opt.reset_low_prefix.clone(),
                build_opt.reset_low_suffix.clone(),
            ),
        },
        _ => (None, None),
    }
}

fn variable_prefix_suffix(r#type: &SymType, build_opt: &Build) -> (Option<String>, Option<String>) {
    // A struct made of clock/reset only is named as the clock/reset.
    if let Some(kind) = struct_clock_reset_kind(r#type) {
        signal_prefix_suffix(&kind, build_opt)
    } else {
        signal_prefix_suffix(&r#type.kind, build_opt)
    }
}

fn get_variable_prefix_suffix(
    symbol: &Symbol,
    build_opt: &Build,
) -> (Option<String>, Option<String>) {
    match &symbol.kind {
        SymbolKind::Port(x) => variable_prefix_suffix(&x.r#type, build_opt),
        SymbolKind::Variable(x) => variable_prefix_suffix(&x.r#type, build_opt),
        SymbolKind::ModportVariableMember(x) => {
            let symbol = symbol_table::get(x.variable).unwrap();
            get_variable_prefix_suffix(&symbol, build_opt)
        }
        _ => (None, None),
    }
}

fn identifier_token_with_prefix_suffix(
    token: &VerylToken,
    prefix: &Option<String>,
    suffix: &Option<String>,
) -> VerylToken {
    if prefix.is_some() || suffix.is_some() {
        let token = token.strip_prefix("r#");
        token.append(prefix, suffix)
    } else {
        token.strip_prefix("r#")
    }
}

fn emitting_identifier_token(
    token: &VerylToken,
    symbol: Option<&Symbol>,
    build_opt: &Build,
) -> VerylToken {
    let (prefix, suffix) = if let Some(symbol) = symbol {
        get_variable_prefix_suffix(symbol, build_opt)
    } else {
        (None, None)
    };
    identifier_token_with_prefix_suffix(token, &prefix, &suffix)
}

/// `caller` is the namespace which the global function containing `path` is
/// emitted into.
pub fn resolve_generic_path(
    path: &GenericSymbolPath,
    scope: scope::ScopeId,
    define_context: &DefineContext,
    generic_maps: Option<&Vec<GenericMap>>,
    caller: Option<&Namespace>,
) -> (Result<Rc<ResolveResult>, ResolveError>, GenericSymbolPath) {
    let mut path = path.clone();

    path.resolve_imported(scope, define_context, generic_maps);
    if let Some(caller) = caller {
        path.qualify_global_function_arguments(&scope::namespace(scope, define_context), caller);
    }
    if let Some(maps) = generic_maps {
        // Expanding aliases first exposes the generic parameters inside alias targets, so
        // that a single substitution reaches them too. Substituting a second time instead
        // would replace an argument that shares its name with a generic parameter.
        path.unalias(None);
        path.apply_map(maps);
    }
    path.unalias(None);

    let path_symbols: Vec<_> = (0..path.len())
        .filter_map(|i| {
            symbol_table::resolve(SymbolPathNamespace::from_scope(
                path.slice(i).generic_path(),
                scope,
                define_context.clone(),
            ))
            .map(|x| (i, Rc::clone(&x.found)))
            .ok()
        })
        .collect();

    for (i, symbol) in &path_symbols {
        if symbol.kind.is_generic() {
            // Arguments written in the path were substituted above; the inferred and
            // default ones added below were not.
            if i + 1 == path.paths.len()
                && generic_inference_table::apply_inferred_args(&mut path, symbol)
                    == InferredApply::Applied
                && let Some(maps) = generic_maps
            {
                for arg in path.paths[*i].arguments.iter_mut() {
                    arg.apply_map(maps);
                }
            }

            let params = symbol.generic_parameters();
            let n_args = path.paths[*i].arguments.len();

            // The argument namespace expansion below needs the query namespace;
            // build it only on this generic branch rather than on every call.
            let namespace = scope::namespace(scope, define_context);

            // Apply default value
            for param in params.iter().skip(n_args) {
                let Some(default) = param.1.default_value.as_ref() else {
                    break;
                };
                let mut arg = default.clone();
                let reference = match caller {
                    Some(caller) if symbol.is_global_function() => caller,
                    _ => &namespace,
                };
                arg.qualify_default_argument(symbol, reference);
                arg.unalias(None);
                if let Some(maps) = generic_maps {
                    arg.apply_map(maps);
                }
                path.paths[*i].arguments.push(arg);
            }

            for arg in path.paths[*i].arguments.iter_mut() {
                arg.unalias(None);
                if !symbol.is_global_function() {
                    arg.append_namespace_path(&namespace, &symbol.namespace);
                }
            }
        }
    }

    let result = symbol_table::resolve_generic_structural(&path, (scope, define_context.clone()));
    if let Ok(symbol) = &result
        && let Some(target) = symbol.found.alias_target(false)
    {
        let target_scope = scope::intern_namespace(&symbol.found.namespace);
        let target_dctx = &symbol.found.namespace.define_context;
        if let Some(parent) = symbol.found.get_parent()
            && matches!(parent.kind, SymbolKind::GenericInstance(_))
        {
            // Alias target may be a generic parameter if it is defined in a generic package.
            // Need to apply parent's generic map to resolve a generic parameter.
            let map = parent.generic_maps();
            return resolve_generic_path(&target, target_scope, target_dctx, Some(&map), caller);
        }
        return resolve_generic_path(&target, target_scope, target_dctx, generic_maps, caller);
    }

    (result, path)
}

/// See `formatter::estimated_case_condition_width`.
fn estimated_case_condition_width(arg: &CaseCondition) -> u32 {
    let mut collector = TokenCollector::new(false);
    collector.case_condition(arg);
    estimated_token_width(&collector.tokens)
}

fn estimated_switch_condition_width(arg: &SwitchCondition) -> u32 {
    let mut collector = TokenCollector::new(false);
    collector.switch_condition(arg);
    estimated_token_width(&collector.tokens)
}

fn estimated_token_width(tokens: &[Token]) -> u32 {
    let mut total: u32 = tokens.iter().map(|t| t.length).sum();
    for pair in tokens.windows(2) {
        let (curr, next) = (&pair[0], &pair[1]);
        let gap = if curr.line == next.line {
            next.column.saturating_sub(curr.column + curr.length)
        } else {
            1
        };
        total += gap;
    }
    total
}

fn get_inline_expression(function: &Symbol) -> Option<Expression> {
    let SymbolKind::Function(x) = &function.kind else {
        return None;
    };
    let definition = definition_table::get(x.definition?)?;
    let Definition::Function(definition) = definition.as_ref() else {
        return None;
    };
    let [item] = definition.statement_block.statement_block_list.as_slice() else {
        return None;
    };
    if let StatementBlockGroupGroup::StatementBlockItem(x) = item
        .statement_block_group
        .statement_block_group_group
        .as_ref()
        && let StatementBlockItem::Statement(x) = x.statement_block_item.as_ref()
        && let Statement::ReturnStatement(x) = x.statement.as_ref()
    {
        Some(*x.return_statement.expression.clone())
    } else {
        None
    }
}

fn collect_inline_functions(arg: &InterfaceDeclaration) -> Vec<FunctionDeclaration> {
    fn collect(group: &InterfaceGroup, ret: &mut Vec<FunctionDeclaration>) {
        match group.interface_group_group.as_ref() {
            InterfaceGroupGroup::LBraceInterfaceGroupGroupListRBrace(x) => {
                for x in &x.interface_group_group_list {
                    collect(&x.interface_group, ret);
                }
            }
            InterfaceGroupGroup::InterfaceItem(x) => {
                if let InterfaceItem::GenerateItem(x) = x.interface_item.as_ref()
                    && let GenerateItem::FunctionDeclaration(x) = x.generate_item.as_ref()
                    && attribute_table::contains(
                        &x.function_declaration.identifier.identifier_token.token,
                        Attr::Inline,
                    )
                {
                    ret.push(*x.function_declaration.clone());
                }
            }
        }
    }

    let mut ret = Vec::new();
    for x in &arg.interface_declaration_list {
        collect(&x.interface_group, &mut ret);
    }
    ret
}

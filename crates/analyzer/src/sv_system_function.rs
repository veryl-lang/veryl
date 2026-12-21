use crate::namespace::Namespace;
use crate::symbol::{
    ClockDomain, Direction, DocComment, Port, PortProperty, Symbol, SymbolKind,
    SystemFuncitonProperty, Type, TypeKind,
};
use crate::symbol_table::SymbolTable;
use veryl_parser::token_range::TokenRange;
use veryl_parser::veryl_token::{Token, VerylToken};

pub struct SvSystemFunction {
    pub name: String,
    pub ports: Vec<(String, Direction)>,
    /// `false` for a system task, which returns nothing.
    pub has_return: bool,
}

impl SvSystemFunction {
    pub fn new(name: &str, ports: &[(&str, Direction)]) -> Self {
        Self {
            name: name.to_string(),
            ports: ports
                .iter()
                .map(|(name, direction)| (name.to_string(), *direction))
                .collect(),
            has_return: true,
        }
    }

    pub fn task(name: &str, ports: &[(&str, Direction)]) -> Self {
        Self {
            has_return: false,
            ..Self::new(name, ports)
        }
    }
}

pub fn insert_symbols(symbol_table: &mut SymbolTable, namespace: &Namespace) {
    let mut namespace = namespace.clone();

    for func in sv_system_functions() {
        let token = Token::builtin_text(&func.name);
        let mut ports = Vec::new();

        namespace.push(token.text);
        for (name, direction) in &func.ports {
            let token = Token::builtin_text(name);
            let r#type = Type {
                modifier: vec![],
                kind: TypeKind::Any,
                width: vec![],
                array: vec![],
                array_type: None,
                is_const: false,
                token: TokenRange::default(),
            };
            let property = PortProperty {
                token,
                r#type,
                direction: *direction,
                clock_domain: ClockDomain::None,
                default_value: None,
                is_proto: false,
            };
            let symbol = Symbol::new(
                &token,
                SymbolKind::Port(property),
                &namespace,
                false,
                DocComment::default(),
            );
            if let Some(id) = symbol_table.insert(&token, symbol) {
                let port = Port {
                    token: VerylToken::new(token),
                    symbol: id,
                };
                ports.push(port);
            }
        }
        namespace.pop();

        let property = SystemFuncitonProperty {
            ports,
            has_return: func.has_return,
        };
        let symbol = Symbol::new(
            &token,
            SymbolKind::SystemFunction(property),
            &namespace,
            false,
            DocComment::default(),
        );
        let _ = symbol_table.insert(&token, symbol);
    }
}

// Refer IEEE Std 1800-2023  Clause 20 and 21
pub fn sv_system_functions() -> Vec<SvSystemFunction> {
    vec![
        // Simulation control system tasks
        SvSystemFunction::task(
            "$stop",
            // it has optional args but not supported
            &[],
        ),
        SvSystemFunction::task(
            "$finish",
            // it has optional args but not supported
            &[],
        ),
        SvSystemFunction::task("$exit", &[]),
        // Veryl native testbench system tasks
        SvSystemFunction::task(
            "$assert",
            // it has optional args but not supported
            &[],
        ),
        SvSystemFunction::task(
            "$assert_continue",
            // it has optional args but not supported
            &[],
        ),
        // Simulation time system functions
        SvSystemFunction::new("$time", &[]),
        SvSystemFunction::new("$stime", &[]),
        SvSystemFunction::new("$realtime", &[]),
        // Timescale system tasks and system functions
        SvSystemFunction::new(
            "$timeunit",
            // it has optional args but not supported
            &[],
        ),
        SvSystemFunction::new(
            "$timeprecision",
            // it has optional args but not supported
            &[],
        ),
        SvSystemFunction::task(
            "$printtimescale",
            // it has optional args but not supported
            &[],
        ),
        SvSystemFunction::task(
            "$timeformat",
            // it has optional args but not supported
            &[],
        ),
        // Conversion functions
        SvSystemFunction::new("$rtoi", &[("real_val", Direction::Input)]),
        SvSystemFunction::new("$itor", &[("int_val", Direction::Input)]),
        SvSystemFunction::new("$realtobits", &[("real_val", Direction::Input)]),
        SvSystemFunction::new("$bitstoreal", &[("bit_val", Direction::Input)]),
        SvSystemFunction::new("$shortrealtobits", &[("shortreal_val", Direction::Input)]),
        SvSystemFunction::new("$bitstoshortreal", &[("bit_val", Direction::Input)]),
        SvSystemFunction::new("$signed", &[("val", Direction::Input)]),
        SvSystemFunction::new("$unsigned", &[("val", Direction::Input)]),
        SvSystemFunction::new(
            "$cast",
            &[
                ("dest_variable", Direction::Output),
                ("source_expression", Direction::Input),
            ],
        ),
        // Data query functions
        SvSystemFunction::new(
            "$typename",
            &[("expression_or_data_type", Direction::Input)],
        ),
        SvSystemFunction::new("$bits", &[("expression_or_data_type", Direction::Input)]),
        SvSystemFunction::new("$isunbounded", &[("identifier", Direction::Input)]),
        // Array query functions
        SvSystemFunction::new(
            "$dimensions",
            // it has optional args but not supported
            &[("expression_or_data_type", Direction::Input)],
        ),
        SvSystemFunction::new(
            "$unpacked_dimensions",
            // it has optional args but not supported
            &[("expression_or_data_type", Direction::Input)],
        ),
        SvSystemFunction::new("$left", &[("expression_or_data_type", Direction::Input)]),
        SvSystemFunction::new("$right", &[("expression_or_data_type", Direction::Input)]),
        SvSystemFunction::new("$low", &[("expression_or_data_type", Direction::Input)]),
        SvSystemFunction::new("$high", &[("expression_or_data_type", Direction::Input)]),
        SvSystemFunction::new(
            "$increment",
            &[("expression_or_data_type", Direction::Input)],
        ),
        SvSystemFunction::new("$size", &[("expression_or_data_type", Direction::Input)]),
        // Math functions
        SvSystemFunction::new("$clog2", &[("n", Direction::Input)]),
        SvSystemFunction::new("$ln", &[("x", Direction::Input)]),
        SvSystemFunction::new("$log10", &[("x", Direction::Input)]),
        SvSystemFunction::new("$exp", &[("x", Direction::Input)]),
        SvSystemFunction::new("$sqrt", &[("x", Direction::Input)]),
        SvSystemFunction::new("$pow", &[("x", Direction::Input), ("y", Direction::Input)]),
        SvSystemFunction::new("$floor", &[("x", Direction::Input)]),
        SvSystemFunction::new("$ceil", &[("x", Direction::Input)]),
        SvSystemFunction::new("$sin", &[("x", Direction::Input)]),
        SvSystemFunction::new("$cos", &[("x", Direction::Input)]),
        SvSystemFunction::new("$tan", &[("x", Direction::Input)]),
        SvSystemFunction::new("$asin", &[("x", Direction::Input)]),
        SvSystemFunction::new("$acos", &[("x", Direction::Input)]),
        SvSystemFunction::new("$atan", &[("x", Direction::Input)]),
        SvSystemFunction::new(
            "$atan2",
            &[("x", Direction::Input), ("y", Direction::Input)],
        ),
        SvSystemFunction::new(
            "$hypot",
            &[("x", Direction::Input), ("y", Direction::Input)],
        ),
        SvSystemFunction::new("$sinh", &[("x", Direction::Input)]),
        SvSystemFunction::new("$cosh", &[("x", Direction::Input)]),
        SvSystemFunction::new("$tanh", &[("x", Direction::Input)]),
        SvSystemFunction::new("$asinh", &[("x", Direction::Input)]),
        SvSystemFunction::new("$acosh", &[("x", Direction::Input)]),
        SvSystemFunction::new("$atanh", &[("x", Direction::Input)]),
        // Bit vector system functions
        SvSystemFunction::new(
            "$countbits",
            // it has optional args but not supported
            &[
                ("expression", Direction::Input),
                ("control_bit", Direction::Input),
            ],
        ),
        SvSystemFunction::new("$countones", &[("expression", Direction::Input)]),
        SvSystemFunction::new("$onehot", &[("expression", Direction::Input)]),
        SvSystemFunction::new("$onehot0", &[("expression", Direction::Input)]),
        SvSystemFunction::new("$isunknown", &[("expression", Direction::Input)]),
        // Severity system tasks
        SvSystemFunction::task(
            "$fatal",
            // it has optional args but not supported
            &[],
        ),
        SvSystemFunction::task(
            "$error",
            // it has optional args but not supported
            &[],
        ),
        SvSystemFunction::task(
            "$warning",
            // it has optional args but not supported
            &[],
        ),
        SvSystemFunction::task(
            "$info",
            // it has optional args but not supported
            &[],
        ),
        // Assertion control system tasks
        SvSystemFunction::task(
            "$asserton",
            // it has optional args but not supported
            &[],
        ),
        SvSystemFunction::task(
            "$assertoff",
            // it has optional args but not supported
            &[],
        ),
        SvSystemFunction::task(
            "$assertkill",
            // it has optional args but not supported
            &[],
        ),
        SvSystemFunction::task(
            "$assertpasson",
            // it has optional args but not supported
            &[],
        ),
        SvSystemFunction::task(
            "$assertpassoff",
            // it has optional args but not supported
            &[],
        ),
        SvSystemFunction::task(
            "$assertfailon",
            // it has optional args but not supported
            &[],
        ),
        SvSystemFunction::task(
            "$assertfailoff",
            // it has optional args but not supported
            &[],
        ),
        SvSystemFunction::task(
            "$assertnonvacuouson",
            // it has optional args but not supported
            &[],
        ),
        SvSystemFunction::task(
            "$assertvacuousoff",
            // it has optional args but not supported
            &[],
        ),
        SvSystemFunction::task(
            "$assertcontrol",
            // it has optional args but not supported
            &[("control_type", Direction::Input)],
        ),
        // Sampled value system functions
        SvSystemFunction::new("$sampled", &[("expression", Direction::Input)]),
        SvSystemFunction::new(
            "$rose",
            // it has optional args but not supported
            &[("expression", Direction::Input)],
        ),
        SvSystemFunction::new(
            "$fell",
            // it has optional args but not supported
            &[("expression", Direction::Input)],
        ),
        SvSystemFunction::new(
            "$stable",
            // it has optional args but not supported
            &[("expression", Direction::Input)],
        ),
        SvSystemFunction::new(
            "$changed",
            // it has optional args but not supported
            &[("expression", Direction::Input)],
        ),
        SvSystemFunction::new(
            "$past",
            // it has optional args but not supported
            &[("expression", Direction::Input)],
        ),
        SvSystemFunction::new("$past_gclk", &[("expression", Direction::Input)]),
        SvSystemFunction::new("$rose_gclk", &[("expression", Direction::Input)]),
        SvSystemFunction::new("$fell_gclk", &[("expression", Direction::Input)]),
        SvSystemFunction::new("$stable_gclk", &[("expression", Direction::Input)]),
        SvSystemFunction::new("$changed_gclk", &[("expression", Direction::Input)]),
        SvSystemFunction::new("$future_gclk", &[("expression", Direction::Input)]),
        SvSystemFunction::new("$rising_gclk", &[("expression", Direction::Input)]),
        SvSystemFunction::new("$falling_gclk", &[("expression", Direction::Input)]),
        SvSystemFunction::new("$steady_gclk", &[("expression", Direction::Input)]),
        SvSystemFunction::new("$changing_gclk", &[("expression", Direction::Input)]),
        // Built-in coverage access system functions
        SvSystemFunction::new(
            "$coverage_control",
            &[
                ("control_constant,", Direction::Input),
                ("coverage_type", Direction::Input),
                ("scope_def", Direction::Input),
                ("modules_or_instance,", Direction::Input),
            ],
        ),
        SvSystemFunction::new(
            "$coverage_get_max",
            &[
                ("coverage_type", Direction::Input),
                ("scope_def", Direction::Input),
                ("modules_or_instance,", Direction::Input),
            ],
        ),
        SvSystemFunction::new(
            "$coverage_get",
            &[
                ("coverage_type", Direction::Input),
                ("scope_def", Direction::Input),
                ("modules_or_instance,", Direction::Input),
            ],
        ),
        SvSystemFunction::new(
            "$coverage_merge",
            &[
                ("coverage_type", Direction::Input),
                ("name", Direction::Input),
            ],
        ),
        SvSystemFunction::new(
            "$coverage_save",
            &[
                ("coverage_type", Direction::Input),
                ("name", Direction::Input),
            ],
        ),
        // Predefined coverage system tasks and system functions
        SvSystemFunction::task("$set_coverage_db_name", &[("filename", Direction::Input)]),
        SvSystemFunction::task("$load_coverage_db", &[("filename", Direction::Input)]),
        SvSystemFunction::new("$get_coverage", &[]),
        // Probabilistic distribution functions
        SvSystemFunction::new(
            "$random",
            // it has optional args but not supported
            &[],
        ),
        SvSystemFunction::new(
            "$urandom",
            // it has optional args but not supported
            &[],
        ),
        SvSystemFunction::new(
            "$urandom_range",
            // it has optional args but not supported
            &[("maxval", Direction::Input)],
        ),
        SvSystemFunction::new(
            "$dist_uniform",
            &[
                ("seed", Direction::Input),
                ("start", Direction::Input),
                ("end", Direction::Input),
            ],
        ),
        SvSystemFunction::new(
            "$dist_normal",
            &[
                ("seed", Direction::Input),
                ("mean", Direction::Input),
                ("standard_deviation", Direction::Input),
            ],
        ),
        SvSystemFunction::new(
            "$dist_exponential",
            &[("seed", Direction::Input), ("mean", Direction::Input)],
        ),
        SvSystemFunction::new(
            "$dist_poisson",
            &[("seed", Direction::Input), ("mean", Direction::Input)],
        ),
        SvSystemFunction::new(
            "$dist_chi_square",
            &[
                ("seed", Direction::Input),
                ("degree_of_freedom", Direction::Input),
            ],
        ),
        SvSystemFunction::new(
            "$dist_t",
            &[
                ("seed", Direction::Input),
                ("degree_of_freedom", Direction::Input),
            ],
        ),
        SvSystemFunction::new(
            "$dist_erlang",
            &[
                ("seed", Direction::Input),
                ("k_stage", Direction::Input),
                ("mean", Direction::Input),
            ],
        ),
        // Stochastic analysis tasks and functions
        SvSystemFunction::task(
            "$q_initialize",
            &[
                ("q_id", Direction::Input),
                ("q_type", Direction::Input),
                ("max_length", Direction::Input),
                ("status", Direction::Output),
            ],
        ),
        SvSystemFunction::task(
            "$q_add",
            &[
                ("q_id", Direction::Input),
                ("job_id", Direction::Input),
                ("inform_id", Direction::Input),
                ("status", Direction::Output),
            ],
        ),
        SvSystemFunction::task(
            "$q_remove",
            &[
                ("q_id", Direction::Input),
                ("job_id", Direction::Input),
                ("inform_id", Direction::Input),
                ("status", Direction::Output),
            ],
        ),
        SvSystemFunction::new(
            "$q_full",
            &[("q_id", Direction::Input), ("status", Direction::Output)],
        ),
        SvSystemFunction::task(
            "$q_exam",
            &[
                ("q_id", Direction::Input),
                ("q_stat_code", Direction::Input),
                ("q_stat_value", Direction::Input),
                ("status", Direction::Output),
            ],
        ),
        // Programmable logic array modeling system tasks
        SvSystemFunction::task(
            "$async$and$array",
            &[
                ("memory_identifier", Direction::Input),
                ("input_terms", Direction::Input),
                ("output_terms", Direction::Output),
            ],
        ),
        SvSystemFunction::task(
            "$sync$and$array",
            &[
                ("memory_identifier", Direction::Input),
                ("input_terms", Direction::Input),
                ("output_terms", Direction::Output),
            ],
        ),
        SvSystemFunction::task(
            "$async$and$plane",
            &[
                ("memory_identifier", Direction::Input),
                ("input_terms", Direction::Input),
                ("output_terms", Direction::Output),
            ],
        ),
        SvSystemFunction::task(
            "$sync$and$plane",
            &[
                ("memory_identifier", Direction::Input),
                ("input_terms", Direction::Input),
                ("output_terms", Direction::Output),
            ],
        ),
        SvSystemFunction::task(
            "$async$nand$array",
            &[
                ("memory_identifier", Direction::Input),
                ("input_terms", Direction::Input),
                ("output_terms", Direction::Output),
            ],
        ),
        SvSystemFunction::task(
            "$sync$nand$array",
            &[
                ("memory_identifier", Direction::Input),
                ("input_terms", Direction::Input),
                ("output_terms", Direction::Output),
            ],
        ),
        SvSystemFunction::task(
            "$async$nand$plane",
            &[
                ("memory_identifier", Direction::Input),
                ("input_terms", Direction::Input),
                ("output_terms", Direction::Output),
            ],
        ),
        SvSystemFunction::task(
            "$sync$nand$plane",
            &[
                ("memory_identifier", Direction::Input),
                ("input_terms", Direction::Input),
                ("output_terms", Direction::Output),
            ],
        ),
        SvSystemFunction::task(
            "$async$or$array",
            &[
                ("memory_identifier", Direction::Input),
                ("input_terms", Direction::Input),
                ("output_terms", Direction::Output),
            ],
        ),
        SvSystemFunction::task(
            "$sync$or$array",
            &[
                ("memory_identifier", Direction::Input),
                ("input_terms", Direction::Input),
                ("output_terms", Direction::Output),
            ],
        ),
        SvSystemFunction::task(
            "$async$or$plane",
            &[
                ("memory_identifier", Direction::Input),
                ("input_terms", Direction::Input),
                ("output_terms", Direction::Output),
            ],
        ),
        SvSystemFunction::task(
            "$sync$or$plane",
            &[
                ("memory_identifier", Direction::Input),
                ("input_terms", Direction::Input),
                ("output_terms", Direction::Output),
            ],
        ),
        SvSystemFunction::task(
            "$async$nor$array",
            &[
                ("memory_identifier", Direction::Input),
                ("input_terms", Direction::Input),
                ("output_terms", Direction::Output),
            ],
        ),
        SvSystemFunction::task(
            "$sync$nor$array",
            &[
                ("memory_identifier", Direction::Input),
                ("input_terms", Direction::Input),
                ("output_terms", Direction::Output),
            ],
        ),
        SvSystemFunction::task(
            "$async$nor$plane",
            &[
                ("memory_identifier", Direction::Input),
                ("input_terms", Direction::Input),
                ("output_terms", Direction::Output),
            ],
        ),
        SvSystemFunction::task(
            "$sync$nor$plane",
            &[
                ("memory_identifier", Direction::Input),
                ("input_terms", Direction::Input),
                ("output_terms", Direction::Output),
            ],
        ),
        // Miscellaneous tasks and functions
        SvSystemFunction::new("$system", &[("terminal_command_line", Direction::Input)]),
        SvSystemFunction::new("$stacktrace;", &[]),
        // Input/output system tasks and system functions
        SvSystemFunction::task(
            "$display",
            // it has optional args but not supported
            &[],
        ),
        SvSystemFunction::task(
            "$displayb",
            // it has optional args but not supported
            &[],
        ),
        SvSystemFunction::task(
            "$displayo",
            // it has optional args but not supported
            &[],
        ),
        SvSystemFunction::task(
            "$displayh",
            // it has optional args but not supported
            &[],
        ),
        SvSystemFunction::task(
            "$write",
            // it has optional args but not supported
            &[],
        ),
        SvSystemFunction::task(
            "$writeb",
            // it has optional args but not supported
            &[],
        ),
        SvSystemFunction::task(
            "$writeo",
            // it has optional args but not supported
            &[],
        ),
        SvSystemFunction::task(
            "$writeh",
            // it has optional args but not supported
            &[],
        ),
        SvSystemFunction::task(
            "$strobe",
            // it has optional args but not supported
            &[],
        ),
        SvSystemFunction::task(
            "$strobeb",
            // it has optional args but not supported
            &[],
        ),
        SvSystemFunction::task(
            "$strobeo",
            // it has optional args but not supported
            &[],
        ),
        SvSystemFunction::task(
            "$strobeh",
            // it has optional args but not supported
            &[],
        ),
        SvSystemFunction::task(
            "$monitor",
            // it has optional args but not supported
            &[],
        ),
        SvSystemFunction::task(
            "$monitorb",
            // it has optional args but not supported
            &[],
        ),
        SvSystemFunction::task(
            "$monitoro",
            // it has optional args but not supported
            &[],
        ),
        SvSystemFunction::task(
            "$monitorh",
            // it has optional args but not supported
            &[],
        ),
        SvSystemFunction::task("$monitoron", &[]),
        SvSystemFunction::task("$monitoroff", &[]),
        SvSystemFunction::new(
            "$fopen",
            // it has optional args but not supported
            &[("filename", Direction::Input)],
        ),
        SvSystemFunction::task("$fclose", &[("fd", Direction::Input)]),
        SvSystemFunction::task(
            "$fdisplay",
            // it has optional args but not supported
            &[("fd", Direction::Input)],
        ),
        SvSystemFunction::task(
            "$fdisplayb",
            // it has optional args but not supported
            &[("fd", Direction::Input)],
        ),
        SvSystemFunction::task(
            "$fdisplayo",
            // it has optional args but not supported
            &[("fd", Direction::Input)],
        ),
        SvSystemFunction::task(
            "$fdisplayh",
            // it has optional args but not supported
            &[("fd", Direction::Input)],
        ),
        SvSystemFunction::task(
            "$fwrite",
            // it has optional args but not supported
            &[("fd", Direction::Input)],
        ),
        SvSystemFunction::task(
            "$fwriteb",
            // it has optional args but not supported
            &[("fd", Direction::Input)],
        ),
        SvSystemFunction::task(
            "$fwriteo",
            // it has optional args but not supported
            &[("fd", Direction::Input)],
        ),
        SvSystemFunction::task(
            "$fwriteh",
            // it has optional args but not supported
            &[("fd", Direction::Input)],
        ),
        SvSystemFunction::task(
            "$fstrobe",
            // it has optional args but not supported
            &[("fd", Direction::Input)],
        ),
        SvSystemFunction::task(
            "$fstrobeb",
            // it has optional args but not supported
            &[("fd", Direction::Input)],
        ),
        SvSystemFunction::task(
            "$fstrobeo",
            // it has optional args but not supported
            &[("fd", Direction::Input)],
        ),
        SvSystemFunction::task(
            "$fstrobeh",
            // it has optional args but not supported
            &[("fd", Direction::Input)],
        ),
        SvSystemFunction::task(
            "$fmonitor",
            // it has optional args but not supported
            &[("fd", Direction::Input)],
        ),
        SvSystemFunction::task(
            "$fmonitorb",
            // it has optional args but not supported
            &[("fd", Direction::Input)],
        ),
        SvSystemFunction::task(
            "$fmonitoro",
            // it has optional args but not supported
            &[("fd", Direction::Input)],
        ),
        SvSystemFunction::task(
            "$fmonitorh",
            // it has optional args but not supported
            &[("fd", Direction::Input)],
        ),
        SvSystemFunction::task(
            "$swrite",
            // it has optional args but not supported
            &[("output_var", Direction::Output)],
        ),
        SvSystemFunction::task(
            "$swriteb",
            // it has optional args but not supported
            &[("output_var", Direction::Output)],
        ),
        SvSystemFunction::task(
            "$swriteo",
            // it has optional args but not supported
            &[("output_var", Direction::Output)],
        ),
        SvSystemFunction::task(
            "$swriteh",
            // it has optional args but not supported
            &[("output_var", Direction::Output)],
        ),
        SvSystemFunction::task(
            "$sformat",
            // it has optional args but not supported
            &[
                ("output_var", Direction::Output),
                ("format_string", Direction::Input),
            ],
        ),
        SvSystemFunction::new(
            "$sformatf",
            // it has optional args but not supported
            &[("format_string", Direction::Input)],
        ),
        SvSystemFunction::new("$fgetc", &[("fd", Direction::Input)]),
        SvSystemFunction::new(
            "$ungetc",
            &[("c", Direction::Output), ("fd", Direction::Input)],
        ),
        SvSystemFunction::new(
            "$fgets",
            &[("str", Direction::Output), ("fd", Direction::Input)],
        ),
        SvSystemFunction::new(
            "$fscanf",
            // it has optional args but not supported
            &[("fd", Direction::Input), ("format", Direction::Input)],
        ),
        SvSystemFunction::new(
            "$sscanf",
            // it has optional args but not supported
            &[("str", Direction::Input), ("format", Direction::Input)],
        ),
        SvSystemFunction::new(
            "$fread",
            // it has optional args but not supported
            &[
                ("integral_va_or_memory", Direction::Input),
                ("fd", Direction::Input),
            ],
        ),
        SvSystemFunction::new("$ftell", &[("fd", Direction::Input)]),
        SvSystemFunction::new(
            "$fseek",
            &[
                ("fd", Direction::Input),
                ("offset", Direction::Input),
                ("operation", Direction::Input),
            ],
        ),
        SvSystemFunction::new("$rewind", &[("fd", Direction::Input)]),
        SvSystemFunction::task(
            "$fflush",
            // it has optional args but not supported
            &[],
        ),
        SvSystemFunction::new(
            "$ferror",
            // it has optional args but not supported
            &[("fd", Direction::Input), ("str", Direction::Output)],
        ),
        SvSystemFunction::new("$feof", &[("fd", Direction::Input)]),
        // Loading memory array data from a file
        SvSystemFunction::task(
            "$readmemb",
            // it has optional args but not supported
            &[
                ("filename", Direction::Input),
                ("memory_name", Direction::Output),
            ],
        ),
        SvSystemFunction::task(
            "$readmemh",
            // it has optional args but not supported
            &[
                ("filename", Direction::Input),
                ("memory_name", Direction::Output),
            ],
        ),
        // Writing memory array data to a file
        SvSystemFunction::task(
            "$writememb",
            // it has optional args but not supported
            &[
                ("filename", Direction::Input),
                ("memory_name", Direction::Input),
            ],
        ),
        SvSystemFunction::task(
            "$writememh",
            // it has optional args but not supported
            &[
                ("filename", Direction::Input),
                ("memory_name", Direction::Input),
            ],
        ),
        // Command line input
        SvSystemFunction::new("$test$plusargs", &[("string", Direction::Input)]),
        SvSystemFunction::new(
            "$value$plusargs",
            &[
                ("user_string", Direction::Input),
                ("variable", Direction::Output),
            ],
        ),
        // Value change dump (VCD) files
        SvSystemFunction::task("$dumpfile", &[("filename", Direction::Input)]),
        SvSystemFunction::task(
            "$dumpvars",
            // it has optional args but not supported
            &[],
        ),
        SvSystemFunction::task("$dumpoff", &[]),
        SvSystemFunction::task("$dumpon", &[]),
        SvSystemFunction::task("$dumpall", &[]),
        SvSystemFunction::task("$dumplimit", &[("filesize", Direction::Input)]),
        SvSystemFunction::task("$dumpflush", &[]),
        SvSystemFunction::task(
            "$dumpports",
            // it has optional args but not supported
            &[],
        ),
        SvSystemFunction::task("$dumpportsoff", &[("filename", Direction::Input)]),
        SvSystemFunction::task("$dumpportson", &[("filename", Direction::Input)]),
        SvSystemFunction::task("$dumpportsall", &[("filename", Direction::Input)]),
        SvSystemFunction::task(
            "$dumpportslimit",
            &[
                ("filelimit", Direction::Input),
                ("filename", Direction::Input),
            ],
        ),
        SvSystemFunction::task("$dumpportsflush", &[("filename", Direction::Input)]),
    ]
}

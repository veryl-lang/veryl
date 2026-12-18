use crate::AnalyzerError;
use crate::HashSet;
use crate::msb_table::{self, MsbDimension};
use crate::namespace::Namespace;
use crate::symbol::{Direction, ParameterProperty, SymbolKind, Type, TypeKind};
use crate::symbol_table::{self, Msb};

fn trace_type(r#type: &Type) -> Vec<(Type, Option<SymbolKind>)> {
    let mut ret = vec![(r#type.clone(), None)];
    let mut visited = HashSet::default();
    let mut r#type = r#type.clone();
    // A type can name itself through parameters (`const P: type = P`), so
    // stop at a symbol already seen and leave the msb unknown.
    while let TypeKind::UserDefined(ref x) = r#type.kind
        && let Some(id) = x.symbol
        && visited.insert(id)
    {
        let symbol = symbol_table::get(id).unwrap();
        ret.last_mut().unwrap().1 = Some(symbol.kind.clone());
        let next = match &symbol.kind {
            SymbolKind::TypeDef(x) => x.r#type.clone(),
            // A `param` can be overridden, so only a `const` has a known type.
            SymbolKind::Parameter(x)
                if matches!(x.r#type.kind, TypeKind::Type) && x.kind.is_const() =>
            {
                parameter_type(x, &symbol.namespace)
            }
            _ => None,
        };
        let Some(next) = next else {
            break;
        };
        ret.push((next.clone(), None));
        r#type = next;
    }
    ret
}

/// The type a `type` parameter or constant stands for.
fn parameter_type(x: &ParameterProperty, namespace: &Namespace) -> Option<Type> {
    let mut r#type = Type::try_from(x.value.as_ref()?).ok()?;
    if let TypeKind::UserDefined(x) = &mut r#type.kind {
        let symbol = symbol_table::resolve((&x.path.generic_path(), namespace)).ok()?;
        x.symbol = Some(symbol.found.id);
    }
    Some(r#type)
}

pub fn check_msb(list: Vec<Msb>) -> Vec<AnalyzerError> {
    let mut errors = Vec::new();

    for x in list {
        let token = x.token;
        let path = x.path;
        let dimension = x.dimension;
        let mut select_dimension = dimension;

        let resolved = if let Ok(x) = symbol_table::resolve(&path) {
            let via_interface = x.full_path.iter().any(|path| {
                let symbol = symbol_table::get(*path).unwrap();
                match symbol.kind {
                    SymbolKind::Port(x) => {
                        matches!(x.direction, Direction::Interface | Direction::Modport)
                    }
                    SymbolKind::Instance(_) => true,
                    _ => false,
                }
            });
            let r#type = if !via_interface {
                match &x.found.kind {
                    SymbolKind::Variable(x) => Some(x.r#type.clone()),
                    SymbolKind::Port(x) => Some(x.r#type.clone()),
                    SymbolKind::Parameter(x) if !x.is_proto => Some(x.r#type.clone()),
                    SymbolKind::StructMember(x) => Some(x.r#type.clone()),
                    SymbolKind::UnionMember(x) => Some(x.r#type.clone()),
                    _ => None,
                }
            } else {
                // msb through interface is forbidden
                // https://github.com/veryl-lang/veryl/pull/1154
                None
            };

            if let Some(x) = r#type {
                let types = trace_type(&x);

                // SV $size numbers unpacked dims first, then packed, through
                // typedefs too: the order they are selected in. So whichever
                // type declares the selected dim, its number is the count of
                // the selects before it plus one (e.g. `a[0][msb]` on
                // `logic<8>[4]` is $size(a, 2), not 1).
                let mut demension_number = None;
                for (i, (t, k)) in types.iter().enumerate() {
                    let dims = t.array.len() + t.width.len();
                    if select_dimension < dims {
                        demension_number = Some(MsbDimension::Size(dimension + 1));
                        break;
                    }
                    select_dimension -= dims;

                    if select_dimension == 0
                        && (i + 1) == types.len()
                        && matches!(
                            k,
                            Some(SymbolKind::Enum(_))
                                | Some(SymbolKind::Struct(_))
                                | Some(SymbolKind::Union(_))
                        )
                    {
                        // Tools disagree on `$size` over a struct or union
                        // dim, so take `$bits` of the selected element.
                        demension_number = Some(MsbDimension::Bits(dimension));
                        break;
                    }
                }

                if let Some(demension_number) = demension_number {
                    msb_table::insert(token.id, demension_number);
                    true
                } else {
                    false
                }
            } else {
                false
            }
        } else {
            false
        };
        if !resolved {
            errors.push(AnalyzerError::unknown_msb(&token.into()));
        }
    }

    errors
}

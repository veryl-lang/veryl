//! References of user-defined components to the design.

use crate::HashMap;
use crate::ir::Event;
use crate::ir::sir;
use crate::simulator_error::SimulatorError;

/// Turns the reference arguments of the component method calls in `events`
/// into deferred connections of the called components. References to one
/// variable with one description share a connection, so calls passing the
/// same output, wherever they are, hand over one driver.
pub fn bind_component_refs(
    events: &mut HashMap<Event, Vec<sir::Statement>>,
    components: &mut [sir::ExternalComponent],
) -> Result<(), SimulatorError> {
    let mut result = Ok(());
    for (event, stmts) in events {
        if !event.is_initial() && *event != Event::Final {
            continue;
        }
        crate::ir::convert::nested_tb::walk_mut(stmts, &mut |inst, method| {
            let sir::TbMethodKind::Component { args, .. } = method else {
                return;
            };
            for arg in args {
                let sir::ComponentArg::Ref(r) = arg else {
                    continue;
                };
                let sir::ComponentRef::Unbound {
                    kind,
                    members,
                    token,
                } = r.as_mut()
                else {
                    continue;
                };
                let Some(component) = components.iter_mut().find(|c| c.name == *inst) else {
                    result = Err(SimulatorError::unsupported_description(token));
                    continue;
                };
                let connects = std::mem::take(members)
                    .into_iter()
                    .map(|m| component.deferred_connect(m, *token))
                    .collect();
                **r = sir::ComponentRef::Bound {
                    kind: *kind,
                    connects,
                };
            }
        });
    }
    result
}

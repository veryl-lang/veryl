use crate::ir::{
    ArrayLiteralItem, AssignDestination, CasePattern, Declaration, Expression, Factor, ForBound,
    FunctionBody, FunctionCall, Statement, SystemFunctionCall, SystemFunctionKind,
    SystemFunctionOutput, VarId, VarIndex, VarSelect, Variable,
};
use crate::{HashMap, HashSet};

/// Rewrites one copy of an interface's logic to the variables and functions
/// of an instance of it.
///
/// Every walk returns `None` for what it can't rewrite, whose partly rewritten
/// copy must not be used.
pub struct Rebind<'a> {
    /// Interface members to the instance's variables.
    pub members: &'a HashMap<VarId, VarId>,
    /// The position in an array of instances, which every member access takes.
    pub position: &'a [usize],
    /// Variables declared inside a process or a function, of which each copy
    /// has its own.
    pub local_variables: &'a HashMap<VarId, Variable>,
    /// Functions with one body per instance, whose calls take the position.
    pub replicated: &'a HashSet<VarId>,
    /// Functions of the interface to the instance's, filled as calls are met.
    pub functions: &'a mut HashMap<VarId, VarId>,
    /// The functions added to `functions`, whose bodies are yet to be rebound.
    pub called: &'a mut Vec<VarId>,
    pub next_id: &'a mut VarId,
    /// The copies made of `local_variables`.
    pub locals: HashMap<VarId, Variable>,
    local_ids: HashMap<VarId, VarId>,
}

impl<'a> Rebind<'a> {
    pub fn new(
        members: &'a HashMap<VarId, VarId>,
        position: &'a [usize],
        local_variables: &'a HashMap<VarId, Variable>,
        replicated: &'a HashSet<VarId>,
        functions: &'a mut HashMap<VarId, VarId>,
        called: &'a mut Vec<VarId>,
        next_id: &'a mut VarId,
    ) -> Self {
        Self {
            members,
            position,
            local_variables,
            replicated,
            functions,
            called,
            next_id,
            locals: HashMap::default(),
            local_ids: HashMap::default(),
        }
    }

    fn fresh_id(&mut self) -> VarId {
        let id = *self.next_id;
        self.next_id.inc();
        id
    }

    fn local(&mut self, id: &mut VarId) -> Option<()> {
        if let Some(x) = self.local_ids.get(id) {
            *id = *x;
            return Some(());
        }
        let mut variable = self.local_variables.get(id)?.clone();
        let new_id = self.fresh_id();
        variable.id = new_id;
        self.locals.insert(new_id, variable);
        self.local_ids.insert(*id, new_id);
        *id = new_id;
        Some(())
    }

    fn variable(
        &mut self,
        id: &mut VarId,
        index: &mut VarIndex,
        select: &mut VarSelect,
    ) -> Option<()> {
        for x in index.expressions_mut() {
            self.expression(x)?;
        }
        for x in &mut select.0 {
            self.expression(x)?;
        }
        if let Some((_, x)) = &mut select.1 {
            self.expression(x)?;
        }
        let Some(x) = self.members.get(id) else {
            return self.local(id);
        };
        *id = *x;
        if !self.position.is_empty() {
            index.add_prelude(&VarIndex::from_position(self.position));
        }
        Some(())
    }

    fn destination(&mut self, x: &mut AssignDestination) -> Option<()> {
        self.variable(&mut x.id, &mut x.index, &mut x.select)
    }

    fn function(&mut self, id: &mut VarId) {
        let old_id = *id;
        *id = match self.functions.get(&old_id) {
            Some(x) => *x,
            None => {
                let new_id = self.fresh_id();
                self.functions.insert(old_id, new_id);
                self.called.push(old_id);
                new_id
            }
        };
    }

    fn call(&mut self, x: &mut FunctionCall) -> Option<()> {
        if !self.position.is_empty() && self.replicated.contains(&x.id) {
            let mut index = self.position.to_vec();
            index.extend(x.index.take().unwrap_or_default());
            x.index = Some(index);
        }
        self.function(&mut x.id);
        for x in x.inputs.values_mut() {
            self.expression(x)?;
        }
        for x in x.outputs.values_mut().flatten() {
            self.destination(x)?;
        }
        Some(())
    }

    fn system_call(&mut self, x: &mut SystemFunctionCall) -> Option<()> {
        match &mut x.kind {
            SystemFunctionKind::Bits(x)
            | SystemFunctionKind::Clog2(x)
            | SystemFunctionKind::Onehot(x)
            | SystemFunctionKind::IsUnknown(x)
            | SystemFunctionKind::Signed(x)
            | SystemFunctionKind::Unsigned(x) => self.expression(&mut x.0)?,
            SystemFunctionKind::Size(x, dimension) => {
                self.expression(&mut x.0)?;
                if let Some(x) = dimension {
                    self.expression(&mut x.0)?;
                }
            }
            SystemFunctionKind::Readmemh(x, output) => {
                self.expression(&mut x.0)?;
                let SystemFunctionOutput::Local(output) = output else {
                    return None;
                };
                for x in output {
                    self.destination(x)?;
                }
            }
            SystemFunctionKind::Display(args)
            | SystemFunctionKind::Write(args)
            | SystemFunctionKind::Sformatf(args) => {
                for x in args {
                    self.expression(&mut x.0)?;
                }
            }
            SystemFunctionKind::Sformat(output, args) => {
                let SystemFunctionOutput::Local(output) = output else {
                    return None;
                };
                for x in output {
                    self.destination(x)?;
                }
                for x in args {
                    self.expression(&mut x.0)?;
                }
            }
            SystemFunctionKind::Assert { cond, args, .. } => {
                self.expression(&mut cond.0)?;
                for x in args {
                    self.expression(&mut x.0)?;
                }
            }
            SystemFunctionKind::Finish => (),
        }
        Some(())
    }

    fn expression(&mut self, x: &mut Expression) -> Option<()> {
        match x {
            Expression::Term(x) => match x.as_mut() {
                Factor::Variable(id, index, select, _) => self.variable(id, index, select)?,
                Factor::FunctionCall(x) => self.call(x)?,
                Factor::SystemFunctionCall(x) => self.system_call(x)?,
                Factor::HierVariable(_) => return None,
                Factor::Value(_)
                | Factor::Anonymous(_)
                | Factor::ResetValue(_, _, _)
                | Factor::Unknown(_) => (),
            },
            Expression::Unary(_, x, _) => self.expression(x)?,
            Expression::Binary(x, _, y, _) => {
                self.expression(x)?;
                self.expression(y)?;
            }
            Expression::Ternary(x, y, z, _) => {
                self.expression(x)?;
                self.expression(y)?;
                self.expression(z)?;
            }
            Expression::Concatenation(x, _) => {
                for (x, repeat) in x {
                    self.expression(x)?;
                    if let Some(x) = repeat {
                        self.expression(x)?;
                    }
                }
            }
            Expression::ArrayLiteral(x, _) => {
                for x in x {
                    match x {
                        ArrayLiteralItem::Value(x, repeat) => {
                            self.expression(x)?;
                            if let Some(x) = repeat {
                                self.expression(x)?;
                            }
                        }
                        ArrayLiteralItem::Defaul(x) => self.expression(x)?,
                    }
                }
            }
            Expression::StructConstructor(_, x, _) => {
                for (_, x) in x {
                    self.expression(x)?;
                }
            }
        }
        Some(())
    }

    fn statements(&mut self, statements: &mut [Statement]) -> Option<()> {
        for x in statements {
            match x {
                Statement::Assign(x) => {
                    if x.hier_dst.is_some() {
                        return None;
                    }
                    for x in &mut x.dst {
                        self.destination(x)?;
                    }
                    self.expression(&mut x.expr)?;
                }
                Statement::If(x) => {
                    self.expression(&mut x.cond)?;
                    self.statements(&mut x.true_side)?;
                    self.statements(&mut x.false_side)?;
                }
                Statement::IfReset(x) => {
                    self.statements(&mut x.true_side)?;
                    self.statements(&mut x.false_side)?;
                }
                Statement::Case(x) => {
                    self.expression(&mut x.case_target)?;
                    for arm in &mut x.arms {
                        for x in &mut arm.patterns {
                            match x {
                                CasePattern::Eq(x) => self.expression(x)?,
                                CasePattern::Range { lo, hi, .. } => {
                                    self.expression(lo)?;
                                    self.expression(hi)?;
                                }
                            }
                        }
                        self.statements(&mut arm.body)?;
                    }
                    self.statements(&mut x.default)?;
                }
                Statement::For(x) => {
                    let (start, end) = x.range.bounds_mut();
                    for x in [start, end] {
                        if let ForBound::Expression(x) = x {
                            self.expression(x)?;
                        }
                    }
                    self.local(&mut x.var_id)?;
                    self.statements(&mut x.body)?;
                }
                Statement::SystemFunctionCall(x) => self.system_call(x)?,
                Statement::FunctionCall(x) => self.call(x)?,
                Statement::TbMethodCall(_) => return None,
                Statement::Break | Statement::Unsupported(_) | Statement::Null => (),
            }
        }
        Some(())
    }

    pub fn declaration(&mut self, x: &mut Declaration) -> Option<()> {
        match x {
            Declaration::Comb(x) => self.statements(&mut x.statements),
            Declaration::Ff(x) => {
                let clock = &mut x.clock;
                self.variable(&mut clock.id, &mut clock.index, &mut clock.select)?;
                if let Some(x) = &mut x.reset {
                    self.variable(&mut x.id, &mut x.index, &mut x.select)?;
                }
                self.statements(&mut x.statements)
            }
            Declaration::Initial(x) => self.statements(&mut x.statements),
            Declaration::Final(x) => self.statements(&mut x.statements),
            // Both are addressed by a path through the interface instance.
            Declaration::Inst(_) | Declaration::External(_) => None,
            Declaration::Unsupported(_) | Declaration::Null => Some(()),
        }
    }

    pub fn function_body(&mut self, x: &mut FunctionBody) -> Option<()> {
        if let Some(x) = &mut x.ret {
            self.local(x)?;
        }
        for x in x.arg_map.values_mut() {
            self.local(x)?;
        }
        self.statements(&mut x.statements)
    }
}

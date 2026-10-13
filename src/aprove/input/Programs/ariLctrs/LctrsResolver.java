package aprove.input.Programs.ariLctrs;

import java.math.*;
import java.util.*;
import java.util.regex.*;

import aprove.verification.dpframework.BasicStructures.*;
import aprove.verification.dpframework.LCTRSProblem.*;
import aprove.verification.oldframework.BasicStructures.*;
import immutables.*;

/**
 * Turns the terms of a rule or definition as they are written ({@link RawTerm}) into the terms of an LCTRS,
 * in three steps:
 * <ol>
 * <li><b>Name resolution</b> classifies every identifier, using the declarations so far: a term symbol, a
 * defined symbol, a value, a theory symbol of SMT-LIB (which may stand for several operations, like
 * <code>=</code> on Bool and on Int) or a variable. Variadic uses of theory symbols are replaced by their
 * meaning, which SMT-LIB only allows in formulas: in guards and the bodies of definitions.</li>
 * <li><b>Sort inference</b> finds the sorts of the variables. It reports nothing, since a sort that is not
 * known yet may follow from a later part of the rule.</li>
 * <li><b>Construction</b> checks that the terms are well-sorted, which decides the operations of the theory
 * symbols, builds the terms with the function symbols of the operations ({@link LCTRSTheoryOp#symbol()}) and
 * replaces the applications of definitions by their bodies.</li>
 * </ol>
 *
 * <p>The logical variables of a rule are determined from its guard as it is written, before the
 * definitions are expanded: a definition may ignore its argument, but the variable is still instantiated by
 * values only (see {@link LCTRSRule}).</p>
 */
final class LctrsResolver {

    /** Theory symbols that may be applied to more than two arguments in formulas, associating to the left. */
    private static final Set<String> LEFT_ASSOCIATIVE = Set.of("and", "or", "xor", "-", "+", "*", "div", "/");

    /**
     * The left-associative symbols that are also associative: their expansion is a balanced tree, which keeps
     * the depth of the term logarithmic in the number of arguments.
     */
    private static final Set<String> ASSOCIATIVE = Set.of("and", "or", "xor");

    /** Theory symbols that may be applied to more than two arguments in formulas, associating to the right. */
    private static final Set<String> RIGHT_ASSOCIATIVE = Set.of("=>");

    /** Theory symbols where more than two arguments stand for the conjunction over neighbouring arguments. */
    private static final Set<String> CHAINABLE = Set.of("=", "<=", "<", ">=", ">");

    /** Theory symbols where more than two arguments stand for the conjunction over all pairs of arguments. */
    private static final Set<String> PAIRWISE = Set.of("distinct");

    /** The maximal number of symbols of a term with the definitions replaced by their bodies. */
    private static final int MAX_EXPANDED_SIZE = 100_000;

    /** A numeral of SMT-LIB has no leading zero. */
    private static final Pattern LEADING_ZERO = Pattern.compile("-?0[0-9].*");

    /** The ARI format has no negative zero. */
    private static final Pattern NEGATIVE_ZERO = Pattern.compile("-0(\\.0+)?");

    // ---------------------------------------------------------------------------------------------------
    // the terms after name resolution
    // ---------------------------------------------------------------------------------------------------

    /**
     * A term after name resolution. It has three jobs:
     * <ol>
     * <li>it resolves every name once, so that a problem with a name is reported once and not in every round
     * of sort inference, and sort inference and construction need not look the names up again in the same
     * order;</li>
     * <li>it carries the candidate operations of a theory symbol until sort inference has decided them;</li>
     * <li>it holds the expansion of a variadic symbol, which is not written in the input, and points to the
     * term as it is written for the diagnostics ({@link #source()}).</li>
     * </ol>
     * It has its number of symbols and its depth, so that the expansions of variadic symbols can be bounded.
     * The definitions are not expanded yet, so their bodies are not counted.
     */
    private sealed interface Expr permits Var, App, Val, Op {

        RawTerm source();

        default long size() {
            return 1;
        }

        /**
         * @return the number of nested applications, as the parentheses count it for a term as written
         */
        default int depth() {
            return 0;
        }

    }

    private record Var(TRSVariable variable, RawTerm source) implements Expr {
    }

    /**
     * An application of a term symbol (if definition is null) or of a defined symbol.
     */
    private record App(
        FunctionSymbol symbol,
        LCTRSSortDeclaration declaration,
        LctrsDeclarations.Definition definition,
        List<Expr> args,
        RawTerm source,
        long size,
        int depth) implements Expr
    {

        App(
            final FunctionSymbol symbol,
            final LCTRSSortDeclaration declaration,
            final LctrsDeclarations.Definition definition,
            final List<Expr> args,
            final RawTerm source)
        {
            this(symbol, declaration, definition, args, source, LctrsResolver.size(args), LctrsResolver.depth(args));
        }

    }

    private record Val(LCTRSValue value, RawTerm source) implements Expr {
    }

    /**
     * An application of a theory symbol, whose operation is one of the candidates, depending on the sorts.
     */
    private record Op(
        String smtName,
        List<LCTRSTheoryOp> candidates,
        List<Expr> args,
        RawTerm source,
        long size,
        int depth) implements Expr
    {

        Op(final String smtName, final List<LCTRSTheoryOp> candidates, final List<Expr> args, final RawTerm source) {
            this(smtName, candidates, args, source, LctrsResolver.size(args), LctrsResolver.depth(args));
        }

    }

    /**
     * @return the size of an application to the arguments
     */
    private static long size(final List<Expr> args) {
        long res = 1;
        for (final Expr arg : args) {
            res += arg.size();
        }
        return res;
    }

    private static int depth(final List<Expr> args) {
        int res = 0;
        for (final Expr arg : args) {
            res = Math.max(res, arg.depth());
        }
        return res + 1;
    }

    /**
     * A problem of the input at a term (or at the declaration if the term is null).
     */
    private record Problem(RawTerm at, String message) {
    }

    /**
     * A constructed term with its sort. If there are problems, the term and the sort can be null.
     */
    private record Built(TRSTerm term, LCTRSSort sort) {
    }

    private final LctrsDeclarations declarations;

    /**
     * @param declarations the declarations so far, which are used to resolve the names
     */
    LctrsResolver(final LctrsDeclarations declarations) {
        this.declarations = declarations;
    }

    // ---------------------------------------------------------------------------------------------------
    // rules and definitions
    // ---------------------------------------------------------------------------------------------------

    /**
     * Resolves a rule <code>(rule left right :guard guard :var (variables))</code>; the problems are reported
     * as errors of the declarations.
     *
     * @param guard the guard, or null if the rule has none
     * @param declaredSorts the sorts of the variables in <code>:var</code>, or null if there is none
     * @return the rule, or null if it has problems
     */
    LCTRSRule rule(
        final RawTerm left,
        final RawTerm right,
        final RawTerm guard,
        final Map<TRSVariable, LCTRSSort> declaredSorts,
        final int line)
    {
        final List<Problem> problems = new ArrayList<>();
        final Expr l = this.classify(left, false, problems);
        final Expr r = this.classify(right, false, problems);
        final Expr g = guard == null ? null : this.classify(guard, true, problems);
        if (l != null && !(l instanceof final App app && app.definition() == null)) {
            problems.add(new Problem(left, "The left-hand side must have a declared function symbol at its root."));
        }
        if (!problems.isEmpty() || l == null || r == null || guard != null && g == null) {
            this.report(problems, line, "");
            return null;
        }
        // the logical variables are determined before the definitions are expanded
        final Set<TRSVariable> onLeft = new HashSet<>();
        LctrsResolver.collectVariables(l, onLeft);
        final Set<TRSVariable> logical = new LinkedHashSet<>();
        LctrsResolver.collectVariables(r, logical);
        logical.removeAll(onLeft);
        if (g != null) {
            LctrsResolver.collectVariables(g, logical);
        }
        final Map<TRSVariable, LCTRSSort> variableSorts =
            declaredSorts == null ? new LinkedHashMap<>() : new LinkedHashMap<>(declaredSorts);
        // infer sorts of variables until all are known or nothing changes
        int known;
        do {
            known = variableSorts.size();
            final LCTRSSort sort = this.inferSorts(l, null, variableSorts);
            this.inferSorts(r, sort, variableSorts);
            if (g != null) {
                this.inferSorts(g, LCTRSSort.BOOL, variableSorts);
            }
        } while (variableSorts.size() > known
            && !(variableSorts.keySet().containsAll(onLeft) && variableSorts.keySet().containsAll(logical)));
        final Built builtLeft = this.build(l, null, variableSorts, problems);
        final TRSTerm builtRight = this.build(r, builtLeft.sort(), variableSorts, problems).term();
        final TRSTerm builtGuard =
            g == null ? LCTRSRule.TRUE : this.build(g, LCTRSSort.BOOL, variableSorts, problems).term();
        if (problems.isEmpty()) {
            // a logical variable is instantiated by a value, but there are no values of an uninterpreted sort
            for (final TRSVariable variable : logical) {
                if (!variableSorts.get(variable).isTheorySort()) {
                    problems.add(new Problem(null, "The variable " + variable + " has the sort "
                        + variableSorts.get(variable) + ", but it occurs in the guard or only on the right-hand "
                        + "side, so it must have a theory sort."));
                }
            }
        }
        final Problem expansion =
            guard == null || !problems.isEmpty() ? null : LctrsResolver.checkExpanded(builtGuard, guard);
        if (expansion != null) {
            problems.add(expansion);
        }
        if (!problems.isEmpty()) {
            this.report(problems, line, "");
            return null;
        }
        return new LCTRSRule((TRSFunctionApplication) builtLeft.term(), builtRight, builtGuard, variableSorts, logical);
    }

    /**
     * Resolves a definition <code>(define-fun name (parameters) resultSort body)</code>; the problems are
     * reported as errors of the declarations.
     *
     * @return the definition with its body expanded, or null if it has problems
     */
    LctrsDeclarations.Definition definition(
        final String name,
        final Map<TRSVariable, LCTRSSort> parameters,
        final LCTRSSort resultSort,
        final RawTerm body,
        final int line)
    {
        final String prefix = "In the definition of " + name + ": ";
        final List<Problem> problems = new ArrayList<>();
        final Expr b = this.classify(body, true, problems);
        if (b == null) {
            this.report(problems, line, prefix);
            return null;
        }
        final Set<TRSVariable> variables = new LinkedHashSet<>();
        LctrsResolver.collectVariables(b, variables);
        variables.removeAll(parameters.keySet());
        if (!variables.isEmpty()) {
            problems.add(new Problem(body, "Its body contains the unknown identifiers " + variables + "."));
        }
        final List<LCTRSSort> sorts = new ArrayList<>(parameters.values());
        sorts.add(resultSort);
        if (!sorts.stream().allMatch(LCTRSSort::isTheorySort)) {
            problems.add(new Problem(null, "Its parameters and its result must have theory sorts."));
        }
        final TRSTerm expanded = problems.isEmpty() ? this.build(b, resultSort, parameters, problems).term() : null;
        final Problem expansion = problems.isEmpty() ? LctrsResolver.checkExpanded(expanded, body) : null;
        if (expansion != null) {
            problems.add(expansion);
        }
        if (!problems.isEmpty()) {
            this.report(problems, line, prefix);
            return null;
        }
        return new LctrsDeclarations.Definition(
            List.copyOf(parameters.keySet()),
            new LCTRSSortDeclaration(sorts.subList(0, parameters.size()), resultSort),
            expanded);
    }

    private void report(final List<Problem> problems, final int line, final String prefix) {
        final Set<String> reported = new HashSet<>();
        for (final Problem problem : problems) {
            final int problemLine = problem.at() == null ? line : problem.at().line();
            final int column = problem.at() == null ? -1 : problem.at().column();
            if (reported.add(problemLine + ":" + column + ":" + problem.message())) {
                this.declarations.error(problemLine, column, prefix + problem.message());
            }
        }
    }

    /**
     * The terms as written are limited by the parser, but replacing the definitions by their bodies can make
     * them larger and deeper.
     *
     * @param expanded a term with the definitions replaced by their bodies
     * @param source the term as written
     * @return the problem if the expanded term is nested more deeply than {@link RawTerm#MAX_NESTING_DEPTH}
     * or has more than {@link #MAX_EXPANDED_SIZE} symbols, otherwise null
     */
    private static Problem checkExpanded(final TRSTerm expanded, final RawTerm source) {
        // A shared argument counts at every occurrence. Keep one iterator per open application and
        // stop at the first limit, even if a small definition denotes an exponentially large tree.
        final Deque<Iterator<TRSTerm>> stack = new ArrayDeque<>();
        stack.push(List.of(expanded).iterator());
        int remaining = MAX_EXPANDED_SIZE;
        while (!stack.isEmpty()) {
            if (!stack.peek().hasNext()) {
                stack.pop();
                continue;
            }
            if (remaining-- == 0) {
                return new Problem(source, "With the definitions replaced by their bodies, the term has more than "
                    + MAX_EXPANDED_SIZE + " symbols.");
            }
            final TRSTerm term = stack.peek().next();
            if (term instanceof TRSFunctionApplication app && !app.getArguments().isEmpty()) {
                if (stack.size() > RawTerm.MAX_NESTING_DEPTH) {
                    return new Problem(source, "With the definitions replaced by their bodies, the term exceeds the "
                        + "supported nesting depth of " + RawTerm.MAX_NESTING_DEPTH + ".");
                }
                stack.push(app.getArguments().iterator());
            }
        }
        return null;
    }

    // ---------------------------------------------------------------------------------------------------
    // name resolution
    // ---------------------------------------------------------------------------------------------------

    /**
     * @param formula true in guards and bodies of definitions, which only consist of theory symbols,
     * defined symbols and variables, and where theory symbols may be variadic
     * @return the classified term, or null (with a problem) if it has none
     */
    private Expr classify(final RawTerm term, final boolean formula, final List<Problem> problems) {
        final Expr res = this.classifyOnce(term, formula, problems);
        if (res != null && res.depth() > RawTerm.MAX_NESTING_DEPTH) {
            // only an expansion of a variadic symbol can get here, the parser limits the terms as written
            problems.add(new Problem(term, RawTerm.tooDeepMessage()));
            return null;
        }
        return res;
    }

    private Expr classifyOnce(final RawTerm term, final boolean formula, final List<Problem> problems) {
        final String name = term.name();
        final int arity = term.arguments().size();
        final List<Expr> args = new ArrayList<>();
        boolean complete = true;
        for (final RawTerm arg : term.arguments()) {
            final Expr classified = this.classify(arg, formula, problems);
            complete &= classified != null;
            args.add(classified);
        }
        final Integer declaredArity = this.declarations.arity(name);
        if (declaredArity != null) {
            if (declaredArity != arity) {
                problems.add(new Problem(term, "The symbol " + name + " is applied to " + arity + " instead of "
                    + declaredArity + " arguments."));
                return null;
            }
            final FunctionSymbol f = FunctionSymbol.create(name, arity);
            final LctrsDeclarations.Definition definition = this.declarations.definition(f);
            if (definition != null && !formula) {
                problems.add(new Problem(term, "Unsupported: the defined symbol " + name
                    + " can only be used in guards and definitions, not in the sides of rules."));
                return null;
            }
            if (definition == null && formula) {
                problems.add(new Problem(term, "Guards and definitions must be logical terms, but the term symbol "
                    + name + " occurs."));
                return null;
            }
            final LCTRSSortDeclaration declaration =
                definition == null ? this.declarations.functions().get(f) : definition.declaration();
            return complete ? new App(f, declaration, definition, args, term) : null;
        }
        if (arity == 0 && (name.equals("true") || name.equals("false"))) {
            return new Val(new LCTRSValue.BoolValue(name.equals("true")), term);
        }
        if (arity == 0 && RawTerm.isNumberLiteral(name)) {
            return this.number(term, problems);
        }
        final List<LCTRSTheoryOp> candidates = this.ops(name, arity);
        if (!candidates.isEmpty()) {
            return complete ? new Op(name, candidates, args, term) : null;
        }
        if (arity == 0 && !this.declarations.isTheoryName(name)) {
            return new Var(TRSTerm.createVariable(name), term);
        }
        if (arity > 2 && LctrsResolver.isVariadic(name) && !this.ops(name, 2).isEmpty()) {
            if (!formula) {
                problems.add(new Problem(term, "The theory symbol " + name + " is applied to " + arity
                    + " arguments, but theory symbols are only variadic in guards and definitions."));
                return null;
            }
            if (!complete) {
                return null;
            }
            final Expr expanded = this.expandVariadic(term, args);
            if (expanded == null || expanded.size() > LctrsResolver.MAX_EXPANDED_SIZE) {
                problems.add(new Problem(term, "The expansion of the variadic symbol " + name + " has more than "
                    + LctrsResolver.MAX_EXPANDED_SIZE + " symbols."));
                return null;
            }
            return expanded;
        }
        problems.add(new Problem(term, "Unknown function symbol " + name + " with " + arity
            + " arguments (a variable or value cannot be applied)."));
        return null;
    }

    private static boolean isVariadic(final String name) {
        return LctrsResolver.LEFT_ASSOCIATIVE.contains(name) || LctrsResolver.RIGHT_ASSOCIATIVE.contains(name)
            || LctrsResolver.CHAINABLE.contains(name) || LctrsResolver.PAIRWISE.contains(name);
    }

    /**
     * @return the meaning of a theory symbol with more than two arguments: left- or right-associative, the
     * conjunction of the neighbouring arguments (chainable) or of all pairs of arguments (pairwise); or null
     * if that conjunction has more than {@link #MAX_EXPANDED_SIZE} symbols. Associative symbols and
     * conjunctions become balanced trees.
     */
    private Expr expandVariadic(final RawTerm term, final List<Expr> args) {
        final String name = term.name();
        final int arity = args.size();
        if (LctrsResolver.ASSOCIATIVE.contains(name)) {
            return this.balanced(name, args, term);
        }
        if (LctrsResolver.LEFT_ASSOCIATIVE.contains(name)) {
            Expr res = args.get(0);
            for (int i = 1; i < arity; i++) {
                res = this.binary(name, res, args.get(i), term);
            }
            return res;
        }
        if (LctrsResolver.RIGHT_ASSOCIATIVE.contains(name)) {
            Expr res = args.get(arity - 1);
            for (int i = arity - 2; i >= 0; i--) {
                res = this.binary(name, args.get(i), res, term);
            }
            return res;
        }
        final boolean pairwise = LctrsResolver.PAIRWISE.contains(name);
        final List<Expr> conjuncts = new ArrayList<>();
        long size = 0;
        for (int i = 0; i < arity - 1; i++) {
            for (int j = i + 1; j < (pairwise ? arity : i + 2); j++) {
                final Expr conjunct = this.binary(name, args.get(i), args.get(j), term);
                size += conjunct.size();
                if (size > LctrsResolver.MAX_EXPANDED_SIZE) {
                    // stop early, since the number of pairs is quadratic
                    return null;
                }
                conjuncts.add(conjunct);
            }
        }
        return this.balanced("and", conjuncts, term);
    }

    /**
     * @return the balanced tree of applications of the associative symbol to the terms, which has the same
     * shape as the left-associative one for up to three terms
     */
    private Expr balanced(final String name, final List<Expr> terms, final RawTerm source) {
        if (terms.size() == 1) {
            return terms.get(0);
        }
        final int middle = (terms.size() + 1) / 2;
        return this.binary(
            name,
            this.balanced(name, terms.subList(0, middle), source),
            this.balanced(name, terms.subList(middle, terms.size()), source),
            source);
    }

    private Expr binary(final String name, final Expr left, final Expr right, final RawTerm source) {
        return new Op(name, this.ops(name, 2), List.of(left, right), source);
    }

    /**
     * @return the operations of the declared theories with this name in SMT-LIB and arity
     */
    private List<LCTRSTheoryOp> ops(final String smtName, final int arity) {
        return this.declarations.theories().overloads(smtName, arity);
    }

    /**
     * @return the value that the literal of a number denotes in the declared theories, in canonical form:
     * a numeral is an integer if there are integers and otherwise a real number, a decimal is a real number;
     * or null (with a problem) if it denotes none
     */
    private Expr number(final RawTerm term, final List<Problem> problems) {
        final String literal = term.name();
        if (LctrsResolver.LEADING_ZERO.matcher(literal).matches()) {
            problems.add(new Problem(term, "The literal " + literal + " is invalid since it has a leading zero."));
            return null;
        }
        if (LctrsResolver.NEGATIVE_ZERO.matcher(literal).matches()) {
            problems.add(new Problem(term, "The literal " + literal + " is invalid since zero has no sign."));
            return null;
        }
        final Set<LCTRSSort.Interpreted> sorts = this.declarations.theories().getSorts();
        if (literal.indexOf('.') < 0 && sorts.contains(LCTRSSort.Interpreted.INT)) {
            return new Val(new LCTRSValue.IntValue(new BigInteger(literal)), term);
        }
        if (sorts.contains(LCTRSSort.Interpreted.REAL)) {
            return new Val(LCTRSValue.RealValue.of(new BigDecimal(literal)), term);
        }
        problems.add(new Problem(term, "The literal " + literal + " is no value of the declared theories."));
        return null;
    }

    private static void collectVariables(final Expr expr, final Set<TRSVariable> variables) {
        switch (expr) {
        case final Var var -> variables.add(var.variable());
        case final App app -> app.args().forEach(arg -> LctrsResolver.collectVariables(arg, variables));
        case final Op op -> op.args().forEach(arg -> LctrsResolver.collectVariables(arg, variables));
        case final Val val -> {
            // no variables
        }
        }
    }

    // ---------------------------------------------------------------------------------------------------
    // sort inference
    // ---------------------------------------------------------------------------------------------------

    /**
     * Infers sorts of variables: a variable without sort gets the sort that its context expects.
     *
     * @param expected the sort that the context of the term expects or null if it does not expect one
     * @param variableSorts the known sorts of the variables, inferred sorts are added
     * @return the sort of the term or null if it is not known (yet)
     */
    private LCTRSSort inferSorts(
        final Expr expr,
        final LCTRSSort expected,
        final Map<TRSVariable, LCTRSSort> variableSorts)
    {
        switch (expr) {
        case final Var var -> {
            if (expected != null) {
                variableSorts.putIfAbsent(var.variable(), expected);
            }
            return variableSorts.get(var.variable());
        }
        case final Val val -> {
            return val.value().sort();
        }
        case final App app -> {
            for (int i = 0; i < app.args().size(); i++) {
                this.inferSorts(app.args().get(i), app.declaration().argumentSorts().get(i), variableSorts);
            }
            return app.declaration().resultSort();
        }
        case final Op op -> {
            final int arity = op.args().size();
            final LCTRSSort[] argumentSorts = new LCTRSSort[arity];
            for (int i = 0; i < arity; i++) {
                argumentSorts[i] = this.inferSorts(op.args().get(i), null, variableSorts);
            }
            final LCTRSSort[] instance = LctrsResolver.instantiate(op.candidates(), argumentSorts, expected);
            if (instance == null) {
                return null;
            }
            // the operation may tell the sorts of arguments that were not known
            for (int i = 0; i < arity; i++) {
                if (argumentSorts[i] == null && instance[i] != null) {
                    this.inferSorts(op.args().get(i), instance[i], variableSorts);
                }
            }
            return instance[arity];
        }
        }
    }

    /**
     * Determines the operation of a theory symbol from the sorts that are known.
     *
     * @param arguments the sorts of the arguments where null stands for a sort that is not known
     * @param result the sort that is expected of the result or null; it is ignored if no operation fits it
     * @return the sorts of the arguments followed by the sort of the result, where null stands for a sort
     * on which the operations that fit the given sorts disagree; or null if no operation fits the arguments
     */
    private static LCTRSSort[] instantiate(
        final List<LCTRSTheoryOp> candidates,
        final LCTRSSort[] arguments,
        final LCTRSSort result)
    {
        LCTRSSort[] res = null;
        for (final LCTRSTheoryOp candidate : candidates) {
            final LCTRSSortDeclaration declaration = candidate.declaration();
            final LCTRSSort[] sorts = declaration.argumentSorts().toArray(new LCTRSSort[arguments.length + 1]);
            sorts[arguments.length] = declaration.resultSort();
            boolean fits = result == null || result.equals(sorts[arguments.length]);
            for (int i = 0; i < arguments.length; i++) {
                fits &= arguments[i] == null || arguments[i].equals(sorts[i]);
            }
            if (fits && res == null) {
                res = sorts;
            } else if (fits) {
                for (int i = 0; i < res.length; i++) {
                    res[i] = Objects.equals(res[i], sorts[i]) ? res[i] : null;
                }
            }
        }
        return res == null && result != null ? LctrsResolver.instantiate(candidates, arguments, null) : res;
    }

    // ---------------------------------------------------------------------------------------------------
    // construction
    // ---------------------------------------------------------------------------------------------------

    /**
     * Checks that a classified term is well-sorted and builds it, replacing the applications of definitions by
     * their bodies. The sorts of its variables must have been inferred before.
     *
     * @param expected the sort that the context of the term expects or null if it does not expect one
     * @param problems collects what makes the term ill-sorted; applications are only built while it is empty
     */
    private Built build(
        final Expr expr,
        final LCTRSSort expected,
        final Map<TRSVariable, LCTRSSort> variableSorts,
        final List<Problem> problems)
    {
        final Built res = switch (expr) {
        case final Var var -> {
            final LCTRSSort sort = variableSorts.get(var.variable());
            if (sort == null) {
                problems.add(new Problem(var.source(), "The sort of the variable " + var.variable()
                    + " cannot be inferred, declare it."));
            }
            yield new Built(var.variable(), sort);
        }
        case final Val val -> new Built(LCTRSSignature.term(val.value()), val.value().sort());
        case final App app -> this.buildApp(app, variableSorts, problems);
        case final Op op -> this.buildOp(op, expected, variableSorts, problems);
        };
        if (res.sort() != null && expected != null && !res.sort().equals(expected)) {
            problems.add(new Problem(expr.source(), expr.source() + " has the sort " + res.sort() + ", but " + expected
                + " is expected."));
        }
        return res;
    }

    private Built buildApp(
        final App app,
        final Map<TRSVariable, LCTRSSort> variableSorts,
        final List<Problem> problems)
    {
        final LCTRSSortDeclaration declaration = app.declaration();
        final List<TRSTerm> args = new ArrayList<>();
        for (int i = 0; i < app.args().size(); i++) {
            args.add(this.build(app.args().get(i), declaration.argumentSorts().get(i), variableSorts, problems).term());
        }
        if (!problems.isEmpty()) {
            return new Built(null, declaration.resultSort());
        }
        if (app.definition() == null) {
            return new Built(TRSTerm.createFunctionApplication(app.symbol(), args), declaration.resultSort());
        }
        // the body uses no definitions, so it is replaced only once
        final Map<TRSVariable, TRSTerm> substitution = new LinkedHashMap<>();
        for (int i = 0; i < args.size(); i++) {
            substitution.put(app.definition().parameters().get(i), args.get(i));
        }
        return new Built(
            app.definition().body().applySubstitution(TRSSubstitution.create(ImmutableCreator.create(substitution))),
            declaration.resultSort());
    }

    private Built buildOp(
        final Op op,
        final LCTRSSort expected,
        final Map<TRSVariable, LCTRSSort> variableSorts,
        final List<Problem> problems)
    {
        final int arity = op.args().size();
        final List<TRSTerm> args = new ArrayList<>();
        final LCTRSSort[] argumentSorts = new LCTRSSort[arity];
        for (int i = 0; i < arity; i++) {
            final Built arg = this.build(op.args().get(i), null, variableSorts, problems);
            args.add(arg.term());
            argumentSorts[i] = arg.sort();
        }
        final LCTRSSort[] instance = LctrsResolver.instantiate(op.candidates(), argumentSorts, expected);
        if (instance == null && !Arrays.asList(argumentSorts).contains(null)) {
            problems.add(new Problem(op.source(), "The theory symbol " + op.smtName()
                + " cannot be applied to arguments of the sorts " + Arrays.toString(argumentSorts) + " in "
                + op.source() + "."));
        }
        final LCTRSSort sort = instance == null ? null : instance[arity];
        if (!problems.isEmpty()) {
            return new Built(null, sort);
        }
        for (final LCTRSTheoryOp candidate : op.candidates()) {
            if (candidate.declaration().argumentSorts().equals(Arrays.asList(argumentSorts))) {
                if (candidate.index() != null) {
                    this.declarations.registerIndexedOp(candidate);
                }
                return new Built(TRSTerm.createFunctionApplication(candidate.symbol(), args), sort);
            }
        }
        throw new IllegalStateException("The theory symbol of " + op.source() + " is not well-sorted.");
    }

}

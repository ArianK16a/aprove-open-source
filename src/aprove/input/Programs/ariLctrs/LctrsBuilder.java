package aprove.input.Programs.ariLctrs;

import java.util.*;

import aprove.input.Utility.*;
import aprove.verification.dpframework.BasicStructures.*;
import aprove.verification.dpframework.LCTRSProblem.*;
import aprove.verification.oldframework.BasicStructures.*;
import immutables.*;

/**
 * Builds an {@link LCTRSProblem} from the declarations of an LCTRS in the ARI format. The parser calls the
 * methods of this class in the order of the input, so that an identifier in a term can be resolved by the
 * declarations before it. All problems are collected as {@link ParseError}s.
 *
 * <p>Besides resolving identifiers, this removes the syntactic sugar of SMT-LIB (variadic uses of
 * associative, chainable and pairwise symbols), infers the sorts of the variables and checks that
 * everything is well-sorted. Quantifiers are not supported yet.</p>
 *
 * <p>While a rule or definition is read, a theory symbol is a function symbol with its name in SMT-LIB,
 * which may stand for several instances (<code>=</code> on Bool or on Int). Once the sorts are inferred,
 * {@link #resolve} replaces it by the function symbol of its {@link LCTRSTheoryOp}. A literal is replaced
 * by its {@link LCTRSValue} as soon as it is read, e.g. <code>1.50</code> by <code>1.5</code> and, in the
 * theory Reals, <code>1</code> by <code>1.0</code>.</p>
 *
 * <p>A definition <code>(define-fun f (parameters) sort body)</code> is a macro: its applications are
 * replaced by its body. This is only done in guards, whose variables are instantiated by values, so
 * replacing a symbol by its body does not change the rewrite relation. In a rule, a defined symbol would be
 * a calculation symbol that is only evaluated once its arguments are values, so applications outside of
 * guards are rejected.</p>
 */
public class LctrsBuilder {

    /** Theory symbols that may be applied to more than two arguments, associating to the left. */
    private static final Set<String> LEFT_ASSOCIATIVE =
        Set.of("and", "or", "xor", "-", "+", "*", "div", "/");

    /** Theory symbols where more than two arguments stand for the conjunction over neighbouring arguments. */
    private static final Set<String> CHAINABLE = Set.of("=", "<=", "<", ">=", ">");

    /** The reserved words of SMT-LIB 2.6 that cannot be used as names (besides values and theory symbols). */
    private static final Set<String> RESERVED = Set.of("as", "let", "forall", "exists", "match", "!", "_");

    private static final int MAX_THEORY_ARITY = 3;

    /** The maximal number of symbols of a term with the definitions replaced by their bodies. */
    private static final int MAX_EXPANDED_SIZE = 100_000;

    /** The literals of numbers in SMT-LIB, extended by a sign as in the ARI format. */
    private static final java.util.regex.Pattern NUMBER_LITERAL =
        java.util.regex.Pattern.compile("-?[0-9]+(\\.[0-9]+)?");

    /** A numeral of SMT-LIB has no leading zero. */
    private static final java.util.regex.Pattern LEADING_ZERO = java.util.regex.Pattern.compile("-?0[0-9].*");

    /** The ARI format has no negative zero. */
    private static final java.util.regex.Pattern NEGATIVE_ZERO = java.util.regex.Pattern.compile("-0(\\.0+)?");

    /** The simple symbols of SMT-LIB. */
    private static final java.util.regex.Pattern SIMPLE_SYMBOL =
        java.util.regex.Pattern.compile("[A-Za-z0-9~!@$%^&*_+=<>.?/#'-]+");

    private final List<ParseError> errors = new ArrayList<>();

    /** Set if the theories are not usable. Then the other errors are just consequences and not reported. */
    private ParseError theoryError;

    /** The signature of the declarations so far. */
    private LCTRSSignature signature = new LCTRSSignature(LCTRSTheories.of(List.of()));

    /** The arities of the term symbols and the defined symbols by their names. */
    private final Map<String, Integer> arities = new LinkedHashMap<>();

    /** The definitions by their symbols, whose bodies use no other definitions. */
    private final Map<FunctionSymbol, Definition> definitions = new LinkedHashMap<>();

    private final List<LCTRSRule> rules = new ArrayList<>();

    private FunctionSymbol entrypoint;

    /** Set after the first declaration that is no theory, since the theories come first. */
    private boolean theoriesDone;

    public List<ParseError> getErrors() {
        return this.theoryError == null ? this.errors : List.of(this.theoryError);
    }

    /**
     * @return the LCTRS or null if there are errors
     */
    public LCTRSProblem build() {
        if (this.signature.theories().isEmpty()) {
            this.theoryError(1, "At least one theory must be declared.");
        }
        return this.getErrors().isEmpty()
            ? new LCTRSProblem(this.signature, this.rules, this.entrypoint, LCTRSProblem.Strategy.FULL)
            : null;
    }

    private void error(final int line, final String message) {
        final ParseError pe = new ParseError(ParseError.ERROR);
        pe.setLine(line);
        pe.setMessage(message);
        this.errors.add(pe);
    }

    private void theoryError(final int line, final String message) {
        if (this.theoryError == null) {
            this.error(line, message);
            this.theoryError = this.errors.get(this.errors.size() - 1);
        }
    }

    // ---------------------------------------------------------------------------------------------------
    // declarations
    // ---------------------------------------------------------------------------------------------------

    /**
     * @param standard the version of SMT-LIB, which is ignored: the theories are those of SMT-LIB 2.6
     */
    public void format(final String name, final String standard, final int line) {
        if (!name.equals("LCTRS")) {
            this.error(line, "Expected the format LCTRS but found " + name + ".");
        }
    }

    public void theory(final String name, final int line) {
        final LCTRSTheory theory = LCTRSTheory.fromName(name);
        final Set<LCTRSTheory> theories = this.signature.theories().getDeclared();
        if (this.theoriesDone) {
            this.error(line, "The theories must be declared before all other declarations.");
        } else if (theory == null) {
            this.theoryError(line, "The theory " + name + " is not supported.");
        } else if (theories.contains(theory)) {
            this.error(line, "The theory " + name + " is declared twice.");
        } else if (theory == LCTRSTheory.INTS && theories.contains(LCTRSTheory.REALS)
            || theory == LCTRSTheory.REALS && theories.contains(LCTRSTheory.INTS))
        {
            // in SMT-LIB, a numeral would be both an integer and a real number
            this.error(line, "The theories Ints and Reals cannot be combined, use Reals_Ints instead.");
        } else {
            // the theories come first, so there are no other declarations yet
            final List<LCTRSTheory> declared = new ArrayList<>(theories);
            declared.add(theory);
            this.signature = new LCTRSSignature(LCTRSTheories.of(declared));
        }
    }

    public void declareSort(final String name, final int line) {
        this.theoriesDone = true;
        if (LCTRSSort.isTheorySortName(name)) {
            this.error(line, "The theory sort " + name + " cannot be declared.");
        } else if (this.signature.sorts().contains(LCTRSSort.uninterpreted(name))) {
            this.error(line, "The sort " + name + " is declared twice.");
        } else {
            final Set<LCTRSSort> declared = new LinkedHashSet<>(this.signature.sorts());
            declared.add(LCTRSSort.uninterpreted(name));
            this.signature = new LCTRSSignature(this.signature.theories(), declared, this.signature.functions());
        }
    }

    /**
     * @param names the name of the sort or, for an indexed sort like <code>(_ BitVec 32)</code>, its parts
     * @return the sort or null (with an error) if it does not exist
     */
    public LCTRSSort sort(final List<String> names, final int line) {
        final String name = String.join(" ", names);
        // no theory with indexed sorts is supported
        final LCTRSSort sort =
            LCTRSSort.isTheorySortName(name) ? LCTRSSort.theorySort(name) : LCTRSSort.uninterpreted(name);
        if (names.size() != 1 || !this.signature.hasSort(sort)) {
            this.error(line, "The sort " + name + " is neither declared nor a theory sort.");
            return null;
        }
        return sort;
    }

    /**
     * Adds a variable with its sort to the variables that are declared together (parameters or
     * <code>:var</code>).
     */
    public void variable(
        final Map<String, LCTRSSort> variables,
        final String name,
        final LCTRSSort sort,
        final int line)
    {
        if (this.arities.containsKey(name) || this.isTheoryName(name)) {
            this.error(line, "The variable " + name + " has the name of a function symbol or value.");
        } else if (variables.containsKey(name)) {
            this.error(line, "The variable " + name + " is declared twice.");
        } else if (sort != null) {
            variables.put(name, sort);
        }
    }

    /**
     * A declaration <code>(fun name sorts)</code> where the last sort is the sort of the result.
     */
    public void function(final String name, final List<LCTRSSort> sorts, final int line) {
        this.theoriesDone = true;
        if (this.checkNewSymbol(name, line) && !sorts.contains(null)) {
            final int arity = sorts.size() - 1;
            this.arities.put(name, arity);
            final Map<FunctionSymbol, LCTRSSortDeclaration> functions = new LinkedHashMap<>(this.signature.functions());
            functions.put(
                FunctionSymbol.create(name, arity),
                new LCTRSSortDeclaration(sorts.subList(0, arity), sorts.get(arity)));
            this.signature = new LCTRSSignature(this.signature.theories(), this.signature.sorts(), functions);
        }
    }

    /**
     * A definition <code>(define-fun name (parameters) resultSort body)</code>, see the class comment.
     */
    public void define(
        final String name,
        final Map<String, LCTRSSort> parameters,
        final LCTRSSort resultSort,
        final TRSTerm body,
        final int line)
    {
        this.theoriesDone = true;
        if (!this.checkNewSymbol(name, line) || resultSort == null || body == null) {
            return;
        }
        final Map<TRSVariable, LCTRSSort> variableSorts = LctrsBuilder.toVariables(parameters);
        final List<String> problems = new ArrayList<>();
        if (!variableSorts.keySet().containsAll(body.getVariables())) {
            problems.add("Its body contains unknown identifiers.");
        }
        if (!Collections.disjoint(body.getFunctionSymbols(), this.signature.functions().keySet())) {
            problems.add("Its body must be a logical term, but it contains a declared function symbol.");
        }
        final List<LCTRSSort> sorts = new ArrayList<>(parameters.values());
        sorts.add(resultSort);
        if (!sorts.stream().allMatch(LCTRSSort::isTheorySort)) {
            problems.add("Its parameters and its result must have theory sorts.");
        }
        if (problems.isEmpty()) {
            this.sortOf(body, resultSort, variableSorts, problems);
        }
        final TRSTerm expanded = problems.isEmpty() ? this.expand(this.resolve(body, variableSorts), problems) : null;
        for (final String problem : problems) {
            this.error(line, "In the definition of " + name + ": " + problem);
        }
        if (problems.isEmpty()) {
            this.arities.put(name, parameters.size());
            this.definitions.put(
                FunctionSymbol.create(name, parameters.size()),
                new Definition(
                    new ArrayList<>(variableSorts.keySet()),
                    new LCTRSSortDeclaration(sorts.subList(0, parameters.size()), resultSort),
                    expanded));
        }
    }

    public void entrypoint(final String name, final int line) {
        this.theoriesDone = true;
        final Integer arity = this.arities.get(name);
        final FunctionSymbol f = arity == null ? null : FunctionSymbol.create(name, arity);
        if (this.entrypoint != null) {
            this.error(line, "There is more than one entrypoint.");
        } else if (f == null || !this.signature.isTermSymbol(f)) {
            this.error(line, "The entrypoint " + name + " is not declared as function symbol.");
        } else {
            this.entrypoint = f;
        }
    }

    /**
     * @return true iff the name is used by the theories: as literal, as theory symbol, as the name of an
     * instance of a theory symbol (like <code>=@Int</code>) or as reserved word
     */
    private boolean isTheoryName(final String name) {
        if (LctrsBuilder.RESERVED.contains(name) || LCTRSValue.parse(name) != null
            || LctrsBuilder.NUMBER_LITERAL.matcher(name).matches())
        {
            return true;
        }
        for (int arity = 1; arity <= LctrsBuilder.MAX_THEORY_ARITY; arity++) {
            final LCTRSTheoryOp op = LCTRSTheoryOp.fromSymbolName(name, arity);
            if (!this.signature.theories().getOps(name, arity).isEmpty()
                || op != null && this.signature.theories().admits(op))
            {
                return true;
            }
        }
        return false;
    }

    /**
     * A quoted symbol <code>|name|</code> is the same as the simple symbol name. Other quoted symbols are
     * not supported, in particular quoted literals like <code>|1|</code> since they would be read as values.
     * <code>|true|</code> and <code>|false|</code> are allowed, as <code>true</code> and <code>false</code>
     * are symbols in SMT-LIB.
     *
     * @param quoted the symbol with the bars
     * @return the name of the symbol
     */
    public String quoted(final String quoted, final int line) {
        final String name = quoted.substring(1, quoted.length() - 1);
        if (!LctrsBuilder.SIMPLE_SYMBOL.matcher(name).matches() || LctrsBuilder.NUMBER_LITERAL.matcher(name).matches()
            || !name.equals("true") && !name.equals("false") && LCTRSValue.parse(name) != null)
        {
            this.error(line, "The quoted symbol " + quoted + " is not supported since it is no simple symbol.");
        }
        return name;
    }

    private boolean checkNewSymbol(final String name, final int line) {
        if (this.isTheoryName(name)) {
            this.error(line, "The name " + name + " is a value, a theory symbol or a reserved word.");
        } else if (this.arities.containsKey(name)) {
            this.error(line, "The symbol " + name + " is declared twice.");
        } else {
            return true;
        }
        return false;
    }

    private static Map<TRSVariable, LCTRSSort> toVariables(final Map<String, LCTRSSort> sorts) {
        final Map<TRSVariable, LCTRSSort> res = new LinkedHashMap<>();
        sorts.forEach((name, sort) -> res.put(TRSTerm.createVariable(name), sort));
        return res;
    }

    // ---------------------------------------------------------------------------------------------------
    // terms and rules
    // ---------------------------------------------------------------------------------------------------

    /**
     * Resolves an identifier (without arguments) or an application. An identifier that is neither declared
     * nor a value is a variable. Variadic uses of theory symbols are replaced by their meaning.
     *
     * @return the term or null (with an error, or since an argument is null) if there is none
     */
    public TRSTerm term(final String head, final List<TRSTerm> args, final int line) {
        if (args.contains(null)) {
            return null;
        }
        final int arity = args.size();
        final FunctionSymbol f = FunctionSymbol.create(head, arity);
        if (this.arities.containsKey(head)) {
            if (this.arities.get(head) != arity) {
                this.error(line, "The symbol " + head + " is applied to " + arity + " instead of "
                    + this.arities.get(head) + " arguments.");
                return null;
            }
            return TRSTerm.createFunctionApplication(f, args);
        }
        if (arity == 0 && (head.equals("true") || head.equals("false"))) {
            return LCTRSSignature.boolValue(head.equals("true"));
        }
        if (arity == 0 && LctrsBuilder.NUMBER_LITERAL.matcher(head).matches()) {
            return this.number(head, line);
        }
        if (arity > 0 && this.signature.instantiate(head, new LCTRSSort[arity], null) != null) {
            return TRSTerm.createFunctionApplication(f, args);
        }
        if (arity == 0 && !this.isTheoryName(head)) {
            return TRSTerm.createVariable(head);
        }
        // syntactic sugar: more than two arguments for a binary theory symbol
        final boolean binary = arity > 2 && this.signature.instantiate(head, new LCTRSSort[2], null) != null;
        TRSTerm res = null;
        if (binary && LctrsBuilder.LEFT_ASSOCIATIVE.contains(head)) {
            res = args.get(0);
            for (int i = 1; i < arity; i++) {
                res = LctrsBuilder.apply(head, res, args.get(i));
            }
        } else if (binary && head.equals("=>")) {
            res = args.get(arity - 1);
            for (int i = arity - 2; i >= 0; i--) {
                res = LctrsBuilder.apply(head, args.get(i), res);
            }
        } else if (binary && (LctrsBuilder.CHAINABLE.contains(head) || head.equals("distinct"))) {
            // chainable: neighbouring arguments, distinct: all pairs
            for (int i = 0; i < arity - 1; i++) {
                for (int j = i + 1; j < (head.equals("distinct") ? arity : i + 2); j++) {
                    final TRSTerm atom = LctrsBuilder.apply(head, args.get(i), args.get(j));
                    res = res == null ? atom : LctrsBuilder.apply("and", res, atom);
                }
            }
        } else {
            this.error(line, "Unknown function symbol " + head + " with " + arity
                + " arguments (a variable or value cannot be applied).");
        }
        return res;
    }

    /**
     * @return the value that the literal of a number denotes in the declared theories, in canonical form,
     * or null (with an error) if it denotes none
     */
    private TRSTerm number(final String literal, final int line) {
        if (LctrsBuilder.LEADING_ZERO.matcher(literal).matches()) {
            this.error(line, "The literal " + literal + " is invalid since it has a leading zero.");
            return null;
        }
        if (LctrsBuilder.NEGATIVE_ZERO.matcher(literal).matches()) {
            this.error(line, "The literal " + literal + " is invalid since zero has no sign.");
            return null;
        }
        // in the theory Reals, an integer literal denotes a real number
        final LCTRSValue value = this.signature.theories().parseNumber(literal);
        if (value == null) {
            this.error(line, "The literal " + literal + " is no value of the declared theories.");
            return null;
        }
        return LCTRSSignature.term(value);
    }

    private static TRSTerm apply(final String name, final TRSTerm left, final TRSTerm right) {
        return TRSTerm.createFunctionApplication(FunctionSymbol.create(name, 2), left, right);
    }

    public TRSTerm quantifier(final String quantifier, final int line) {
        this.error(line, "Quantifiers are not supported yet (" + quantifier + ").");
        return null;
    }

    /**
     * A rule <code>(rule left right :guard guard :var (variables))</code>.
     *
     * @param guard {@link LCTRSRule#TRUE} if the rule has no guard
     * @param variables the declared sorts of variables or null if there is no <code>:var</code>
     */
    public void rule(
        final TRSTerm left,
        final TRSTerm right,
        final TRSTerm guard,
        final Map<String, LCTRSSort> variables,
        final int line)
    {
        this.theoriesDone = true;
        if (left == null || right == null || guard == null) {
            return;
        }
        final List<String> problems = new ArrayList<>();
        if (left.isVariable() || !this.signature.isTermSymbol(((TRSFunctionApplication) left).getRootSymbol())) {
            problems.add("The left-hand side must have a declared function symbol at its root.");
        }
        if (!Collections.disjoint(guard.getFunctionSymbols(), this.signature.functions().keySet())) {
            problems.add("The guard must be a logical term, but it contains a declared function symbol.");
        }
        final Set<FunctionSymbol> sides = new LinkedHashSet<>(left.getFunctionSymbols());
        sides.addAll(right.getFunctionSymbols());
        for (final FunctionSymbol f : sides) {
            if (this.definitions.containsKey(f)) {
                problems.add("The defined symbol " + f.getName() + " can only be used in guards.");
            }
        }
        final Map<TRSVariable, LCTRSSort> variableSorts =
            variables == null ? new LinkedHashMap<>() : LctrsBuilder.toVariables(variables);
        if (problems.isEmpty()) {
            // infer sorts of variables until nothing changes, then report what is wrong
            int known;
            do {
                known = variableSorts.size();
                this.sortRule(left, right, guard, variableSorts, null);
            } while (variableSorts.size() > known);
            this.sortRule(left, right, guard, variableSorts, problems);
        }
        if (problems.isEmpty()) {
            // a logical variable is instantiated by a value, but there are no values of an uninterpreted sort
            final Set<TRSVariable> logical = new LinkedHashSet<>(right.getVariables());
            logical.removeAll(left.getVariables());
            logical.addAll(guard.getVariables());
            for (final TRSVariable variable : logical) {
                if (!variableSorts.get(variable).isTheorySort()) {
                    problems.add("The variable " + variable.getName() + " has the sort "
                        + variableSorts.get(variable) + ", but it occurs in the guard or only on the right-hand "
                        + "side, so it must have a theory sort.");
                }
            }
        }
        final TRSTerm expandedGuard =
            problems.isEmpty() ? this.expand(this.resolve(guard, variableSorts), problems) : null;
        for (final String problem : new LinkedHashSet<>(problems)) {
            this.error(line, problem);
        }
        if (problems.isEmpty()) {
            this.rules.add(
                new LCTRSRule(
                    (TRSFunctionApplication) this.resolve(left, variableSorts),
                    this.resolve(right, variableSorts),
                    expandedGuard,
                    variableSorts));
        }
    }

    /**
     * Both sides of a rule have the same sort, and the guard has the sort Bool.
     */
    private void sortRule(
        final TRSTerm left,
        final TRSTerm right,
        final TRSTerm guard,
        final Map<TRSVariable, LCTRSSort> variableSorts,
        final Collection<String> problems)
    {
        final LCTRSSort leftSort = this.sortOf(left, null, variableSorts, problems);
        final LCTRSSort rightSort = this.sortOf(right, leftSort, variableSorts, problems);
        if (leftSort == null && rightSort != null) {
            this.sortOf(left, rightSort, variableSorts, problems);
        }
        this.sortOf(guard, LCTRSSort.BOOL, variableSorts, problems);
    }

    /**
     * A definition whose body uses no other definitions.
     */
    private record Definition(List<TRSVariable> parameters, LCTRSSortDeclaration declaration, TRSTerm body) {
    }

    /**
     * Replaces the applications of definitions in a resolved term by their bodies.
     *
     * @return the term or null (with a problem) if it gets too large
     */
    private TRSTerm expand(final TRSTerm term, final Collection<String> problems) {
        final TRSTerm res = this.expand(term);
        if (LctrsBuilder.exceeds(res, new int[] {LctrsBuilder.MAX_EXPANDED_SIZE})) {
            problems.add("With the definitions replaced by their bodies, the term has more than "
                + LctrsBuilder.MAX_EXPANDED_SIZE + " symbols.");
            return null;
        }
        return res;
    }

    private TRSTerm expand(final TRSTerm term) {
        if (term.isVariable()) {
            return term;
        }
        final TRSFunctionApplication app = (TRSFunctionApplication) term;
        final List<TRSTerm> args = new ArrayList<>();
        for (final TRSTerm arg : app.getArguments()) {
            args.add(this.expand(arg));
        }
        final Definition definition = this.definitions.get(app.getRootSymbol());
        if (definition == null) {
            return TRSTerm.createFunctionApplication(app.getRootSymbol(), args);
        }
        // the body uses no definitions, so it is replaced only once
        final Map<TRSVariable, TRSTerm> substitution = new LinkedHashMap<>();
        for (int i = 0; i < args.size(); i++) {
            substitution.put(definition.parameters().get(i), args.get(i));
        }
        return definition.body().applySubstitution(TRSSubstitution.create(ImmutableCreator.create(substitution)));
    }

    /**
     * @param budget the number of symbols that may still be counted; the arguments of the term may be shared,
     * so the counting stops when the budget is used up
     * @return true iff the term has more symbols than the budget
     */
    private static boolean exceeds(final TRSTerm term, final int[] budget) {
        if (--budget[0] < 0) {
            return true;
        }
        if (!term.isVariable()) {
            for (final TRSTerm arg : ((TRSFunctionApplication) term).getArguments()) {
                if (LctrsBuilder.exceeds(arg, budget)) {
                    return true;
                }
            }
        }
        return false;
    }

    // ---------------------------------------------------------------------------------------------------
    // sorts
    // ---------------------------------------------------------------------------------------------------

    /**
     * Replaces the theory symbols of a well-sorted term by the function symbols of their instances.
     */
    private TRSTerm resolve(final TRSTerm term, final Map<TRSVariable, LCTRSSort> variableSorts) {
        if (term.isVariable()) {
            return term;
        }
        final TRSFunctionApplication app = (TRSFunctionApplication) term;
        final FunctionSymbol f = app.getRootSymbol();
        final int arity = f.getArity();
        final List<TRSTerm> args = new ArrayList<>();
        final LCTRSSort[] argumentSorts = new LCTRSSort[arity];
        for (int i = 0; i < arity; i++) {
            args.add(this.resolve(app.getArgument(i), variableSorts));
            final TRSTerm arg = args.get(i);
            final Definition definition =
                arg.isVariable() ? null : this.definitions.get(((TRSFunctionApplication) arg).getRootSymbol());
            argumentSorts[i] =
                definition == null ? this.signature.sortOf(arg, variableSorts) : definition.declaration().resultSort();
        }
        if (this.arities.containsKey(f.getName()) || this.signature.isValue(f)) {
            return TRSTerm.createFunctionApplication(f, args);
        }
        final LCTRSTheoryOp op = this.signature.getTheoryOp(f.getName(), argumentSorts);
        if (op == null) {
            throw new IllegalStateException("The theory symbol of " + term + " is not well-sorted.");
        }
        return this.signature.apply(op, args.toArray(new TRSTerm[0]));
    }

    /**
     * Computes the sort of a term and infers sorts of variables on the way: a variable without sort gets
     * the sort that its context expects.
     *
     * @param expected the sort that the context of the term expects or null if it does not expect one
     * @param variableSorts the known sorts of the variables, inferred sorts are added
     * @param errors collects what makes the term ill-sorted, or null to only infer sorts. Variables whose
     * sort is unknown are only reported, i.e. this should be used once nothing is inferred anymore.
     * @return the sort of the term or null if it is not known (yet)
     */
    private LCTRSSort sortOf(
        final TRSTerm term,
        final LCTRSSort expected,
        final Map<TRSVariable, LCTRSSort> variableSorts,
        final Collection<String> errors)
    {
        final LCTRSSort sort = this.computeSort(term, expected, variableSorts, errors);
        if (errors != null && sort != null && expected != null && !sort.equals(expected)) {
            errors.add(this.show(term) + " has the sort " + sort + ", but " + expected + " is expected.");
        }
        return sort;
    }

    private LCTRSSort computeSort(
        final TRSTerm term,
        final LCTRSSort expected,
        final Map<TRSVariable, LCTRSSort> variableSorts,
        final Collection<String> errors)
    {
        if (term.isVariable()) {
            final TRSVariable variable = (TRSVariable) term;
            if (!variableSorts.containsKey(variable) && expected != null) {
                variableSorts.put(variable, expected);
            } else if (!variableSorts.containsKey(variable) && errors != null) {
                errors.add("The sort of the variable " + variable.getName() + " cannot be inferred, declare it.");
            }
            return variableSorts.get(variable);
        }
        final TRSFunctionApplication app = (TRSFunctionApplication) term;
        final FunctionSymbol f = app.getRootSymbol();
        final List<TRSTerm> args = app.getArguments();
        // term symbols, defined symbols and values have fixed sorts
        final Definition definition = this.definitions.get(f);
        final LCTRSSortDeclaration declaration =
            definition == null ? this.signature.getDeclaration(f) : definition.declaration();
        if (declaration != null) {
            for (int i = 0; i < args.size(); i++) {
                this.sortOf(args.get(i), declaration.argumentSorts().get(i), variableSorts, errors);
            }
            return declaration.resultSort();
        }
        // a theory symbol: its instance depends on the sorts of the arguments
        final LCTRSSort[] argumentSorts = new LCTRSSort[args.size()];
        for (int i = 0; i < args.size(); i++) {
            argumentSorts[i] = this.sortOf(args.get(i), null, variableSorts, errors);
        }
        LCTRSSort[] instance = this.signature.instantiate(f.getName(), argumentSorts, expected);
        if (instance == null) {
            instance = this.signature.instantiate(f.getName(), argumentSorts, null);
        }
        if (instance == null) {
            if (errors != null && !Arrays.asList(argumentSorts).contains(null)) {
                errors.add(
                    "The theory symbol " + f.getName() + " cannot be applied to arguments of the sorts "
                        + Arrays.toString(argumentSorts) + " in " + this.show(term) + ".");
            }
            return null;
        }
        if (errors == null) {
            // the instance may tell the sorts of arguments that were not known
            for (int i = 0; i < args.size(); i++) {
                if (argumentSorts[i] == null && instance[i] != null) {
                    this.sortOf(args.get(i), instance[i], variableSorts, null);
                }
            }
        }
        return instance[args.size()];
    }

    private String show(final TRSTerm term) {
        return LCTRSRule.exportTerm(term, new aprove.prooftree.Export.Utility.PLAIN_Util(), this.signature);
    }

}

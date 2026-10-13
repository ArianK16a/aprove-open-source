package aprove.input.Programs.ariLctrs;

import java.util.*;
import java.util.regex.*;

import aprove.input.Utility.*;
import aprove.verification.dpframework.BasicStructures.*;
import aprove.verification.dpframework.LCTRSProblem.*;
import aprove.verification.oldframework.BasicStructures.*;

/**
 * Builds an {@link LCTRSProblem} from the declarations of an LCTRS in the ARI format. The parser calls the
 * methods of this class in the order of the input, with the terms as they are written ({@link RawTerm}).
 * This class keeps the declarations in mutable tables, so that {@link LctrsResolver} can resolve the
 * identifiers of a term by the declarations before it, and builds the signature once at the end. All
 * problems are collected as {@link ParseError}s.
 *
 * <p><b>The supported input language.</b> AProVE implements the SMT-LIB 2.6 subset of the ARI format for
 * LCTRSs (https://project-coco.uibk.ac.at/ARI/lctrs.php):</p>
 * <ul>
 * <li>The standard <code>:smtlib 2.6</code> may be omitted; then it is assumed. Other standards are
 * unsupported. (The ARI database requires the declaration, which is stricter than the format.)</li>
 * <li>The theories Core, Ints, Reals and Reals_Ints are supported, FixedSizeBitVectors is not.</li>
 * <li>Theory symbols with the left-associative, right-associative, chainable or pairwise property may be
 * variadic in guards and in the bodies of definitions, as in SMT-LIB. In the sides of rules, the format
 * does not allow variadic symbols.</li>
 * <li>Definitions (<code>define-fun</code>) are expanded. They are only supported in guards and other
 * definitions, not in the sides of rules (where expanding them would not be termination-equivalent: a
 * definition that ignores an argument would erase it).</li>
 * <li>Quantifiers and indexed sorts like <code>(_ BitVec 8)</code> are unsupported.</li>
 * <li>The declarations must come in the order of the format: theories, definitions, sorts, function
 * symbols, the entrypoint (see below), rules. Terms may be nested at most {@link RawTerm#MAX_NESTING_DEPTH}
 * deep, and an expanded term may have at most 100000 symbols.</li>
 * <li>Extension: <code>(entrypoint f)</code>, as in the integer transition systems of the TPDB, restricts
 * the start terms to those with the term symbol f at the root.</li>
 * <li>Extensions of the profile of the ARI database, which are valid in SMT-LIB and harmless: a definition
 * may have no parameters, a theory may be declared that another declared theory includes (like Ints with
 * Reals_Ints), and indexed theory symbols like <code>(_ divisible 2)</code> may be used in guards
 * directly, not only in definitions.</li>
 * </ul>
 * <p>Messages of constructs that are valid in the ARI format but not supported start with
 * <code>Unsupported:</code>; the other messages report inputs that violate the format.</p>
 */
public class LctrsBuilder {

    /** The only SMT-LIB standard that is supported. */
    private static final String STANDARD = "2.6";

    /** The theories of SMT-LIB 2.6 that the ARI format admits, but AProVE does not support. */
    private static final Set<String> UNSUPPORTED_THEORIES = Set.of("FixedSizeBitVectors");

    /** The simple symbols of SMT-LIB. */
    private static final Pattern SIMPLE_SYMBOL = Pattern.compile("[A-Za-z0-9~!@$%^&*_+=<>.?/#'-]+");

    private final LctrsDeclarations declarations = new LctrsDeclarations();

    private final LctrsResolver resolver = new LctrsResolver(this.declarations);

    /** Set if the theories are not usable. Then the other errors are just consequences and not reported. */
    private ParseError theoryError;

    private final List<LCTRSTheory> declaredTheories = new ArrayList<>();

    private final List<LCTRSRule> rules = new ArrayList<>();

    private FunctionSymbol entrypoint;

    /**
     * The kinds of declarations in the order in which the ARI format admits them. Each kind may occur
     * several times in a row (the entrypoint at most once).
     */
    private enum Phase {

        THEORY("theory"),
        DEFINITION("define-fun"),
        SORT("sort"),
        FUNCTION("fun"),
        ENTRYPOINT("entrypoint"),
        RULE("rule");

        private final String keyword;

        private Phase(final String keyword) {
            this.keyword = keyword;
        }

    }

    /** The kind of the latest declaration. */
    private Phase phase = Phase.THEORY;

    public List<ParseError> getErrors() {
        return this.theoryError == null ? this.declarations.errors() : List.of(this.theoryError);
    }

    /**
     * @return the LCTRS or null if there are errors
     */
    public LCTRSProblem build() {
        if (this.declaredTheories.isEmpty()) {
            this.theoryError(1, "At least one theory must be declared.");
        }
        if (!this.getErrors().isEmpty()) {
            return null;
        }
        return new LCTRSProblem(this.declarations.signature(), this.rules, this.entrypoint, LCTRSProblem.Strategy.FULL);
    }

    private void error(final int line, final String message) {
        this.declarations.error(line, -1, message);
    }

    private void theoryError(final int line, final String message) {
        if (this.theoryError == null) {
            this.theoryError = this.declarations.error(line, -1, message);
        }
    }

    // ---------------------------------------------------------------------------------------------------
    // declarations
    // ---------------------------------------------------------------------------------------------------

    /**
     * @param standard the version of SMT-LIB, or null if it is not given (then 2.6 is assumed)
     */
    public void format(final String name, final String standard, final int line) {
        if (!name.equals("LCTRS")) {
            this.error(line, "Expected the format LCTRS but found " + name + ".");
        } else if (standard != null && !standard.equals(LctrsBuilder.STANDARD)) {
            // the theories and their symbols are those of SMT-LIB 2.6
            this.theoryError(line, "Unsupported: the SMT-LIB standard " + standard + "; only "
                + LctrsBuilder.STANDARD + " is supported.");
        }
    }

    public void theory(final String name, final int line) {
        final LCTRSTheory theory = LCTRSTheory.fromName(name);
        if (!this.enter(Phase.THEORY, line)) {
            return;
        }
        if (theory == null && LctrsBuilder.UNSUPPORTED_THEORIES.contains(name)) {
            this.theoryError(line, "Unsupported: the theory " + name + ".");
        } else if (theory == null) {
            this.theoryError(line, "The theory " + name + " does not exist in SMT-LIB " + LctrsBuilder.STANDARD + ".");
        } else if (this.declaredTheories.contains(theory)) {
            this.error(line, "The theory " + name + " is declared twice.");
        } else if (theory == LCTRSTheory.INTS && this.declaredTheories.contains(LCTRSTheory.REALS)
            || theory == LCTRSTheory.REALS && this.declaredTheories.contains(LCTRSTheory.INTS))
        {
            // in SMT-LIB, a numeral would be both an integer and a real number
            this.error(line, "The theories Ints and Reals cannot be combined, use Reals_Ints instead.");
        } else {
            this.declaredTheories.add(theory);
            this.declarations.setTheories(LCTRSBackgroundTheory.of(this.declaredTheories));
        }
    }

    /**
     * Starts a declaration of the given kind.
     *
     * @return false (with an error) if a declaration of a later kind came before, then the declaration is
     * skipped
     */
    private boolean enter(final Phase kind, final int line) {
        if (kind.compareTo(this.phase) < 0) {
            this.error(line, "The declarations must come in the order theory, define-fun, sort, fun, entrypoint, "
                + "rule, but this " + kind.keyword + " comes after a " + this.phase.keyword + ".");
            return false;
        }
        this.phase = kind;
        return true;
    }

    public void declareSort(final String name, final int line) {
        if (!this.enter(Phase.SORT, line)) {
            return;
        }
        if (LCTRSSort.isTheorySortName(name)) {
            this.error(line, "The theory sort " + name + " cannot be declared.");
        } else if (!this.declarations.addSort(LCTRSSort.uninterpreted(name))) {
            this.error(line, "The sort " + name + " is declared twice.");
        }
    }

    /**
     * @param names the name of the sort or, for an indexed sort like <code>(_ BitVec 32)</code>, its parts
     * @param indexed whether the sort is written as an indexed sort <code>(_ ...)</code>
     * @return the sort or null (with an error) if it does not exist
     */
    public LCTRSSort sort(final List<String> names, final boolean indexed, final int line) {
        final String name = String.join(" ", names);
        if (indexed) {
            // no theory with indexed sorts is supported
            this.error(line, "Unsupported: the indexed sort (_ " + name + ").");
            return null;
        }
        final LCTRSSort sort =
            LCTRSSort.isTheorySortName(name) ? LCTRSSort.theorySort(name) : LCTRSSort.uninterpreted(name);
        if (!this.declarations.hasSort(sort)) {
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
        final Map<TRSVariable, LCTRSSort> variables,
        final String name,
        final LCTRSSort sort,
        final int line)
    {
        if (this.declarations.arity(name) != null || this.declarations.isTheoryName(name)) {
            this.error(line, "The variable " + name + " has the name of a function symbol or value.");
        } else if (variables.containsKey(TRSTerm.createVariable(name))) {
            this.error(line, "The variable " + name + " is declared twice.");
        } else if (sort != null) {
            variables.put(TRSTerm.createVariable(name), sort);
        }
    }

    /**
     * A declaration <code>(fun name sorts)</code> where the last sort is the sort of the result.
     */
    public void function(final String name, final List<LCTRSSort> sorts, final int line) {
        if (this.enter(Phase.FUNCTION, line) && this.checkNewSymbol(name, line) && !sorts.contains(null)) {
            final int arity = sorts.size() - 1;
            this.declarations.addFunction(name, new LCTRSSortDeclaration(sorts.subList(0, arity), sorts.get(arity)));
        }
    }

    /**
     * A definition <code>(define-fun name (parameters) resultSort body)</code>, see the class comment.
     *
     * @param body the body, or null if it is not supported (with an error)
     */
    public void define(
        final String name,
        final Map<TRSVariable, LCTRSSort> parameters,
        final LCTRSSort resultSort,
        final RawTerm body,
        final int line)
    {
        if (!this.enter(Phase.DEFINITION, line) || !this.checkNewSymbol(name, line) || resultSort == null
            || body == null)
        {
            return;
        }
        final LctrsDeclarations.Definition definition =
            this.resolver.definition(name, parameters, resultSort, body, line);
        if (definition != null) {
            this.declarations.addDefinition(name, definition);
        }
    }

    public void entrypoint(final String name, final int line) {
        if (!this.enter(Phase.ENTRYPOINT, line)) {
            return;
        }
        final Integer arity = this.declarations.arity(name);
        final FunctionSymbol f = arity == null ? null : FunctionSymbol.create(name, arity);
        if (this.entrypoint != null) {
            this.error(line, "There is more than one entrypoint.");
        } else if (f == null || !this.declarations.functions().containsKey(f)) {
            this.error(line, "The entrypoint " + name + " is not declared as function symbol.");
        } else {
            this.entrypoint = f;
        }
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
        if (!LctrsBuilder.SIMPLE_SYMBOL.matcher(name).matches()
            || RawTerm.isNumberLiteral(name)
            || !name.equals("true") && !name.equals("false") && LCTRSValue.parse(name) != null)
        {
            this.error(line, "Unsupported: the quoted symbol " + quoted + ", since it is no simple symbol.");
        }
        return name;
    }

    private boolean checkNewSymbol(final String name, final int line) {
        if (this.declarations.isTheoryName(name)) {
            this.error(line, "The name " + name + " is a value, a theory symbol or a reserved word.");
        } else if (this.declarations.arity(name) != null) {
            this.error(line, "The symbol " + name + " is declared twice.");
        } else {
            return true;
        }
        return false;
    }

    /**
     * Reports a term that is nested more deeply than {@link RawTerm#MAX_NESTING_DEPTH}.
     *
     * @return null, as the term is not supported
     */
    public RawTerm tooDeep(final int line, final int column) {
        this.declarations.error(line, column, RawTerm.tooDeepMessage());
        return null;
    }

    /**
     * @return null, after reporting that quantifiers are not supported
     */
    public RawTerm quantifier(final String quantifier, final int line, final int column) {
        this.declarations.error(line, column, "Unsupported: quantifiers (" + quantifier + ").");
        return null;
    }

    /**
     * A rule <code>(rule left right :guard guard :var (variables))</code>.
     *
     * @param hasGuard whether the rule has a guard
     * @param guard the guard, or null if there is none or it is not supported (with an error)
     * @param variables the declared sorts of variables or null if there is no <code>:var</code>
     */
    public void rule(
        final RawTerm left,
        final RawTerm right,
        final boolean hasGuard,
        final RawTerm guard,
        final Map<TRSVariable, LCTRSSort> variables,
        final int line)
    {
        if (!this.enter(Phase.RULE, line) || left == null || right == null || hasGuard && guard == null) {
            return;
        }
        final LCTRSRule rule = this.resolver.rule(left, right, guard, variables, line);
        if (rule != null) {
            this.rules.add(rule);
        }
    }

}

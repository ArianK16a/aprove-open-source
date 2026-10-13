package aprove.verification.dpframework.LCTRSProblem;

import java.math.*;
import java.util.*;

import aprove.prooftree.Export.Utility.*;
import aprove.verification.dpframework.BasicStructures.*;
import aprove.verification.oldframework.BasicStructures.*;
import immutables.*;

/**
 * The signature of an LCTRS. Its function symbols are of three kinds:
 * <ul>
 * <li>the <em>term symbols</em>, which are declared with their sorts ({@link #functions()}),</li>
 * <li>the <em>values</em> of the theories, constants whose name is the canonical name of an
 * {@link LCTRSValue} like <code>-3</code>, <code>0.5</code> or <code>true</code>, which are not listed,
 * and</li>
 * <li>the <em>calculation symbols</em>, the operations of the theories, which have a fixed interpretation
 * and are not listed either (see {@link #getTheoryOp(FunctionSymbol)} and {@link #symbol}).</li>
 * </ul>
 * The values and the calculation symbols are the <em>theory symbols</em>. Terms are ordinary
 * {@link TRSTerm}s, and every function symbol has fixed sorts.
 *
 * <p>A signature is immutable. The constructor checks that the declarations fit together.</p>
 *
 * @param theories the background theory: the declared SMT-LIB theories and Core
 * @param sorts the uninterpreted sorts
 * @param functions the term symbols with their sorts
 */
public record LCTRSSignature(
    LCTRSTheories theories,
    Set<LCTRSSort> sorts,
    Map<FunctionSymbol, LCTRSSortDeclaration> functions) implements Immutable
{

    private static final Map<LCTRSSort, LCTRSSortDeclaration> VALUE_DECLARATIONS =
        Map.of(
            LCTRSSort.BOOL, new LCTRSSortDeclaration(List.of(), LCTRSSort.BOOL),
            LCTRSSort.INT, new LCTRSSortDeclaration(List.of(), LCTRSSort.INT),
            LCTRSSort.REAL, new LCTRSSortDeclaration(List.of(), LCTRSSort.REAL));

    /**
     * The signature with the theories and no declarations.
     */
    public LCTRSSignature(final LCTRSTheories theories) {
        this(theories, Set.of(), Map.of());
    }

    /**
     * @throws IllegalArgumentException if a sort is a theory sort, if a declaration uses an unknown sort or
     * if a term symbol has the name of a value or theory symbol
     */
    public LCTRSSignature(
        final LCTRSTheories theories,
        final Set<LCTRSSort> sorts,
        final Map<FunctionSymbol, LCTRSSortDeclaration> functions)
    {
        this.theories = Objects.requireNonNull(theories);
        this.sorts = Collections.unmodifiableSet(new LinkedHashSet<>(sorts));
        this.functions = Collections.unmodifiableMap(new LinkedHashMap<>(functions));
        for (final LCTRSSort sort : this.sorts) {
            if (sort.isTheorySort()) {
                throw new IllegalArgumentException("The theory sort " + sort + " cannot be declared.");
            }
        }
        for (final Map.Entry<FunctionSymbol, LCTRSSortDeclaration> entry : this.functions.entrySet()) {
            this.checkNewSymbol(entry.getKey(), entry.getValue());
        }
    }

    private void checkNewSymbol(final FunctionSymbol f, final LCTRSSortDeclaration declaration) {
        if (f.getArity() != declaration.arity()) {
            throw new IllegalArgumentException("The declaration of " + f + " has the wrong arity.");
        }
        // the names of the values of all theories are excluded, since a literal is no symbol in SMT-LIB
        final LCTRSTheoryOp op = LCTRSTheoryOp.fromSymbolName(f.getName(), f.getArity());
        if (f.getArity() == 0 && LCTRSValue.parse(f.getName()) != null || op != null && this.theories.admits(op)
            || !this.theories.getOps(f.getName(), f.getArity()).isEmpty())
        {
            throw new IllegalArgumentException(f + " is a value or a theory symbol.");
        }
        if (!this.hasSort(declaration.resultSort()) || !declaration.argumentSorts().stream().allMatch(this::hasSort)) {
            throw new IllegalArgumentException("The declaration of " + f + " uses an unknown sort.");
        }
    }

    public boolean hasSort(final LCTRSSort sort) {
        return this.sorts.contains(sort) || this.theories.hasSort(sort);
    }

    // ---------------------------------------------------------------------------------------------------
    // the kinds of function symbols
    // ---------------------------------------------------------------------------------------------------

    public boolean isTermSymbol(final FunctionSymbol f) {
        return this.functions.containsKey(f);
    }

    /**
     * @return the value that f stands for or null if f is no value of the theories
     */
    public LCTRSValue getValue(final FunctionSymbol f) {
        return this.functions.containsKey(f) ? null : this.theories.getValue(f);
    }

    /**
     * @return the sort of f if it is a value of the theories, otherwise null
     */
    public LCTRSSort getValueSort(final FunctionSymbol f) {
        final LCTRSValue value = this.getValue(f);
        return value == null ? null : value.sort();
    }

    public boolean isValue(final FunctionSymbol f) {
        return this.getValue(f) != null;
    }

    /**
     * @return the operation of the theories that f stands for, or null if f is no such operation
     */
    public LCTRSTheoryOp getTheoryOp(final FunctionSymbol f) {
        return this.functions.containsKey(f) ? null : this.theories.getOp(f);
    }

    /**
     * @return true iff f is an operation of the theories, i.e., a theory symbol that is no value
     */
    public boolean isCalculationSymbol(final FunctionSymbol f) {
        return this.getTheoryOp(f) != null;
    }

    /**
     * @return true iff f is a value or a calculation symbol
     */
    public boolean isTheorySymbol(final FunctionSymbol f) {
        return this.isValue(f) || this.isCalculationSymbol(f);
    }

    /**
     * @return true iff the term only consists of theory symbols and variables
     */
    public boolean isLogicalTerm(final TRSTerm term) {
        if (term.isVariable()) {
            return true;
        }
        final TRSFunctionApplication app = (TRSFunctionApplication) term;
        if (!this.isTheorySymbol(app.getRootSymbol())) {
            return false;
        }
        for (final TRSTerm arg : app.getArguments()) {
            if (!this.isLogicalTerm(arg)) {
                return false;
            }
        }
        return true;
    }

    /**
     * @return true iff the term only consists of term symbols, values and variables
     */
    public boolean isProperTerm(final TRSTerm term) {
        if (term.isVariable()) {
            return true;
        }
        final TRSFunctionApplication app = (TRSFunctionApplication) term;
        if (!this.isTermSymbol(app.getRootSymbol()) && !this.isValue(app.getRootSymbol())) {
            return false;
        }
        for (final TRSTerm arg : app.getArguments()) {
            if (!this.isProperTerm(arg)) {
                return false;
            }
        }
        return true;
    }

    // ---------------------------------------------------------------------------------------------------
    // sorts and names
    // ---------------------------------------------------------------------------------------------------

    /**
     * @return the sorts of f or null if f is no symbol of this signature
     */
    public LCTRSSortDeclaration getDeclaration(final FunctionSymbol f) {
        final LCTRSSortDeclaration declaration = this.functions.get(f);
        if (declaration != null) {
            return declaration;
        }
        final LCTRSTheoryOp op = this.getTheoryOp(f);
        if (op != null) {
            return op.declaration();
        }
        final LCTRSValue value = this.getValue(f);
        return value == null ? null : LCTRSSignature.VALUE_DECLARATIONS.get(value.sort());
    }

    /**
     * @return the name of f in the input, which differs from the name of the function symbol for the
     * operations of polymorphic theory symbols
     */
    public String getName(final FunctionSymbol f) {
        final LCTRSTheoryOp op = this.getTheoryOp(f);
        return op == null ? f.getName() : op.smtName();
    }

    /**
     * @return the sort of a well-sorted term for the given sorts of its variables, or null if it is unknown
     */
    public LCTRSSort sortOf(final TRSTerm term, final Map<TRSVariable, LCTRSSort> variableSorts) {
        if (term.isVariable()) {
            return variableSorts.get(term);
        }
        final LCTRSSortDeclaration declaration = this.getDeclaration(((TRSFunctionApplication) term).getRootSymbol());
        return declaration == null ? null : declaration.resultSort();
    }

    /**
     * @return the sort of the term if it is well-sorted for the given sorts of its variables, otherwise null
     */
    public LCTRSSort checkSorts(final TRSTerm term, final Map<TRSVariable, LCTRSSort> variableSorts) {
        if (term.isVariable()) {
            return variableSorts.get(term);
        }
        final TRSFunctionApplication app = (TRSFunctionApplication) term;
        final LCTRSSortDeclaration declaration = this.getDeclaration(app.getRootSymbol());
        if (declaration == null) {
            return null;
        }
        for (int i = 0; i < declaration.arity(); i++) {
            if (!declaration.argumentSorts().get(i).equals(this.checkSorts(app.getArgument(i), variableSorts))) {
                return null;
            }
        }
        return declaration.resultSort();
    }

    // ---------------------------------------------------------------------------------------------------
    // building logical terms
    // ---------------------------------------------------------------------------------------------------

    /**
     * Determines the operation of a symbol of SMT-LIB from the sorts that are known, see
     * {@link LCTRSTheories#resolve}.
     */
    public LCTRSSort[] instantiate(final String smtName, final LCTRSSort[] arguments, final LCTRSSort result) {
        return this.theories.resolve(smtName, arguments, result);
    }

    /**
     * @return the operation of the symbol with this name in SMT-LIB for arguments of the given sorts, or
     * null if the theories have none
     */
    public LCTRSTheoryOp getTheoryOp(final String smtName, final LCTRSSort... argumentSorts) {
        return this.theories.getOp(smtName, argumentSorts);
    }

    /**
     * @return the function symbol of the operation
     * @throws IllegalArgumentException if the theories do not have the operation
     */
    public FunctionSymbol symbol(final LCTRSTheoryOp op) {
        if (!this.theories.admits(op)) {
            throw new IllegalArgumentException("The theories " + this.theories + " do not have " + op + ".");
        }
        return FunctionSymbol.create(op.symbolName(), op.arity());
    }

    /**
     * @return the application of the operation to the arguments
     * @throws IllegalArgumentException if the theories do not have the operation
     */
    public TRSFunctionApplication apply(final LCTRSTheoryOp op, final TRSTerm... args) {
        return TRSTerm.createFunctionApplication(this.symbol(op), args);
    }

    /**
     * @param smtName the name of a symbol in SMT-LIB, e.g. <code>=</code>
     * @param variableSorts the sorts of the variables of the arguments
     * @return the application of the operation of the symbol for the sorts of the arguments
     * @throws IllegalArgumentException if the theories have no such operation
     */
    public TRSFunctionApplication apply(
        final String smtName,
        final Map<TRSVariable, LCTRSSort> variableSorts,
        final TRSTerm... args)
    {
        final LCTRSSort[] argumentSorts = new LCTRSSort[args.length];
        for (int i = 0; i < args.length; i++) {
            argumentSorts[i] = this.sortOf(args[i], variableSorts);
        }
        final LCTRSTheoryOp op = this.getTheoryOp(smtName, argumentSorts);
        if (op == null) {
            throw new IllegalArgumentException(
                "The theories have no symbol " + smtName + " for the sorts " + Arrays.toString(argumentSorts) + ".");
        }
        return this.apply(op, args);
    }

    /**
     * @return the conjunction of the terms of sort Bool, {@link LCTRSRule#TRUE} if there are none
     */
    public TRSTerm and(final List<? extends TRSTerm> conjuncts) {
        TRSTerm res = null;
        for (final TRSTerm conjunct : conjuncts) {
            res = res == null ? conjunct : this.apply(LCTRSTheoryOp.of(LCTRSTheoryOp.Kind.AND), res, conjunct);
        }
        return res == null ? LCTRSRule.TRUE : res;
    }

    /**
     * @return the constant of the value; whether the theories have the value is not checked
     */
    public static TRSFunctionApplication term(final LCTRSValue value) {
        return TRSTerm.createFunctionApplication(FunctionSymbol.create(value.name(), 0));
    }

    public static TRSFunctionApplication boolValue(final boolean value) {
        return LCTRSSignature.term(new LCTRSValue.BoolValue(value));
    }

    public static TRSFunctionApplication intValue(final BigInteger value) {
        return LCTRSSignature.term(new LCTRSValue.IntValue(value));
    }

    // ---------------------------------------------------------------------------------------------------
    // export
    // ---------------------------------------------------------------------------------------------------

    /**
     * @return the lines that show the uninterpreted sorts and the term symbols
     */
    public List<String> exportDeclarations(final Export_Util o) {
        final List<String> lines = new ArrayList<>();
        if (!this.sorts.isEmpty()) {
            final StringJoiner sortNames = new StringJoiner(", ");
            this.sorts.forEach(sort -> sortNames.add(sort.toString()));
            lines.add(o.escape("Sorts: " + sortNames));
        }
        lines.add(this.functions.isEmpty() ? "There are no term symbols." : "Signature:");
        this.functions.forEach((f, declaration) -> lines.add(o.escape(f.getName() + " : " + declaration)));
        return lines;
    }

    /**
     * @return the names of the theories in SMT-LIB, separated by commas
     */
    public String exportTheories() {
        return this.theories.toString();
    }

    @Override
    public String toString() {
        return "LCTRS signature over " + this.exportTheories() + ": " + this.functions;
    }

}

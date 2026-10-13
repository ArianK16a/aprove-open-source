package aprove.verification.dpframework.LCTRSProblem;

import java.math.*;
import java.util.*;
import java.util.regex.*;

import aprove.verification.oldframework.BasicStructures.*;
import immutables.*;

/**
 * The background theory of an LCTRS: the declared SMT-LIB theories together with Core. It decides which
 * sorts, values and operations exist, and it resolves the symbols of SMT-LIB to operations.
 *
 * <p>The theories Ints and Reals cannot be combined, as in SMT-LIB: Reals_Ints is their combination.</p>
 */
public final class LCTRSBackgroundTheory implements Immutable {

    /** The declared theories in the order of their declaration. */
    private final Set<LCTRSTheory> declared;

    private final Set<LCTRSSort.Interpreted> sorts;

    /**
     * The operations of these theories without index, by their function symbols. There are finitely many,
     * so they are all created here. The operations with an index (<code>(_ divisible n)</code>) are
     * registered in the signatures that use them, see {@link LCTRSSignature#indexedOps()}.
     */
    private final Map<FunctionSymbol, LCTRSTheoryOp> ops;

    /** The same operations by their names in SMT-LIB, for reading inputs. */
    private final Map<String, List<LCTRSTheoryOp>> bySmtName;

    /** The names in SMT-LIB and the names of the function symbols of the operations. */
    private final Set<String> names;

    private static final Pattern DIVISIBLE = Pattern.compile("\\(_ divisible ([1-9][0-9]*)\\)");

    private LCTRSBackgroundTheory(final Collection<LCTRSTheory> declared) {
        this.declared = Collections.unmodifiableSet(new LinkedHashSet<>(declared));
        if (this.declared.contains(LCTRSTheory.INTS) && this.declared.contains(LCTRSTheory.REALS)) {
            throw new IllegalArgumentException("The theories Ints and Reals cannot be combined.");
        }
        final Set<LCTRSSort.Interpreted> res = EnumSet.copyOf(LCTRSTheory.CORE.getSorts());
        for (final LCTRSTheory theory : this.declared) {
            res.addAll(theory.getSorts());
        }
        this.sorts = Collections.unmodifiableSet(res);
        final Map<FunctionSymbol, LCTRSTheoryOp> table = new LinkedHashMap<>();
        final Map<String, List<LCTRSTheoryOp>> bySmtName = new LinkedHashMap<>();
        final Set<String> names = new LinkedHashSet<>();
        for (final LCTRSTheoryOp op : LCTRSBackgroundTheory.operations(this.sorts)) {
            table.put(op.symbol(), op);
            bySmtName.computeIfAbsent(op.smtName(), name -> new ArrayList<>()).add(op);
            names.add(op.smtName());
            names.add(op.symbolName());
        }
        bySmtName.replaceAll((name, overloads) -> List.copyOf(overloads));
        this.bySmtName = Collections.unmodifiableMap(bySmtName);
        this.names = Collections.unmodifiableSet(names);
        this.ops = Collections.unmodifiableMap(table);
    }

    /**
     * The operations without index that exist with these theory sorts, in the order of {@link
     * LCTRSTheoryOp.Kind} and then of the sorts. They only depend on the sorts: Ints and Reals cannot be
     * combined, so the integer operations exist iff there is Int, the real division iff there is Real, and
     * the conversions of Reals_Ints iff there are both.
     */
    private static List<LCTRSTheoryOp> operations(final Set<LCTRSSort.Interpreted> sorts) {
        final boolean integers = sorts.contains(LCTRSSort.Interpreted.INT);
        final boolean reals = sorts.contains(LCTRSSort.Interpreted.REAL);
        final List<LCTRSTheoryOp> res = new ArrayList<>();
        for (final LCTRSTheoryOp.Kind kind : LCTRSTheoryOp.Kind.values()) {
            switch (kind) {
                case NOT, AND, OR, XOR, IMPLIES -> res.add(LCTRSTheoryOp.of(kind));
                case EQUAL, DISTINCT, ITE -> sorts.forEach(sort -> res.add(LCTRSTheoryOp.of(kind, sort)));
                case NEGATE, ADD, SUBTRACT, MULTIPLY, LESS_EQUAL, LESS, GREATER_EQUAL, GREATER -> {
                    if (integers) {
                        res.add(LCTRSTheoryOp.of(kind, LCTRSSort.INT));
                    }
                    if (reals) {
                        res.add(LCTRSTheoryOp.of(kind, LCTRSSort.REAL));
                    }
                }
                case ABS, DIV, MOD -> {
                    if (integers) {
                        res.add(LCTRSTheoryOp.of(kind));
                    }
                }
                case DIVIDE -> {
                    if (reals) {
                        res.add(LCTRSTheoryOp.of(kind));
                    }
                }
                case TO_REAL, TO_INT, IS_INT -> {
                    if (integers && reals) {
                        res.add(LCTRSTheoryOp.of(kind));
                    }
                }
                case DIVISIBLE -> {
                    // indexed, see overloads
                }
            }
        }
        return res;
    }

    /**
     * @throws IllegalArgumentException if the theories cannot be combined
     */
    public static LCTRSBackgroundTheory of(final Collection<LCTRSTheory> declared) {
        return new LCTRSBackgroundTheory(declared);
    }

    /**
     * @return the theory sorts, which always include Bool
     */
    public Set<LCTRSSort.Interpreted> getSorts() {
        return this.sorts;
    }

    public boolean hasSort(final LCTRSSort sort) {
        return sort instanceof final LCTRSSort.Interpreted theorySort && this.sorts.contains(theorySort);
    }

    public boolean admits(final LCTRSValue value) {
        return this.hasSort(value.sort());
    }

    public boolean admits(final LCTRSTheoryOp op) {
        return op.index() == null
            ? op.equals(this.ops.get(op.symbol()))
            : this.sorts.contains(LCTRSSort.Interpreted.INT);
    }

    /**
     * @return the value of these theories whose canonical name is the name of f, or null if there is none.
     * Values are recognized by their names since there are infinitely many.
     */
    public LCTRSValue getValue(final FunctionSymbol f) {
        if (f.getArity() != 0) {
            return null;
        }
        final LCTRSValue value = LCTRSValue.parse(f.getName());
        return value != null && this.admits(value) ? value : null;
    }

    /**
     * @return the operation without index of these theories whose function symbol is f, or null if there is
     * none
     */
    public LCTRSTheoryOp getOp(final FunctionSymbol f) {
        return this.ops.get(f);
    }

    /**
     * The operations of a symbol as it is written in SMT-LIB, for reading inputs.
     *
     * @param smtName a name in SMT-LIB, for an indexed name like <code>(_ divisible 2)</code> the whole name
     * @return the operations of these theories with this name and arity, of a polymorphic symbol one for each
     * sort, in a fixed order
     */
    public List<LCTRSTheoryOp> overloads(final String smtName, final int arity) {
        if (smtName.startsWith("(")) {
            final Matcher divisible = LCTRSBackgroundTheory.DIVISIBLE.matcher(smtName);
            if (!divisible.matches()) {
                return List.of();
            }
            final LCTRSTheoryOp op = LCTRSTheoryOp.divisible(new BigInteger(divisible.group(1)));
            return arity == op.arity() && this.admits(op) ? List.of(op) : List.of();
        }
        final List<LCTRSTheoryOp> sameName = this.bySmtName.get(smtName);
        if (sameName == null) {
            return List.of();
        }
        final List<LCTRSTheoryOp> res = new ArrayList<>();
        for (final LCTRSTheoryOp op : sameName) {
            if (op.arity() == arity) {
                res.add(op);
            }
        }
        return res;
    }

    /**
     * @return true iff the name is the name in SMT-LIB of an operation of these theories (with any arity) or
     * the name of its function symbol, like <code>=@Int</code>
     */
    public boolean isOperationName(final String name) {
        return this.names.contains(name);
    }

    /**
     * @return the operations without index of these theories, by their function symbols
     */
    public Map<FunctionSymbol, LCTRSTheoryOp> getOps() {
        return this.ops;
    }

    /**
     * @return the logic of SMT-LIB that covers the guards over these theories
     */
    public String getSmtLogic() {
        final boolean ints = this.sorts.contains(LCTRSSort.Interpreted.INT);
        final boolean reals = this.sorts.contains(LCTRSSort.Interpreted.REAL);
        return ints && reals ? "QF_NIRA" : ints ? "QF_NIA" : reals ? "QF_NRA" : "QF_UF";
    }

    @Override
    public boolean equals(final Object obj) {
        return obj instanceof final LCTRSBackgroundTheory other && this.declared.equals(other.declared);
    }

    @Override
    public int hashCode() {
        return this.declared.hashCode();
    }

    /**
     * @return the names of the declared theories in SMT-LIB, separated by commas
     */
    @Override
    public String toString() {
        final StringJoiner res = new StringJoiner(", ");
        this.declared.forEach(theory -> res.add(theory.getSmtName()));
        return res.toString();
    }

}

package aprove.verification.dpframework.LCTRSProblem;

import java.math.*;
import java.util.*;
import java.util.concurrent.*;

import aprove.verification.oldframework.BasicStructures.*;
import immutables.*;

/**
 * The background theory of an LCTRS: the declared SMT-LIB theories together with Core. It decides which
 * sorts, values and operations exist, and it resolves the symbols of SMT-LIB to operations.
 *
 * <p>The theories Ints and Reals cannot be combined, as in SMT-LIB: Reals_Ints is their combination.</p>
 */
public final class LCTRSTheories implements Immutable, Iterable<LCTRSTheory> {

    /** The declared theories in the order of their declaration. */
    private final Set<LCTRSTheory> declared;

    private final Set<LCTRSSort.Theory> sorts;

    /** Stands for "no value and no operation" in {@link #symbols}. */
    private static final Object NONE = new Object();

    /** The value or the operation that a function symbol stands for, or NONE. */
    private final Map<FunctionSymbol, Object> symbols = new ConcurrentHashMap<>();

    private LCTRSTheories(final Collection<LCTRSTheory> declared) {
        this.declared = Collections.unmodifiableSet(new LinkedHashSet<>(declared));
        if (this.declared.contains(LCTRSTheory.INTS) && this.declared.contains(LCTRSTheory.REALS)) {
            throw new IllegalArgumentException("The theories Ints and Reals cannot be combined.");
        }
        final Set<LCTRSSort.Theory> res = EnumSet.copyOf(LCTRSTheory.CORE.getSorts());
        for (final LCTRSTheory theory : this.declared) {
            res.addAll(theory.getSorts());
        }
        this.sorts = Collections.unmodifiableSet(res);
    }

    /**
     * @throws IllegalArgumentException if the theories cannot be combined
     */
    public static LCTRSTheories of(final Collection<LCTRSTheory> declared) {
        return new LCTRSTheories(declared);
    }

    /**
     * @return the declared theories in the order of their declaration
     */
    public Set<LCTRSTheory> getDeclared() {
        return this.declared;
    }

    @Override
    public Iterator<LCTRSTheory> iterator() {
        return this.declared.iterator();
    }

    public boolean isEmpty() {
        return this.declared.isEmpty();
    }

    public boolean contains(final LCTRSTheory theory) {
        return theory == LCTRSTheory.CORE || this.declared.contains(theory);
    }

    /**
     * @return the theory sorts, which always include Bool
     */
    public Set<LCTRSSort.Theory> getSorts() {
        return this.sorts;
    }

    public boolean hasSort(final LCTRSSort sort) {
        return sort instanceof final LCTRSSort.Theory theorySort && this.sorts.contains(theorySort);
    }

    public boolean admits(final LCTRSValue value) {
        return this.hasSort(value.sort());
    }

    public boolean admits(final LCTRSTheoryOp op) {
        if (op.kind().getFamily() == LCTRSTheoryOp.Family.ANY_SORT) {
            return this.hasSort(op.sort());
        }
        if (LCTRSTheory.CORE.provides(op)) {
            return true;
        }
        for (final LCTRSTheory theory : this.declared) {
            if (theory.provides(op)) {
                return true;
            }
        }
        return false;
    }

    /**
     * @param literal a numeral or a decimal of SMT-LIB, possibly with a leading <code>-</code>, as in the
     * ARI format
     * @return the value of the literal: a numeral is an integer if there are integers and otherwise a real
     * number, a decimal is a real number; or null if the literal has no value in these theories
     */
    public LCTRSValue parseNumber(final String literal) {
        final boolean isNumeral = literal.indexOf('.') < 0;
        if (isNumeral && this.sorts.contains(LCTRSSort.Theory.INT)) {
            return new LCTRSValue.IntValue(new BigInteger(literal));
        }
        if (this.sorts.contains(LCTRSSort.Theory.REAL)) {
            return LCTRSValue.RealValue.of(new BigDecimal(literal));
        }
        return null;
    }

    /**
     * @return the operations of the symbol with this name in SMT-LIB and arity that these theories have
     */
    public List<LCTRSTheoryOp> getOps(final String smtName, final int arity) {
        final List<LCTRSTheoryOp> res = new ArrayList<>();
        for (final LCTRSTheoryOp.Kind kind : LCTRSTheoryOp.kinds(smtName, arity)) {
            final Collection<? extends LCTRSSort> candidates =
                kind.isPolymorphic() ? this.sorts : Collections.singleton((LCTRSSort) null);
            for (final LCTRSSort sort : candidates) {
                final LCTRSTheoryOp op = LCTRSTheoryOp.of(kind, smtName, sort);
                if (op != null && this.admits(op)) {
                    res.add(op);
                }
            }
        }
        return res;
    }

    /**
     * Determines the operation of a symbol of SMT-LIB from the sorts that are known.
     *
     * @param smtName the name of the symbol, for an indexed symbol in the form <code>(_ name index ...)</code>
     * @param arguments the sorts of the arguments where null stands for a sort that is not known
     * @param result the sort of the result or null if it is not known
     * @return the sorts of the arguments followed by the sort of the result, where null stands for a sort
     * on which the operations that fit the given sorts disagree; or null if no operation fits
     */
    public LCTRSSort[] resolve(final String smtName, final LCTRSSort[] arguments, final LCTRSSort result) {
        LCTRSSort[] res = null;
        for (final LCTRSTheoryOp op : this.getOps(smtName, arguments.length)) {
            final LCTRSSort[] sorts = op.declaration().argumentSorts().toArray(new LCTRSSort[arguments.length + 1]);
            sorts[arguments.length] = op.declaration().resultSort();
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
        return res;
    }

    /**
     * @return the operation of the symbol with this name in SMT-LIB for arguments of the given sorts, or
     * null if there is none
     */
    public LCTRSTheoryOp getOp(final String smtName, final LCTRSSort... argumentSorts) {
        for (final LCTRSTheoryOp op : this.getOps(smtName, argumentSorts.length)) {
            if (op.declaration().argumentSorts().equals(Arrays.asList(argumentSorts))) {
                return op;
            }
        }
        return null;
    }

    /**
     * @return the value of these theories whose canonical name is the name of f, or null if there is none
     */
    public LCTRSValue getValue(final FunctionSymbol f) {
        return this.classify(f) instanceof final LCTRSValue value ? value : null;
    }

    /**
     * @return the operation of these theories whose function symbol is f, or null if there is none
     */
    public LCTRSTheoryOp getOp(final FunctionSymbol f) {
        return this.classify(f) instanceof final LCTRSTheoryOp op ? op : null;
    }

    private Object classify(final FunctionSymbol f) {
        return this.symbols.computeIfAbsent(f, symbol -> {
            if (symbol.getArity() == 0) {
                final LCTRSValue value = LCTRSValue.parse(symbol.getName());
                if (value != null && this.admits(value)) {
                    return value;
                }
            }
            final LCTRSTheoryOp op = LCTRSTheoryOp.fromSymbolName(symbol.getName(), symbol.getArity());
            return op != null && this.admits(op) ? op : LCTRSTheories.NONE;
        });
    }

    /**
     * @return the logic of SMT-LIB that covers the guards over these theories
     */
    public String getSmtLogic() {
        final boolean ints = this.sorts.contains(LCTRSSort.Theory.INT);
        final boolean reals = this.sorts.contains(LCTRSSort.Theory.REAL);
        return ints && reals ? "QF_NIRA" : ints ? "QF_NIA" : reals ? "QF_NRA" : "QF_UF";
    }

    @Override
    public boolean equals(final Object obj) {
        return obj instanceof final LCTRSTheories other && this.declared.equals(other.declared);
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

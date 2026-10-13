package aprove.verification.dpframework.LCTRSProblem;

import java.math.*;
import java.util.*;

import aprove.verification.oldframework.BasicStructures.*;
import immutables.*;

/**
 * An operation of an SMT-LIB theory with fixed sorts, e.g. <code>+</code> on Int. A polymorphic symbol of
 * SMT-LIB like <code>=</code> or <code>+</code> has one operation for every sort it applies to, the
 * {@link #sort} of the operation. The operations do not depend on the declared theories, which only
 * decide which operations are available (see {@link LCTRSBackgroundTheory}).
 *
 * <p>In a term, an operation is the function symbol named {@link #symbolName()}: its name in SMT-LIB,
 * followed by <code>@</code> and its sort for a polymorphic symbol (e.g. <code>=@Int</code>).
 * The name is only used for interning, debugging and export: the operation of a function symbol is
 * looked up in {@link LCTRSBackgroundTheory#getOp} and {@link LCTRSSignature#getTheoryOp}, not parsed from its
 * name.</p>
 *
 * @param kind the symbol of SMT-LIB
 * @param sort for a polymorphic symbol the sort it is applied to, otherwise null
 * @param index for <code>(_ divisible n)</code> the positive number n, otherwise null
 */
public record LCTRSTheoryOp(Kind kind, LCTRSSort sort, BigInteger index) implements Immutable {

    /**
     * The symbols of SMT-LIB. A symbol with several arities, like <code>-</code>, has a kind per arity.
     */
    public enum Kind {

        NOT("not", 1, false),
        AND("and", 2, true),
        OR("or", 2, true),
        XOR("xor", 2, true),
        IMPLIES("=>", 2, true),
        EQUAL("=", 2, true),
        DISTINCT("distinct", 2, false),
        ITE("ite", 3, false),
        NEGATE("-", 1, false),
        ADD("+", 2, true),
        SUBTRACT("-", 2, true),
        MULTIPLY("*", 2, true),
        LESS_EQUAL("<=", 2, true),
        LESS("<", 2, true),
        GREATER_EQUAL(">=", 2, true),
        GREATER(">", 2, true),
        ABS("abs", 1, false),
        DIV("div", 2, true),
        MOD("mod", 2, true),
        DIVISIBLE("divisible", 1, false),
        DIVIDE("/", 2, true),
        TO_REAL("to_real", 1, false),
        TO_INT("to_int", 1, false),
        IS_INT("is_int", 1, false);

        private final String smtName;

        private final int arity;

        private final boolean infix;

        private Kind(final String smtName, final int arity, final boolean infix) {
            this.smtName = smtName;
            this.arity = arity;
            this.infix = infix;
        }

        /**
         * @return the name in SMT-LIB; for {@link #DIVISIBLE} the name of the indexed symbol
         */
        public String getSmtName() {
            return this.smtName;
        }

        public int arity() {
            return this.arity;
        }

    }

    /**
     * @throws IllegalArgumentException if there is no operation of the kind on the sort, see
     * {@link #declaration(Kind, LCTRSSort)}, or if the index is missing or not positive for divisible, or
     * given for another kind
     */
    public LCTRSTheoryOp {
        LCTRSTheoryOp.declaration(kind, sort);
        if ((kind == Kind.DIVISIBLE) != (index != null) || index != null && index.signum() <= 0) {
            throw new IllegalArgumentException("Only divisible has an index, which is positive.");
        }
    }

    /**
     * @return the operation of a symbol with fixed sorts
     */
    public static LCTRSTheoryOp of(final Kind kind) {
        return new LCTRSTheoryOp(kind, null, null);
    }

    /**
     * @return the operation of a polymorphic symbol on the sort
     */
    public static LCTRSTheoryOp of(final Kind kind, final LCTRSSort sort) {
        return new LCTRSTheoryOp(kind, sort, null);
    }

    public static LCTRSTheoryOp divisible(final BigInteger index) {
        return new LCTRSTheoryOp(Kind.DIVISIBLE, null, index);
    }

    public LCTRSSortDeclaration declaration() {
        return LCTRSTheoryOp.declaration(this.kind, this.sort);
    }

    /**
     * The sorts of the operations, as in the theories of SMT-LIB 2.6. The polymorphic symbols of Core
     * (<code>=</code>, <code>distinct</code>, <code>ite</code>) apply to every theory sort, the arithmetic
     * of Ints and Reals to Int and Real; the other symbols have fixed sorts.
     *
     * @param sort the sort that a polymorphic symbol is applied to, null for the other symbols
     * @throws IllegalArgumentException if there is no such operation
     */
    private static LCTRSSortDeclaration declaration(final Kind kind, final LCTRSSort sort) {
        final LCTRSSort bool = LCTRSSort.BOOL;
        final LCTRSSort integer = LCTRSSort.INT;
        final LCTRSSort real = LCTRSSort.REAL;
        return switch (kind) {
            case NOT -> LCTRSTheoryOp.fixed(kind, sort, bool, bool);
            case AND, OR, XOR, IMPLIES -> LCTRSTheoryOp.fixed(kind, sort, bool, bool, bool);
            case EQUAL, DISTINCT -> LCTRSTheoryOp.declare(LCTRSTheoryOp.anySort(kind, sort), sort, bool);
            case ITE -> LCTRSTheoryOp.declare(bool, LCTRSTheoryOp.anySort(kind, sort), sort, sort);
            case NEGATE -> LCTRSTheoryOp.declare(LCTRSTheoryOp.number(kind, sort), sort);
            case ADD, SUBTRACT, MULTIPLY -> LCTRSTheoryOp.declare(LCTRSTheoryOp.number(kind, sort), sort, sort);
            case LESS_EQUAL, LESS, GREATER_EQUAL, GREATER ->
                LCTRSTheoryOp.declare(LCTRSTheoryOp.number(kind, sort), sort, bool);
            case ABS -> LCTRSTheoryOp.fixed(kind, sort, integer, integer);
            case DIV, MOD -> LCTRSTheoryOp.fixed(kind, sort, integer, integer, integer);
            case DIVISIBLE -> LCTRSTheoryOp.fixed(kind, sort, integer, bool);
            case DIVIDE -> LCTRSTheoryOp.fixed(kind, sort, real, real, real);
            case TO_REAL -> LCTRSTheoryOp.fixed(kind, sort, integer, real);
            case TO_INT -> LCTRSTheoryOp.fixed(kind, sort, real, integer);
            case IS_INT -> LCTRSTheoryOp.fixed(kind, sort, real, bool);
        };
    }

    /**
     * @param sorts the sorts of the arguments followed by the sort of the result
     */
    private static LCTRSSortDeclaration fixed(final Kind kind, final LCTRSSort sort, final LCTRSSort... sorts) {
        if (sort != null) {
            throw new IllegalArgumentException("The symbol " + kind.smtName + " has fixed sorts.");
        }
        return LCTRSTheoryOp.declare(sorts);
    }

    /**
     * @param sorts the sorts of the arguments followed by the sort of the result
     */
    private static LCTRSSortDeclaration declare(final LCTRSSort... sorts) {
        return new LCTRSSortDeclaration(List.of(sorts).subList(0, sorts.length - 1), sorts[sorts.length - 1]);
    }

    private static LCTRSSort anySort(final Kind kind, final LCTRSSort sort) {
        if (sort == null || !sort.isTheorySort()) {
            throw new IllegalArgumentException("There is no operation " + kind + " on " + sort + ".");
        }
        return sort;
    }

    private static LCTRSSort number(final Kind kind, final LCTRSSort sort) {
        if (!LCTRSSort.INT.equals(sort) && !LCTRSSort.REAL.equals(sort)) {
            throw new IllegalArgumentException("There is no operation " + kind + " on " + sort + ".");
        }
        return sort;
    }

    /**
     * @return the name of the symbol in SMT-LIB, e.g. <code>=</code> or <code>(_ divisible 2)</code>
     */
    public String smtName() {
        return this.kind == Kind.DIVISIBLE ? "(_ divisible " + this.index + ")" : this.kind.smtName;
    }

    /**
     * @return the name of the function symbol of this operation in a term
     */
    public String symbolName() {
        return this.sort == null ? this.smtName() : this.kind.smtName + "@" + this.sort.getName();
    }

    /**
     * @return the function symbol of this operation in a term
     */
    public FunctionSymbol symbol() {
        return FunctionSymbol.create(this.symbolName(), this.arity());
    }

    public int arity() {
        return this.kind.arity();
    }

    /**
     * @return true iff the operation is binary and written infix when it is shown to the user
     */
    public boolean isInfix() {
        return this.kind.infix;
    }

    @Override
    public String toString() {
        return this.symbolName();
    }

}

package aprove.verification.dpframework.LCTRSProblem;

import java.math.*;
import java.util.*;
import java.util.regex.*;

import immutables.*;

/**
 * An operation of an SMT-LIB theory with fixed sorts, e.g. <code>+</code> on Int. A polymorphic symbol of
 * SMT-LIB like <code>=</code> or <code>+</code> has one operation for every sort it applies to, the
 * {@link #sort} of the operation. The operations do not depend on the declared theories, which only
 * decide which operations are available (see {@link LCTRSTheories#admits}).
 *
 * <p>In a term, an operation is the function symbol named {@link #symbolName()}: its name in SMT-LIB,
 * followed by <code>@</code> and its sort for a polymorphic symbol (e.g. <code>=@Int</code>).
 * {@link #fromSymbolName} inverts this.</p>
 *
 * @param kind the symbol of SMT-LIB
 * @param sort for a polymorphic symbol the sort it is applied to, otherwise null
 * @param index for <code>(_ divisible n)</code> the positive number n, otherwise null
 */
public record LCTRSTheoryOp(Kind kind, LCTRSSort sort, BigInteger index) implements Immutable {

    /**
     * The kinds of polymorphism of the symbols.
     */
    public enum Family {

        /** Fixed sorts, Core: the Boolean connectives. */
        BOOLEAN,

        /** One arbitrary theory sort, Core: equality and if-then-else. */
        ANY_SORT,

        /** One number sort (Int or Real): the arithmetic of Ints and Reals. */
        NUMBER,

        /** Fixed sorts, Ints: the integer operations. */
        INTEGER,

        /** Fixed sorts, Reals: real division. */
        REAL,

        /** Fixed sorts, Reals_Ints: the conversions between integers and reals. */
        CONVERSION

    }

    /**
     * The symbols of SMT-LIB. A symbol with several arities, like <code>-</code>, has a kind per arity.
     */
    public enum Kind {

        NOT("not", Family.BOOLEAN, "B>B", false),
        AND("and", Family.BOOLEAN, "BB>B", true),
        OR("or", Family.BOOLEAN, "BB>B", true),
        XOR("xor", Family.BOOLEAN, "BB>B", true),
        IMPLIES("=>", Family.BOOLEAN, "BB>B", true),
        EQUAL("=", Family.ANY_SORT, "ss>B", true),
        DISTINCT("distinct", Family.ANY_SORT, "ss>B", false),
        ITE("ite", Family.ANY_SORT, "Bss>s", false),
        NEGATE("-", Family.NUMBER, "s>s", false),
        ADD("+", Family.NUMBER, "ss>s", true),
        SUBTRACT("-", Family.NUMBER, "ss>s", true),
        MULTIPLY("*", Family.NUMBER, "ss>s", true),
        LESS_EQUAL("<=", Family.NUMBER, "ss>B", true),
        LESS("<", Family.NUMBER, "ss>B", true),
        GREATER_EQUAL(">=", Family.NUMBER, "ss>B", true),
        GREATER(">", Family.NUMBER, "ss>B", true),
        ABS("abs", Family.INTEGER, "I>I", false),
        DIV("div", Family.INTEGER, "II>I", true),
        MOD("mod", Family.INTEGER, "II>I", true),
        DIVISIBLE("divisible", Family.INTEGER, "I>B", false),
        DIVIDE("/", Family.REAL, "RR>R", true),
        TO_REAL("to_real", Family.CONVERSION, "I>R", false),
        TO_INT("to_int", Family.CONVERSION, "R>I", false),
        IS_INT("is_int", Family.CONVERSION, "R>B", false);

        private final String smtName;

        private final Family family;

        /**
         * The sorts of the arguments and, after the <code>></code>, of the result: B, I and R stand for
         * Bool, Int and Real, and s for the sort of the operation.
         */
        private final String scheme;

        private final boolean infix;

        private Kind(final String smtName, final Family family, final String scheme, final boolean infix) {
            this.smtName = smtName;
            this.family = family;
            this.scheme = scheme.replace(">", "");
            this.infix = infix;
        }

        /**
         * @return the name in SMT-LIB; for {@link #DIVISIBLE} the name of the indexed symbol
         */
        public String getSmtName() {
            return this.smtName;
        }

        public Family getFamily() {
            return this.family;
        }

        public int arity() {
            return this.scheme.length() - 1;
        }

        public boolean isPolymorphic() {
            return this.family == Family.ANY_SORT || this.family == Family.NUMBER;
        }

        /**
         * @param sort the sort of an operation of this kind, null for a kind with fixed sorts
         * @return true iff there is an operation of this kind with this sort
         */
        public boolean accepts(final LCTRSSort sort) {
            return switch (this.family) {
                case ANY_SORT -> sort != null && sort.isTheorySort();
                case NUMBER -> LCTRSSort.INT.equals(sort) || LCTRSSort.REAL.equals(sort);
                default -> sort == null;
            };
        }

        /**
         * @return the sorts of the arguments followed by the sort of the result, where null stands for the
         * sort of a polymorphic operation
         */
        LCTRSSort[] schemeSorts() {
            final LCTRSSort[] res = new LCTRSSort[this.scheme.length()];
            for (int i = 0; i < res.length; i++) {
                final char c = this.scheme.charAt(i);
                res[i] = c == 'B' ? LCTRSSort.BOOL : c == 'I' ? LCTRSSort.INT : c == 'R' ? LCTRSSort.REAL : null;
            }
            return res;
        }

    }

    private static final Pattern DIVISIBLE = Pattern.compile("\\(_ divisible ([1-9][0-9]*)\\)");

    public LCTRSTheoryOp {
        if (!kind.accepts(sort)) {
            throw new IllegalArgumentException("There is no operation " + kind + " on " + sort + ".");
        }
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

    /**
     * @return the kinds with this name in SMT-LIB and arity; for an indexed name like
     * <code>(_ divisible 2)</code> its kind
     */
    public static List<Kind> kinds(final String smtName, final int arity) {
        final List<Kind> res = new ArrayList<>();
        final boolean indexed = LCTRSTheoryOp.DIVISIBLE.matcher(smtName).matches();
        final String name = indexed ? "divisible" : smtName;
        for (final Kind kind : Kind.values()) {
            if (kind.smtName.equals(name) && kind.arity() == arity && (kind == Kind.DIVISIBLE) == indexed) {
                res.add(kind);
            }
        }
        return res;
    }

    /**
     * @param smtName a name in SMT-LIB, for an indexed name like <code>(_ divisible 2)</code> the whole name
     * @return the operation of the kind with this name and sort, or null if there is none
     */
    static LCTRSTheoryOp of(final Kind kind, final String smtName, final LCTRSSort sort) {
        if (kind == Kind.DIVISIBLE) {
            final Matcher matcher = LCTRSTheoryOp.DIVISIBLE.matcher(smtName);
            return matcher.matches() && sort == null ? LCTRSTheoryOp.divisible(new BigInteger(matcher.group(1))) : null;
        }
        return kind.accepts(sort) ? new LCTRSTheoryOp(kind, sort, null) : null;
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
     * @return the operation with this {@link #symbolName()} and arity, or null if there is none
     */
    public static LCTRSTheoryOp fromSymbolName(final String symbolName, final int arity) {
        final int separator = symbolName.lastIndexOf('@');
        final String smtName = separator > 0 ? symbolName.substring(0, separator) : symbolName;
        final LCTRSSort sort = separator > 0 ? LCTRSSort.theorySort(symbolName.substring(separator + 1)) : null;
        for (final Kind kind : LCTRSTheoryOp.kinds(smtName, arity)) {
            final LCTRSTheoryOp res = kind.isPolymorphic() == (separator > 0) ? LCTRSTheoryOp.of(kind, smtName, sort) : null;
            if (res != null && res.symbolName().equals(symbolName)) {
                return res;
            }
        }
        return null;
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

    public LCTRSSortDeclaration declaration() {
        final LCTRSSort[] sorts = this.kind.schemeSorts();
        for (int i = 0; i < sorts.length; i++) {
            sorts[i] = sorts[i] == null ? this.sort : sorts[i];
        }
        return new LCTRSSortDeclaration(Arrays.asList(sorts).subList(0, this.arity()), sorts[this.arity()]);
    }

    @Override
    public String toString() {
        return this.symbolName();
    }

}

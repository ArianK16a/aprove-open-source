package aprove.verification.dpframework.LCTRSProblem;

import immutables.*;

/**
 * A sort of an LCTRS: a sort of an SMT-LIB theory ({@link Interpreted}) or an uninterpreted sort
 * ({@link Uninterpreted}) as declared by <code>(sort ...)</code> or by a processor, e.g. for tuple symbols.
 * An uninterpreted sort has no values, and it cannot have the name of a theory sort.
 *
 * <p>Indexed or parametric sorts like <code>(_ BitVec 32)</code> or <code>(Array Int Bool)</code> would be
 * further records of this interface.</p>
 */
public sealed interface LCTRSSort extends Immutable permits LCTRSSort.Interpreted, LCTRSSort.Uninterpreted {

    LCTRSSort BOOL = Interpreted.BOOL;

    LCTRSSort INT = Interpreted.INT;

    LCTRSSort REAL = Interpreted.REAL;

    /**
     * @return the name of the sort in the input and in SMT-LIB
     */
    String getName();

    boolean isTheorySort();

    static LCTRSSort uninterpreted(final String name) {
        return new Uninterpreted(name);
    }

    /**
     * @return the theory sort with this name or null if there is none
     */
    static Interpreted theorySort(final String name) {
        for (final Interpreted sort : Interpreted.values()) {
            if (sort.getName().equals(name)) {
                return sort;
            }
        }
        return null;
    }

    static boolean isTheorySortName(final String name) {
        return LCTRSSort.theorySort(name) != null;
    }

    /**
     * The sorts of the supported SMT-LIB theories.
     */
    enum Interpreted implements LCTRSSort {

        BOOL("Bool"), INT("Int"), REAL("Real");

        private final String smtName;

        private Interpreted(final String smtName) {
            this.smtName = smtName;
        }

        @Override
        public String getName() {
            return this.smtName;
        }

        @Override
        public boolean isTheorySort() {
            return true;
        }

        @Override
        public String toString() {
            return this.smtName;
        }

    }

    record Uninterpreted(String name) implements LCTRSSort {

        public Uninterpreted {
            if (LCTRSSort.isTheorySortName(name)) {
                throw new IllegalArgumentException("The theory sort " + name + " cannot be uninterpreted.");
            }
        }

        @Override
        public String getName() {
            return this.name;
        }

        @Override
        public boolean isTheorySort() {
            return false;
        }

        @Override
        public String toString() {
            return this.name;
        }

    }

}

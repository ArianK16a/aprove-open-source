package aprove.verification.dpframework.LCTRSProblem;

import java.util.*;

/**
 * A supported SMT-LIB 2.6 theory, with the sorts that it introduces. Core (Bool, the Boolean connectives,
 * equality and if-then-else) is part of every combination of theories. The operations only depend on the
 * sorts of the combination, see {@link LCTRSBackgroundTheory}.
 *
 * <p>Of the theories that the ARI format admits, FixedSizeBitVectors is missing. It needs a sort record
 * for <code>(_ BitVec n)</code> in {@link LCTRSSort}, its values in {@link LCTRSValue}, its operations in
 * {@link LCTRSTheoryOp} (where the sorts of some depend on indices, e.g. <code>concat</code>), and a
 * constant here.</p>
 */
public enum LCTRSTheory {

    CORE("Core", Set.of(LCTRSSort.Interpreted.BOOL)),

    INTS("Ints", Set.of(LCTRSSort.Interpreted.INT)),

    REALS("Reals", Set.of(LCTRSSort.Interpreted.REAL)),

    REALS_INTS("Reals_Ints", Set.of(LCTRSSort.Interpreted.INT, LCTRSSort.Interpreted.REAL));

    private final String smtName;

    private final Set<LCTRSSort.Interpreted> sorts;

    private LCTRSTheory(final String smtName, final Set<LCTRSSort.Interpreted> sorts) {
        this.smtName = smtName;
        this.sorts = sorts;
    }

    /**
     * @return the theory with this name in SMT-LIB or null if there is none
     */
    public static LCTRSTheory fromName(final String smtName) {
        for (final LCTRSTheory theory : LCTRSTheory.values()) {
            if (theory.smtName.equals(smtName)) {
                return theory;
            }
        }
        return null;
    }

    public String getSmtName() {
        return this.smtName;
    }

    /**
     * @return the sorts that this theory introduces
     */
    public Set<LCTRSSort.Interpreted> getSorts() {
        return this.sorts;
    }

}

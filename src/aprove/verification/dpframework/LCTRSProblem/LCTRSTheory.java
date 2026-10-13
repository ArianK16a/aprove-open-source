package aprove.verification.dpframework.LCTRSProblem;

import java.util.*;

/**
 * A supported SMT-LIB 2.6 theory. Each theory only provides its own sorts and operations: Core (Bool, the
 * Boolean connectives, equality and if-then-else) is part of every combination of theories, see
 * {@link LCTRSTheories}, which also decides which sorts the polymorphic symbols of Core apply to.
 *
 * <p>Of the theories that the ARI format admits, FixedSizeBitVectors is missing. It needs a sort record
 * for <code>(_ BitVec n)</code> in {@link LCTRSSort}, its values in {@link LCTRSValue}, its operations in
 * {@link LCTRSTheoryOp} (where the sorts of some depend on indices, e.g. <code>concat</code>), and a
 * constant here.</p>
 */
public enum LCTRSTheory {

    CORE("Core", Set.of(LCTRSSort.Theory.BOOL), EnumSet.of(LCTRSTheoryOp.Family.BOOLEAN, LCTRSTheoryOp.Family.ANY_SORT)),

    INTS("Ints", Set.of(LCTRSSort.Theory.INT), EnumSet.of(LCTRSTheoryOp.Family.NUMBER, LCTRSTheoryOp.Family.INTEGER)),

    REALS("Reals", Set.of(LCTRSSort.Theory.REAL), EnumSet.of(LCTRSTheoryOp.Family.NUMBER, LCTRSTheoryOp.Family.REAL)),

    REALS_INTS(
        "Reals_Ints",
        Set.of(LCTRSSort.Theory.INT, LCTRSSort.Theory.REAL),
        EnumSet.of(
            LCTRSTheoryOp.Family.NUMBER,
            LCTRSTheoryOp.Family.INTEGER,
            LCTRSTheoryOp.Family.REAL,
            LCTRSTheoryOp.Family.CONVERSION));

    private final String smtName;

    private final Set<LCTRSSort.Theory> sorts;

    private final Set<LCTRSTheoryOp.Family> families;

    private LCTRSTheory(
        final String smtName,
        final Set<LCTRSSort.Theory> sorts,
        final Set<LCTRSTheoryOp.Family> families)
    {
        this.smtName = smtName;
        this.sorts = sorts;
        this.families = families;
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
    public Set<LCTRSSort.Theory> getSorts() {
        return this.sorts;
    }

    /**
     * @return true iff this theory has the operation. For the polymorphic symbols of Core, it is not checked
     * whether the sort of the operation exists.
     */
    public boolean provides(final LCTRSTheoryOp op) {
        final LCTRSTheoryOp.Family family = op.kind().getFamily();
        return this.families.contains(family)
            && (family != LCTRSTheoryOp.Family.NUMBER || this.sorts.contains(op.sort()));
    }

}

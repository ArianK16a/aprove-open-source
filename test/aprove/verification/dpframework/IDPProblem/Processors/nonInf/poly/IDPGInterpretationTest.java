package aprove.verification.dpframework.IDPProblem.Processors.nonInf.poly;

import static org.junit.Assert.*;

import org.junit.*;

import aprove.test.*;

/**
 * IDPNonInf has to interpret the pre-defined symbol <code>!=</code> (which ITRSs converted from LCTRSs with
 * <code>distinct</code> contain) instead of aborting.
 */
public class IDPGInterpretationTest {

    private static final String ITRS = """
        (VAR x)
        (RULES
        f(x) -> f(x - 1) :|: x > 0 && x != 5
        )
        """;

    /** Only IDPNonInf, so that no other processor can hide an abortion of it. */
    private static final String STRATEGY = """
        main = ITRSToIDP:Maybe(IDPUsableRules):Maybe(IDPCapGraph):IDPNonInf[Solver = GPOLO[\
        PoloShapeHeuristic = DEFAULT_SHAPE, Nat = False, Degree = -1, \
        OPCSolver = NATOPCSATSOLVER[Engine = MINISAT], \
        ConstraintGenerator = NONINFCONSTRAINTS[PathGenerator = METRICPATHS[MaxLeftSteps = 1, MaxRightSteps = 1]]]]
        """;

    @Test
    public void nonInfInterpretsInequality() throws Exception {
        final AproveRunner.Run run =
            AproveRunner.run(IDPGInterpretationTest.ITRS, "itrs", IDPGInterpretationTest.STRATEGY, 30);
        assertEquals(run.toString(), 0, run.exitStatus());
        assertFalse(run.toString(), run.output().contains("can not interpret predefined function"));
        assertTrue(run.toString(), run.output().contains("IDPNonInfProof"));
    }

}

package aprove.verification.dpframework.LCTRSProblem.Processors;

import static org.junit.Assert.*;

import java.util.*;

import org.junit.*;

import aprove.verification.dpframework.*;
import aprove.verification.dpframework.LCTRSProblem.*;
import aprove.verification.oldframework.Logic.*;

/**
 * Overlaps in {@link LCTRSInnermostSwitchProcessor}, with the variables of the two rules apart.
 */
public class LCTRSInnermostSwitchProcessorTest {

    /** A solver for guards that are satisfiable, so that the test needs no SMT solver. */
    private static final LCTRSSmt.Solver SATISFIABLE = (script, aborter) -> YNM.YES;

    private static Result process(final String ari, final boolean useGuards) throws Exception {
        return LCTRSInnermostSwitchProcessorTest.process(ari, useGuards, LCTRSSmt.SMTLIB);
    }

    private static Result process(final String ari, final boolean useGuards, final LCTRSSmt.Solver solver)
        throws Exception
    {
        final LCTRSInnermostSwitchProcessor.Arguments arguments = new LCTRSInnermostSwitchProcessor.Arguments();
        arguments.useGuards = useGuards;
        return LctrsTesting.process(new LCTRSInnermostSwitchProcessor(arguments, solver), LctrsTesting.parse(ari));
    }

    @Test
    public void overlapWithAVariantOfItselfBelowTheRoot() throws Exception {
        final Result result = LCTRSInnermostSwitchProcessorTest.process("""
            (format LCTRS)
            (theory Ints)
            (fun f (-> Int Int))
            (rule (f (f x)) x)
            """, true);
        assertFalse(LctrsTesting.isSuccess(result));
    }

    @Test
    public void belowRootOverlapWithAnEarlierRule() throws Exception {
        // Only root overlaps may skip earlier rules. The two g subterms give the same overlap.
        final Result result = LCTRSInnermostSwitchProcessorTest.process("""
            (format LCTRS)
            (theory Ints)
            (fun g (-> Int Int))
            (fun h (-> Int Int Int))
            (rule (g x) x)
            (rule (h (g x) (g x)) x)
            """, false);
        assertFalse(LctrsTesting.isSuccess(result));
    }

    @Test
    public void variablesWithTheSameNameAreDifferent() throws Exception {
        // g(x) and g(s(x)) only unify if the two x are different
        final Result result = LCTRSInnermostSwitchProcessorTest.process("""
            (format LCTRS)
            (theory Ints)
            (fun h (-> Int Int Int))
            (fun g (-> Int Int))
            (fun s (-> Int Int))
            (rule (h x (g x)) x)
            (rule (g (s x)) x)
            """, true);
        assertFalse(LctrsTesting.isSuccess(result));
    }

    // Make Int relevant for the root overlaps whose guards we want to check.
    private static final String DUPLICATE_INT = """
        (fun dup (-> Int Int))
        (rule (dup y) (+ y y))
        """;

    @Test
    public void rightLinearRootOverlapsNeedNoSolver() throws Exception {
        final Result result = LCTRSInnermostSwitchProcessorTest.process("""
            (format LCTRS)
            (theory Ints)
            (fun f (-> Int Int))
            (rule (f x) 0 :guard (> x 0))
            (rule (f x) 1 :guard (> x 5))
            """, true, (script, aborter) -> { throw new AssertionError(script); });
        assertTrue(LctrsTesting.isSuccess(result));
        assertEquals(YNMImplication.EQUIVALENT, LctrsTesting.implication(result));
    }

    private static final String COIN = """
        (format LCTRS)
        (theory Ints)
        (fun coin Int)
        """;

    private static final String CHOICES = """
        (rule coin 0)
        (rule coin 1)
        """;

    @Test
    public void logicalVariablesMayBeDuplicated() throws Exception {
        assertTrue(LctrsTesting.isSuccess(LCTRSInnermostSwitchProcessorTest.process(COIN + """
            (fun dup (-> Int Int))
            (rule (dup x) (+ x x) :guard (>= x 0))
            """ + CHOICES, false)));
    }

    @Test
    public void repeatedOnBothSidesStillCountsAsDuplication() throws Exception {
        assertFalse(LctrsTesting.isSuccess(LCTRSInnermostSwitchProcessorTest.process(COIN + """
            (fun f (-> Int Int Int))
            (rule (f x x) (+ x x))
            """ + CHOICES, false)));
    }

    @Test
    public void unrelatedRootSortMayBranch() throws Exception {
        // Observing S as an Int does not put Int inside S.
        assertTrue(LctrsTesting.isSuccess(LCTRSInnermostSwitchProcessorTest.process("""
            (format LCTRS)
            (theory Ints)
            (sort S)
            (fun coin Int)
            (fun observe (-> S S Int))
            (fun f (-> S Int))
            (rule (f x) (observe x x))
            """ + CHOICES, false)));
    }

    @Test
    public void branchingInsideADuplicatedSortCanLoop() throws Exception {
        // f(c(d(coin))) can loop by choosing different results for the two copies of coin.
        assertFalse(LctrsTesting.isSuccess(LCTRSInnermostSwitchProcessorTest.process("""
            (format LCTRS)
            (theory Ints)
            (sort A)
            (sort B)
            (fun coin Int)
            (fun d (-> Int A))
            (fun c (-> A B))
            (fun f (-> B Int))
            (fun g (-> B B Int))
            (rule (f x) (g x x))
            (rule (g (c (d 0)) (c (d 1))) (f (c (d coin))))
            """ + CHOICES, false)));
    }

    @Test
    public void theoryOperationsAlsoConnectSorts() throws Exception {
        // A Bool may contain an Int, e.g. (> coin 0), even if no rule uses a comparison.
        assertFalse(LctrsTesting.isSuccess(LCTRSInnermostSwitchProcessorTest.process(COIN + """
            (fun dup (-> Bool Bool))
            (rule (dup b) (and b b))
            """ + CHOICES, false)));
    }

    @Test
    public void identicalReductsAfterUnificationAreAllowed() throws Exception {
        assertTrue(LctrsTesting.isSuccess(LCTRSInnermostSwitchProcessorTest.process("""
            (format LCTRS)
            (theory Ints)
            (fun f (-> Int Int))
            """ + DUPLICATE_INT + """
            (rule (f x) x)
            (rule (f 0) 0)
            """, false)));
    }

    @Test
    public void equalVariableNamesInDifferentRulesDoNotMakeReductsIdentical() throws Exception {
        assertFalse(LctrsTesting.isSuccess(LCTRSInnermostSwitchProcessorTest.process("""
            (format LCTRS)
            (theory Ints)
            (fun f (-> Int Int Int))
            """ + DUPLICATE_INT + """
            (rule (f x y) x)
            (rule (f y x) x)
            """, false)));
    }

    @Test
    public void calculationsInPatternsStillBlockTheSwitch() throws Exception {
        assertFalse(LctrsTesting.isSuccess(LCTRSInnermostSwitchProcessorTest.process("""
            (format LCTRS)
            (theory Ints)
            (fun f (-> Int Int))
            (rule (f (+ x 1)) x)
            """, false)));
    }

    @Test
    public void freshValuesAllowInfiniteBranchingOutsideDuplicatedSorts() throws Exception {
        assertTrue(LctrsTesting.isSuccess(LCTRSInnermostSwitchProcessorTest.process("""
            (format LCTRS)
            (theory Ints)
            (fun f (-> Int Int))
            (rule (f x) y)
            """, false)));
    }

    @Test
    public void freshValuesCanGiveDifferentReductsOfTheSameRedex() throws Exception {
        // f(coin) can loop by duplicating coin and choosing 0 and 1 independently.
        final String ari = COIN + """
            (fun f (-> Int Int))
            (fun g (-> Int Int Int))
            (rule coin y)
            (rule (f x) (g x x))
            (rule (g 0 1) (f coin))
            """;
        assertFalse(LctrsTesting.isSuccess(process(ari, false)));
        assertFalse(LctrsTesting.isSuccess(process(ari, true, SATISFIABLE)));
    }

    @Test
    public void guardsCanDetermineFreshValuesUniquely() throws Exception {
        LctrsTesting.assumeZ3();
        final String ari = """
            (format LCTRS)
            (theory Ints)
            (fun f (-> Int Int))
            (fun pair (-> Int Int Int))
            """ + DUPLICATE_INT + """
            (rule (f x) (pair y z) :guard (and (= y x) (= z (+ x 1))))
            """;
        assertTrue(LctrsTesting.isSuccess(process(ari, true)));
        assertFalse(LctrsTesting.isSuccess(process(ari, false)));
        assertFalse(LctrsTesting.isSuccess(process(ari, true, (script, aborter) -> YNM.MAYBE)));
    }

    @Test
    public void guardOnlyVariablesOfSelfOverlapsAreIndependent() throws Exception {
        LctrsTesting.assumeZ3();
        final String ari = COIN + """
            (fun pair (-> Int Int Int))
            """ + DUPLICATE_INT + """
            (rule coin (pair y z) :guard (and (= y 0) (= z w)))
            """;
        assertFalse(LctrsTesting.isSuccess(process(ari, true)));
    }

    private static final String EXCLUSIVE_GUARDS = """
        (format LCTRS)
        (theory Ints)
        (fun f (-> Int Int))
        """ + DUPLICATE_INT + """
        (rule (f x) 0 :guard (> x 0))
        (rule (f x) 1 :guard (<= x 0))
        """;

    @Test
    public void unsatisfiableGuardsExcludeTheOverlap() throws Exception {
        LctrsTesting.assumeZ3();
        final Result result = LCTRSInnermostSwitchProcessorTest.process(
            LCTRSInnermostSwitchProcessorTest.EXCLUSIVE_GUARDS, true);
        assertTrue(LctrsTesting.isSuccess(result));
        assertEquals(YNMImplication.EQUIVALENT, LctrsTesting.implication(result));
        final LCTRSProblem innermost = (LCTRSProblem) LctrsTesting.obligations(result).get(0);
        assertEquals(LCTRSProblem.Strategy.INNERMOST, innermost.getStrategy());
    }

    @Test
    public void onlyAnUnsatAnswerExcludesTheOverlap() throws Exception {
        final String ari = LCTRSInnermostSwitchProcessorTest.EXCLUSIVE_GUARDS;
        assertTrue(LctrsTesting.isSuccess(
            LCTRSInnermostSwitchProcessorTest.process(ari, true, (script, aborter) -> YNM.NO)));
        for (final YNM answer : new YNM[] {YNM.YES, YNM.MAYBE, null}) {
            assertFalse(LctrsTesting.isSuccess(
                LCTRSInnermostSwitchProcessorTest.process(ari, true, (script, aborter) -> answer)));
        }
    }

    @Test
    public void allOverlapsAreCheckedWithOneCall() throws Exception {
        // four overlaps, where x is an integer for f and a Boolean for g
        final String ari = """
            (format LCTRS)
            (theory Ints)
            (fun f (-> Int Int))
            (fun g (-> Bool Int))
            """ + DUPLICATE_INT + """
            (rule (f x) 0 :guard (< x 0))
            (rule (f x) 1 :guard (= x 0))
            (rule (f x) 2 :guard (= x 1))
            (rule (g x) 0 :guard x)
            (rule (g x) 1 :guard (not x))
            """;
        final List<String> scripts = new ArrayList<>();
        assertTrue(LctrsTesting.isSuccess(process(ari, true, (script, aborter) -> {
            scripts.add(script);
            return YNM.NO;
        })));
        assertEquals(1, scripts.size());
        assertEquals(scripts.get(0), 4, scripts.get(0).split("\\(and true", -1).length - 1);
        LctrsTesting.assumeZ3();
        assertTrue(LctrsTesting.isSuccess(process(ari, true)));
        assertFalse(LctrsTesting.isSuccess(process(ari + "(rule (g true) 2)\n", true)));
        assertFalse(LctrsTesting.isSuccess(process(ari + "(rule (f 1) 3)\n", true)));
    }

    @Test
    public void anUnguardedOverlapNeedsNoSolver() throws Exception {
        assertFalse(LctrsTesting.isSuccess(process(
            EXCLUSIVE_GUARDS + "(rule (dup y) 0)\n",
            true,
            (script, aborter) -> { throw new AssertionError(script); })));
    }

    /**
     * z3 does not know <code>(_ divisible n)</code>, see {@link LCTRSSmtTest#divisibleBecomesModulo()}.
     */
    @Test
    public void divisibleGuardsExcludeTheOverlap() throws Exception {
        LctrsTesting.assumeZ3();
        assertTrue(LctrsTesting.isSuccess(LCTRSInnermostSwitchProcessorTest.process("""
            (format LCTRS)
            (theory Ints)
            (define-fun even ((x Int)) Bool ((_ divisible 2) x))
            (fun f (-> Int Int))
            """ + DUPLICATE_INT + """
            (rule (f x) 0 :guard (even x))
            (rule (f 3) 1)
            """, true)));
    }

    @Test
    public void withoutGuardsTheOverlapRemains() throws Exception {
        assertFalse(LctrsTesting.isSuccess(LCTRSInnermostSwitchProcessorTest.process(
            LCTRSInnermostSwitchProcessorTest.EXCLUSIVE_GUARDS, false)));
    }

    @Test
    public void satisfiableGuardsOverlap() throws Exception {
        final Result result = LCTRSInnermostSwitchProcessorTest.process("""
            (format LCTRS)
            (theory Ints)
            (fun f (-> Int Int))
            """ + DUPLICATE_INT + """
            (rule (f x) 0 :guard (> x 0))
            (rule (f x) 1 :guard (> x 5))
            """, true, LCTRSInnermostSwitchProcessorTest.SATISFIABLE);
        assertFalse(LctrsTesting.isSuccess(result));
    }

}

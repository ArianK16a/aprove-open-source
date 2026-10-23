package aprove.verification.dpframework.LCTRSProblem.Processors;

import static org.junit.Assert.*;

import java.util.*;

import org.junit.*;

import aprove.prooftree.Obligations.*;
import aprove.verification.dpframework.*;
import aprove.verification.dpframework.BasicStructures.*;
import aprove.verification.dpframework.LCTRSProblem.*;
import aprove.verification.oldframework.BasicStructures.*;
import aprove.verification.oldframework.Logic.*;

/**
 * {@link LCTRSDependencyPairsProcessor} and {@link LCTRSDependencyGraphProcessor}: the implications, and
 * the edges that the guards exclude.
 */
public class LCTRSDependencyGraphProcessorTest {

    private static final String HEADER = """
        (format LCTRS)
        (theory Ints)
        (fun f (-> Int Int))
        (fun g (-> Int Int))
        """;

    private static LCTRSDPProblem dependencyPairs(final LCTRSProblem lctrs) throws Exception {
        final Result result = LctrsTesting.process(new LCTRSDependencyPairsProcessor(), lctrs);
        return (LCTRSDPProblem) LctrsTesting.obligations(result).get(0);
    }

    /** A solver for guards that are satisfiable, so that the test needs no SMT solver. */
    private static final LCTRSSmt.Solver SATISFIABLE = (script, aborter) -> YNM.YES;

    private static Result graph(final String ari, final int maxChecks) throws Exception {
        return LCTRSDependencyGraphProcessorTest.graph(ari, maxChecks, LCTRSSmt.SMTLIB);
    }

    private static Result graph(final String ari, final int maxChecks, final LCTRSSmt.Solver solver)
        throws Exception
    {
        final LCTRSDependencyGraphProcessor.Arguments arguments = new LCTRSDependencyGraphProcessor.Arguments();
        arguments.maxChecks = maxChecks;
        return LctrsTesting.process(
            new LCTRSDependencyGraphProcessor(arguments, solver),
            LCTRSDependencyGraphProcessorTest.dependencyPairs(LctrsTesting.parse(ari)));
    }

    @Test
    public void dependencyPairsAreEquivalentOnlyForFullRewritingFromAllTerms() throws Exception {
        final LCTRSProblem lctrs = LctrsTesting.parse(
            LCTRSDependencyGraphProcessorTest.HEADER + "(rule (f x) (f (- x 1)) :guard (> x 0))");
        final LCTRSDependencyPairsProcessor processor = new LCTRSDependencyPairsProcessor();
        assertEquals(YNMImplication.EQUIVALENT, LctrsTesting.implication(LctrsTesting.process(processor, lctrs)));
        assertEquals(
            YNMImplication.SOUND,
            LctrsTesting.implication(
                LctrsTesting.process(processor, lctrs.withStrategy(LCTRSProblem.Strategy.INNERMOST))));
        final LCTRSProblem entry = LctrsTesting.parse(LCTRSDependencyGraphProcessorTest.HEADER
            + "(entrypoint f)\n(rule (f x) (f (- x 1)) :guard (> x 0))");
        assertEquals(YNMImplication.SOUND, LctrsTesting.implication(LctrsTesting.process(processor, entry)));
    }

    @Test
    public void componentsAreEquivalent() throws Exception {
        final Result result = LCTRSDependencyGraphProcessorTest.graph(LCTRSDependencyGraphProcessorTest.HEADER
            + "(rule (f x) (f (- x 1)) :guard (> x 0))\n(rule (g x) (g (- x 1)) :guard (> x 0))",
            2000,
            LCTRSDependencyGraphProcessorTest.SATISFIABLE);
        assertEquals(YNMImplication.EQUIVALENT, LctrsTesting.implication(result));
        assertEquals(2, LctrsTesting.obligations(result).size());
    }

    private static final String EXCLUSIVE = LCTRSDependencyGraphProcessorTest.HEADER
        + "(rule (f x) (g x) :guard (> x 0))\n(rule (g x) (f x) :guard (< x 0))";

    @Test
    public void unsatisfiableGuardsRemoveTheEdge() throws Exception {
        LctrsTesting.assumeZ3();
        final Result result =
            LCTRSDependencyGraphProcessorTest.graph(LCTRSDependencyGraphProcessorTest.EXCLUSIVE, 2000);
        assertTrue(LctrsTesting.isSuccess(result));
        assertTrue(LctrsTesting.obligations(result).isEmpty());
    }

    @Test
    public void onlyAnUnsatAnswerRemovesTheEdge() throws Exception {
        final String ari = LCTRSDependencyGraphProcessorTest.EXCLUSIVE;
        final Result unsat = LCTRSDependencyGraphProcessorTest.graph(ari, 2000, (script, aborter) -> YNM.NO);
        assertTrue(LctrsTesting.obligations(unsat).isEmpty());
        for (final YNM answer : new YNM[] {YNM.YES, YNM.MAYBE, null}) {
            assertFalse(LctrsTesting.isSuccess(
                LCTRSDependencyGraphProcessorTest.graph(ari, 2000, (script, aborter) -> answer)));
        }
    }

    @Test
    public void disabledGuardChecksKeepBothEdgesWithoutCallingTheSolver() throws Exception {
        final LCTRSDependencyGraphProcessor.Arguments arguments = new LCTRSDependencyGraphProcessor.Arguments();
        arguments.useGuards = false;
        final LCTRSDependencyGraphProcessor processor = new LCTRSDependencyGraphProcessor(
            arguments, (script, aborter) -> { throw new AssertionError(script); });
        final LCTRSDPProblem dp = dependencyPairs(LctrsTesting.parse(EXCLUSIVE));
        assertFalse(LctrsTesting.isSuccess(LctrsTesting.process(processor, dp)));
    }

    @Test
    public void withoutBudgetTheEdgesRemain() throws Exception {
        assertFalse(LctrsTesting.isSuccess(
            LCTRSDependencyGraphProcessorTest.graph(LCTRSDependencyGraphProcessorTest.EXCLUSIVE, 0)));
    }

    @Test
    public void aPairFollowsAVariantOfItself() throws Exception {
        // x < 0, x' < 0 and x + 1 = x' is satisfiable, but not with x' = x
        final Result result = LCTRSDependencyGraphProcessorTest.graph(
            LCTRSDependencyGraphProcessorTest.HEADER + "(rule (f x) (f (+ x 1)) :guard (< x 0))",
            2000,
            LCTRSDependencyGraphProcessorTest.SATISFIABLE);
        assertFalse(LctrsTesting.isSuccess(result));
    }

    // ---------------------------------------------------------------------------------------------------
    // the structural approximation, case by case: a rule f(l) -> f(r) gives the pair f#(l) -> f#(r), and the
    // question is whether it can follow a variant of itself, where r is the source and l the target
    // ---------------------------------------------------------------------------------------------------

    private static final String CONSTRUCTORS = """
        (format LCTRS)
        (theory Ints)
        (fun zero Int)
        (fun one Int)
        (fun k (-> Int Int))
        (fun d (-> Int Int))
        (fun f (-> Int Int))
        (fun f2 (-> Int Int Int))
        (rule (d x) x)
        """;

    /**
     * @param kept whether the pair of f or f2 still follows itself
     * @param scripts the scripts that were sent to the solver
     */
    private record Edge(boolean kept, List<String> scripts) {
    }

    /**
     * Builds the dependency graph with a solver that records the scripts and answers with answer.
     */
    private static Edge selfEdge(final String rule, final YNM answer) throws Exception {
        final List<String> scripts = new ArrayList<>();
        final Result result = LCTRSDependencyGraphProcessorTest.graph(
            LCTRSDependencyGraphProcessorTest.CONSTRUCTORS + rule,
            2000,
            (script, aborter) -> {
                scripts.add(script);
                return answer;
            });
        boolean kept = !LctrsTesting.isSuccess(result);
        if (!kept) {
            for (final BasicObligation component : LctrsTesting.obligations(result)) {
                for (final LCTRSRule pair : ((LCTRSDPProblem) component).getP()) {
                    kept |= pair.left().getRootSymbol().equals(((TRSFunctionApplication) pair.right()).getRootSymbol());
                }
            }
        }
        return new Edge(kept, scripts);
    }

    private static Edge selfEdge(final String rule) throws Exception {
        return LCTRSDependencyGraphProcessorTest.selfEdge(rule, YNM.MAYBE);
    }

    @Test
    public void logicalVariableAndConstructorConstant() throws Exception {
        // x is instantiated by a value, which is no constructor term
        assertFalse(LCTRSDependencyGraphProcessorTest.selfEdge("(rule (f zero) (f x) :guard (> x 0))").kept());
    }

    @Test
    public void ordinaryVariableAndConstructorConstant() throws Exception {
        assertTrue(LCTRSDependencyGraphProcessorTest.selfEdge("(rule (f2 zero y) (f2 y y))").kept());
    }

    @Test
    public void definedApplicationAndConstructorConstant() throws Exception {
        final Edge edge = LCTRSDependencyGraphProcessorTest.selfEdge("(rule (f zero) (f (d zero)))");
        assertTrue(edge.kept());
        assertEquals(List.of(), edge.scripts());
    }

    @Test
    public void calculationOnLogicalVariablesAndValue() throws Exception {
        final Edge edge = LCTRSDependencyGraphProcessorTest.selfEdge("(rule (f 5) (f (+ x 1)) :guard (> x 10))");
        assertTrue(edge.kept());
        assertEquals(1, edge.scripts().size());
        assertTrue(edge.scripts().get(0), edge.scripts().get(0).contains("(= (+ |x:Int| 1) 5)"));
        assertFalse(
            LCTRSDependencyGraphProcessorTest.selfEdge("(rule (f 5) (f (+ x 1)) :guard (> x 10))", YNM.NO).kept());
    }

    @Test
    public void calculationWithDefinedApplicationAndValue() throws Exception {
        // d(y) + 1 may become a value once d(y) is rewritten, and the solver cannot know to which
        final Edge edge = LCTRSDependencyGraphProcessorTest.selfEdge("(rule (f2 5 y) (f2 (+ (d y) 1) y))");
        assertTrue(edge.kept());
        assertEquals(List.of(), edge.scripts());
    }

    @Test
    public void differentConstructorRoots() throws Exception {
        assertFalse(LCTRSDependencyGraphProcessorTest.selfEdge("(rule (f zero) (f one))").kept());
        assertFalse(LCTRSDependencyGraphProcessorTest.selfEdge("(rule (f (k y)) (f one))").kept());
    }

    @Test
    public void sameConstructorRootsAreCompared() throws Exception {
        assertFalse(LCTRSDependencyGraphProcessorTest.selfEdge("(rule (f (k zero)) (f (k x)) :guard (> x 0))").kept());
        assertTrue(LCTRSDependencyGraphProcessorTest.selfEdge("(rule (f2 (k zero) y) (f2 (k y) y))").kept());
    }

    @Test
    public void freshLogicalVariableAndOrdinaryVariable() throws Exception {
        // the target is the variant f#(y') -> f#(x') [x' > 0]
        final Edge edge = LCTRSDependencyGraphProcessorTest.selfEdge("(rule (f y) (f x) :guard (> x 0))", YNM.YES);
        assertTrue(edge.kept());
        assertEquals(1, edge.scripts().size());
        assertTrue(edge.scripts().get(0), edge.scripts().get(0).contains("(= |x:Int| |y':Int|)"));
        assertFalse(LCTRSDependencyGraphProcessorTest.selfEdge("(rule (f y) (f x) :guard (> x 0))", YNM.NO).kept());
    }

    @Test
    public void repeatedTargetVariable() throws Exception {
        // f#(x, x + 1) can only follow f#(y', y') if x = y' and x + 1 = y'
        final Edge edge =
            LCTRSDependencyGraphProcessorTest.selfEdge("(rule (f2 y y) (f2 x (+ x 1)) :guard (> x 0))");
        assertEquals(1, edge.scripts().size());
        final String script = edge.scripts().get(0);
        assertTrue(script, script.contains("(= |x:Int| |y':Int|)"));
        assertTrue(script, script.contains("(= (+ |x:Int| 1) |y':Int|)"));
    }

    @Test
    public void calculationOnALeftHandSide() throws Exception {
        // the rules are not standard: a value is no instance of x' + 1, so there is no edge
        assertFalse(LCTRSDependencyGraphProcessorTest.selfEdge("(rule (f (+ x 1)) (f 3) :guard (> x 0))").kept());
        // y + 1 is an instance of x' + 1 before it is evaluated, if y = x'
        final Edge edge =
            LCTRSDependencyGraphProcessorTest.selfEdge("(rule (f (+ x 1)) (f (+ y 1)) :guard (> y 0))");
        assertTrue(edge.kept());
        assertEquals(1, edge.scripts().size());
        assertTrue(edge.scripts().get(0), edge.scripts().get(0).contains("(= |y:Int| |x':Int|)"));
    }

}

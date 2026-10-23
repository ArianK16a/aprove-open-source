package aprove.verification.dpframework.LCTRSProblem;

import static org.junit.Assert.*;

import java.util.*;

import org.junit.*;

import aprove.input.Programs.ariTrs.*;
import aprove.verification.dpframework.*;
import aprove.verification.dpframework.LCTRSProblem.Processors.*;
import aprove.verification.oldframework.Logic.*;

/**
 * The logical variables of a rule are fixed by the input and kept by the transformations, even if the
 * expansion of a definition removes them from the guard.
 */
public class LogicalVariablesTest {

    /** The guard <code>(ok x)</code> becomes <code>true</code>, but x stays a logical variable. */
    private static final String IGNORED_ARGUMENT = """
        (format LCTRS)
        (theory Ints)
        (define-fun ok ((z Int)) Bool true)
        (fun f (-> Int Int))
        (fun a Int)
        (rule (f x) (f a) :guard (ok x))
        """;

    @After
    public void clearOverrides() {
        CliOverrides.clear();
    }

    @Test
    public void expansionKeepsLogicalVariables() throws Exception {
        final LCTRSRule rule = LctrsTesting.parse(LogicalVariablesTest.IGNORED_ARGUMENT).getRules().iterator().next();
        assertEquals(LCTRSRule.TRUE, rule.guard());
        assertEquals(Set.of("x"), LctrsTesting.names(rule.logicalVariables()));
    }

    @Test
    public void expansionOfADefinitionThatUsesItsArgument() throws Exception {
        final LCTRSRule rule = LctrsTesting.parse("""
            (format LCTRS)
            (theory Ints)
            (define-fun pos ((z Int)) Bool (> z 0))
            (fun f (-> Int Int))
            (rule (f x) (f (- x 1)) :guard (pos x))
            """).getRules().iterator().next();
        assertEquals(Set.of("x"), LctrsTesting.names(rule.guard().getVariables()));
        assertEquals(Set.of("x"), LctrsTesting.names(rule.logicalVariables()));
    }

    @Test
    public void nestedDefinitions() throws Exception {
        final LCTRSRule rule = LctrsTesting.parse("""
            (format LCTRS)
            (theory Ints)
            (define-fun ok ((z Int)) Bool true)
            (define-fun ok2 ((u Int) (v Int)) Bool (and (ok u) (> v 0)))
            (fun f (-> Int Int Int))
            (rule (f x y) (f y x) :guard (ok2 x y))
            """).getRules().iterator().next();
        assertEquals(Set.of("y"), LctrsTesting.names(rule.guard().getVariables()));
        assertEquals(Set.of("x", "y"), LctrsTesting.names(rule.logicalVariables()));
    }

    @Test
    public void dependencyPairsKeepLogicalVariables() throws Exception {
        final LCTRSProblem lctrs = LctrsTesting.parse(LogicalVariablesTest.IGNORED_ARGUMENT);
        final Result result = LctrsTesting.process(new LCTRSDependencyPairsProcessor(), lctrs);
        final LCTRSDPProblem dp = (LCTRSDPProblem) LctrsTesting.obligations(result).get(0);
        assertEquals(1, dp.getP().size());
        assertEquals(Set.of("x"), LctrsTesting.names(dp.getP().iterator().next().logicalVariables()));
    }

    /**
     * <code>f(x) -> 0 [ok(x)]</code> and <code>f(a) -> 1</code> do not overlap, since x is instantiated by
     * values only. Without the restriction, they would.
     */
    @Test
    public void innermostSwitchRespectsLogicalVariables() throws Exception {
        final String rules = """
            (format LCTRS)
            (theory Ints)
            (define-fun ok ((z Int)) Bool true)
            (fun f (-> Int Int))
            (fun a Int)
            (fun dup (-> Int Int))
            (rule (dup y) (+ y y))
            (rule (f a) 1)
            """;
        final LCTRSInnermostSwitchProcessor processor =
            new LCTRSInnermostSwitchProcessor(new LCTRSInnermostSwitchProcessor.Arguments());
        final LCTRSProblem restricted = LctrsTesting.parse(rules + "(rule (f x) 0 :guard (ok x))\n");
        assertTrue(LctrsTesting.isSuccess(LctrsTesting.process(processor, restricted)));
        final LCTRSProblem unrestricted = LctrsTesting.parse(rules + "(rule (f x) 0)\n");
        assertFalse(LctrsTesting.isSuccess(LctrsTesting.process(processor, unrestricted)));
    }

    @Test
    public void itrsConversionOfAVanishedLogicalVariable() throws Exception {
        CliOverrides.set(null, "innermost", null);
        final LCTRSProblem lctrs = LctrsTesting.parse(LogicalVariablesTest.IGNORED_ARGUMENT);
        final Result result = LctrsTesting.process(new LCTRSToITRSProcessor(), lctrs);
        assertTrue(LctrsTesting.isSuccess(result));
        assertEquals(YNMImplication.SOUND, LctrsTesting.implication(result));
    }

    @Test
    public void itrsConversionRefusesFreshVariables() throws Exception {
        CliOverrides.set(null, "innermost", null);
        final LCTRSProblem lctrs = LctrsTesting.parse("""
            (format LCTRS)
            (theory Ints)
            (fun f (-> Int Int))
            (rule (f x) (f y) :guard (> x y))
            """);
        assertFalse(LctrsTesting.isSuccess(LctrsTesting.process(new LCTRSToITRSProcessor(), lctrs)));
    }

}

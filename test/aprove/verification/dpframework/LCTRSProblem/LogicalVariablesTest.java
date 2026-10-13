package aprove.verification.dpframework.LCTRSProblem;

import static org.junit.Assert.*;

import java.util.*;

import org.junit.*;

import aprove.input.Programs.ariTrs.*;
import aprove.verification.dpframework.*;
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

}

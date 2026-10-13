package aprove.verification.dpframework.LCTRSProblem;

import static org.junit.Assert.*;

import java.util.*;

import org.junit.*;

import aprove.prooftree.Export.Utility.*;
import aprove.verification.dpframework.BasicStructures.*;
import aprove.verification.oldframework.BasicStructures.*;

public class LCTRSRuleTest {

    private static final FunctionSymbol F = FunctionSymbol.create("f", 1);

    private static final TRSVariable X = TRSTerm.createVariable("x");

    private static final TRSVariable Y = TRSTerm.createVariable("y");

    private static final TRSFunctionApplication F_X = TRSTerm.createFunctionApplication(LCTRSRuleTest.F, LCTRSRuleTest.X);

    private static final TRSFunctionApplication A = TRSTerm.createFunctionApplication(FunctionSymbol.create("a", 0));

    private static final Map<TRSVariable, LCTRSSort> SORTS =
        Map.of(LCTRSRuleTest.X, LCTRSSort.INT, LCTRSRuleTest.Y, LCTRSSort.INT);

    private static LCTRSRule rule(final TRSTerm right, final Set<TRSVariable> logical) {
        return new LCTRSRule(LCTRSRuleTest.F_X, right, LCTRSRule.TRUE, LCTRSRuleTest.SORTS, logical);
    }

    @Test
    public void constructorDerivesLogicalVariablesFromGuardAndRightHandSide() {
        final LCTRSRule rule = new LCTRSRule(
            LCTRSRuleTest.F_X,
            TRSTerm.createFunctionApplication(LCTRSRuleTest.F, LCTRSRuleTest.Y),
            TRSTerm.createFunctionApplication(FunctionSymbol.create("p", 1), LCTRSRuleTest.X),
            LCTRSRuleTest.SORTS);
        assertEquals(Set.of(LCTRSRuleTest.X, LCTRSRuleTest.Y), rule.logicalVariables());
    }

    @Test
    public void additionalLogicalVariablesAreKept() {
        final LCTRSRule rule = LCTRSRuleTest.rule(LCTRSRuleTest.A, Set.of(LCTRSRuleTest.X));
        assertEquals(Set.of(LCTRSRuleTest.X), rule.logicalVariables());
    }

    @Test
    public void logicalVariablesThatDoNotOccurAreDropped() {
        final LCTRSRule rule = LCTRSRuleTest.rule(LCTRSRuleTest.A, Set.of(LCTRSRuleTest.Y));
        assertEquals(Set.of(), rule.logicalVariables());
    }

    @Test(expected = IllegalArgumentException.class)
    public void freshVariablesMustBeLogical() {
        LCTRSRuleTest.rule(TRSTerm.createFunctionApplication(LCTRSRuleTest.F, LCTRSRuleTest.Y), Set.of());
    }

    @Test(expected = IllegalArgumentException.class)
    public void guardVariablesMustBeLogical() {
        final TRSTerm guard = TRSTerm.createFunctionApplication(FunctionSymbol.create("p", 1), LCTRSRuleTest.X);
        new LCTRSRule(LCTRSRuleTest.F_X, LCTRSRuleTest.A, guard, LCTRSRuleTest.SORTS, Set.of());
    }

    @Test(expected = IllegalArgumentException.class)
    public void logicalVariablesHaveTheorySorts() {
        new LCTRSRule(
            LCTRSRuleTest.F_X,
            LCTRSRuleTest.A,
            LCTRSRule.TRUE,
            Map.of(LCTRSRuleTest.X, LCTRSSort.uninterpreted("S")),
            Set.of(LCTRSRuleTest.X));
    }

    @Test
    public void logicalVariablesAreCopiedAndUnmodifiable() {
        final Set<TRSVariable> logical = new HashSet<>(Set.of(LCTRSRuleTest.X));
        final LCTRSRule rule = LCTRSRuleTest.rule(LCTRSRuleTest.A, logical);
        logical.clear();
        assertEquals(Set.of(LCTRSRuleTest.X), rule.logicalVariables());
        try {
            rule.logicalVariables().clear();
            fail("the logical variables can be modified");
        } catch (final UnsupportedOperationException e) {
            // expected
        }
    }

    @Test
    public void rulesWithOtherLogicalVariablesDiffer() {
        final LCTRSRule restricted = LCTRSRuleTest.rule(LCTRSRuleTest.A, Set.of(LCTRSRuleTest.X));
        final LCTRSRule unrestricted = LCTRSRuleTest.rule(LCTRSRuleTest.A, Set.of());
        assertNotEquals(restricted, unrestricted);
        assertEquals(restricted, LCTRSRuleTest.rule(LCTRSRuleTest.A, Set.of(LCTRSRuleTest.X)));
        assertEquals(2, new LinkedHashSet<>(List.of(restricted, unrestricted)).size());
    }

    @Test
    public void exportShowsLogicalVariablesThatAreNotInTheGuard() throws Exception {
        final LCTRSProblem problem = LctrsTesting.parse("""
            (format LCTRS)
            (theory Ints)
            (fun f (-> Int Int))
            (fun a Int)
            (rule (f x) a)
            """);
        final LCTRSRule unrestricted = problem.getRules().iterator().next();
        final LCTRSRule restricted = new LCTRSRule(
            unrestricted.left(),
            unrestricted.right(),
            unrestricted.guard(),
            unrestricted.variableSorts(),
            unrestricted.left().getVariables());
        final PLAIN_Util plain = new PLAIN_Util();
        assertEquals("f(x) -> a", unrestricted.export(plain, problem.getSignature()));
        assertEquals("f(x) -> a [x = x]", restricted.export(plain, problem.getSignature()));
    }

}

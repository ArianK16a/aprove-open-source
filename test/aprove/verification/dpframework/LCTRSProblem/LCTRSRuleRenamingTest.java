package aprove.verification.dpframework.LCTRSProblem;

import static org.junit.Assert.*;

import java.util.*;

import org.junit.*;

import aprove.verification.dpframework.BasicStructures.*;
import aprove.verification.dpframework.BasicStructures.Utility.FreshVarGenerator;

public class LCTRSRuleRenamingTest {

    @Test
    public void renamingPreservesAllPartsOfTheRule() throws Exception {
        final LCTRSRule rule = LctrsTesting.parse("""
            (format LCTRS)
            (theory Ints)
            (define-fun ignore ((i Int)) Bool true)
            (fun f (-> Int Bool Int Int))
            (rule (f x b y) (f z b y) :guard (and b (ignore x)))
            """).getRules().iterator().next();
        // x stays logical even though the expanded guard only mentions b.
        final Set<TRSVariable> reserved = new HashSet<>(rule.getVariables());
        reserved.add(TRSTerm.createVariable("x'"));
        final FreshVarGenerator generator = new FreshVarGenerator(reserved);
        final LCTRSRule renamed = rule.renameVariables(generator);
        assertTrue(Collections.disjoint(reserved, renamed.getVariables()));
        final TRSTerm x = renamed.left().getArgument(0);
        final TRSTerm b = renamed.left().getArgument(1);
        final TRSFunctionApplication right = (TRSFunctionApplication) renamed.right();
        assertEquals(b, right.getArgument(1));
        assertEquals(renamed.left().getArgument(2), right.getArgument(2));
        assertEquals(Set.of(b), renamed.guard().getVariables());
        assertEquals(Set.of(x, b, right.getArgument(0)), renamed.logicalVariables());
        assertEquals(LCTRSSort.BOOL, renamed.variableSorts().get(b));
        assertEquals(rule.getVariables().size(), renamed.getVariables().size());
        assertEquals(renamed, rule.renameVariables(generator));
    }

}

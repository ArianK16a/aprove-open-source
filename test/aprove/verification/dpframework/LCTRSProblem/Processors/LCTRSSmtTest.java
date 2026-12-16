package aprove.verification.dpframework.LCTRSProblem.Processors;

import static org.junit.Assert.*;

import java.util.*;

import org.junit.*;

import aprove.strategies.Abortions.*;
import aprove.verification.dpframework.BasicStructures.*;
import aprove.verification.dpframework.LCTRSProblem.*;
import aprove.verification.oldframework.Logic.*;

/**
 * {@link LCTRSSmt} with an injected solver: only <code>unsat</code> counts, the answers are cached, and the
 * budget only limits new calls.
 */
public class LCTRSSmtTest {

    private LCTRSRule positive;

    private LCTRSRule negative;

    private final List<String> scripts = new ArrayList<>();

    @Before
    public void parse() throws Exception {
        final LCTRSProblem lctrs = LctrsTesting.parse("""
            (format LCTRS)
            (theory Ints)
            (fun f (-> Int Int))
            (fun g (-> Int Int))
            (rule (f x) 0 :guard (> x 0))
            (rule (g x) 0 :guard (< x 0))
            """);
        this.positive = LctrsTesting.rule(lctrs.getRules(), "f");
        this.negative = LctrsTesting.rule(lctrs.getRules(), "g");
    }

    private LCTRSSmt smt(final int maxCalls, final YNM answer) throws Exception {
        final LCTRSSignature signature = LctrsTesting.parse("(format LCTRS)\n(theory Ints)").getSignature();
        return new LCTRSSmt(signature, 100, maxCalls, (script, aborter) -> {
            this.scripts.add(script);
            return answer;
        });
    }

    private boolean isUnsatisfiable(final LCTRSSmt smt, final LCTRSRule... rules) throws Exception {
        final Map<TRSVariable, LCTRSSort> sorts = new LinkedHashMap<>();
        for (final LCTRSRule rule : rules) {
            sorts.putAll(rule.variableSorts());
        }
        final List<TRSTerm> guards = new ArrayList<>();
        for (final LCTRSRule rule : rules) {
            guards.add(rule.guard());
        }
        return smt.areUnsatisfiable(List.of(new LCTRSSmt.Conjunction(guards, sorts)), AbortionFactory.create());
    }

    @Test
    public void onlyUnsatCounts() throws Exception {
        assertTrue(this.isUnsatisfiable(this.smt(10, YNM.NO), this.positive));
        assertFalse(this.isUnsatisfiable(this.smt(10, YNM.YES), this.positive));
        assertFalse(this.isUnsatisfiable(this.smt(10, YNM.MAYBE), this.positive));
        assertFalse(this.isUnsatisfiable(this.smt(10, null), this.positive));
    }

    @Test
    public void scriptSetsTheLogic() throws Exception {
        this.isUnsatisfiable(this.smt(10, YNM.NO), this.positive);
        final String script = this.scripts.get(0);
        assertTrue(script, script.contains("(set-logic QF_NIA)"));
        assertTrue(script, script.contains("(declare-const |x:Int| Int)"));
        assertTrue(script, script.contains("(and true (> |x:Int| 0))"));
    }

    /**
     * Z3 does not know <code>(_ divisible n)</code>, so it is written as <code>(= (mod x n) 0)</code>.
     */
    @Test
    public void divisibleBecomesModulo() throws Exception {
        final LCTRSProblem lctrs = LctrsTesting.parse("""
            (format LCTRS)
            (theory Ints)
            (define-fun even ((x Int)) Bool ((_ divisible 2) x))
            (fun f (-> Int Int))
            (rule (f x) 0 :guard (even x))
            """);
        final LCTRSSmt smt = new LCTRSSmt(lctrs.getSignature(), 100, 10, (script, aborter) -> {
            this.scripts.add(script);
            return YNM.MAYBE;
        });
        this.isUnsatisfiable(smt, LctrsTesting.rule(lctrs.getRules(), "f"));
        final String script = this.scripts.get(0);
        assertTrue(script, script.contains("(= (mod |x:Int| 2) 0)"));
        assertFalse(script, script.contains("divisible"));
    }

    @Test
    public void conjunctionsAreCheckedTogether() throws Exception {
        final LCTRSSmt smt = this.smt(10, YNM.NO);
        final List<LCTRSSmt.Conjunction> conjunctions = new ArrayList<>();
        for (final LCTRSRule rule : List.of(this.positive, this.negative)) {
            conjunctions.add(new LCTRSSmt.Conjunction(List.of(rule.guard()), rule.variableSorts()));
        }
        assertTrue(smt.areUnsatisfiable(conjunctions, AbortionFactory.create()));
        assertEquals(1, smt.getCalls());
        final String script = this.scripts.get(0);
        assertTrue(script, script.replaceAll("\\s+", " ").contains(
            "(assert (or false (and true (> |x:Int| 0)) (and true (< |x:Int| 0))))"));
    }

    @Test
    public void answersAreCached() throws Exception {
        final LCTRSSmt smt = this.smt(10, YNM.NO);
        assertTrue(this.isUnsatisfiable(smt, this.positive));
        assertTrue(this.isUnsatisfiable(smt, this.positive));
        assertEquals(1, this.scripts.size());
    }

    @Test
    public void budgetOnlyLimitsNewCalls() throws Exception {
        final LCTRSSmt smt = this.smt(1, YNM.NO);
        assertTrue(this.isUnsatisfiable(smt, this.positive));
        // no new call beyond the budget, but the cached answer is still used
        assertFalse(this.isUnsatisfiable(smt, this.negative));
        assertTrue(this.isUnsatisfiable(smt, this.positive));
        assertEquals(1, this.scripts.size());
    }

    @Test(expected = IllegalArgumentException.class)
    public void variablesNeedSorts() throws Exception {
        this.smt(10, YNM.NO).areUnsatisfiable(
            List.of(new LCTRSSmt.Conjunction(List.of(this.positive.guard()), Map.of())), AbortionFactory.create());
    }

}

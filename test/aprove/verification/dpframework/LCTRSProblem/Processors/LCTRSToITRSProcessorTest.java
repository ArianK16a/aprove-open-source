package aprove.verification.dpframework.LCTRSProblem.Processors;

import static org.junit.Assert.*;

import java.util.*;

import org.junit.*;

import aprove.input.Programs.ariTrs.*;
import aprove.test.*;
import aprove.verification.dpframework.*;
import aprove.verification.dpframework.BasicStructures.*;
import aprove.verification.dpframework.IDPProblem.*;
import aprove.verification.dpframework.IDPProblem.PfFunctions.PredefinedFunction.*;
import aprove.verification.dpframework.LCTRSProblem.*;
import aprove.verification.oldframework.BasicStructures.*;
import aprove.verification.oldframework.Logic.*;

/**
 * Every operation of Core and Ints becomes the pre-defined function of the ITRS with the same meaning;
 * the others are refused.
 */
public class LCTRSToITRSProcessorTest {

    @Before
    public void innermost() {
        // the conversion needs innermost rewriting
        CliOverrides.set(null, "innermost", null);
    }

    @After
    public void clearOverrides() {
        CliOverrides.clear();
    }

    private static Result convert(final String guard) throws Exception {
        final LCTRSProblem lctrs = LctrsTesting.parse("""
            (format LCTRS)
            (theory Ints)
            (fun f (-> Int Int Int))
            (rule (f x y) (f y x) :guard %s)
            """.formatted(guard));
        return LctrsTesting.process(new LCTRSToITRSProcessor(), lctrs);
    }

    /**
     * @return the names of the function symbols of the ITRS that the guard is converted to
     */
    private static Set<String> symbols(final String guard) throws Exception {
        final Result result = LCTRSToITRSProcessorTest.convert(guard);
        assertEquals(YNMImplication.SOUND, LctrsTesting.implication(result));
        final ITRSProblem itrs = (ITRSProblem) LctrsTesting.obligations(result).get(0);
        final Set<String> res = new TreeSet<>();
        for (final GeneralizedRule rule : itrs.getR()) {
            for (final FunctionSymbol f : rule.getFunctionSymbols()) {
                res.add(f.getName());
            }
        }
        return res;
    }

    private static void assertConverted(final String guard, final Func... expected) throws Exception {
        final Set<String> symbols = LCTRSToITRSProcessorTest.symbols(guard);
        for (final Func func : expected) {
            assertTrue(guard + " has no " + func + " in " + symbols, symbols.contains(func.getName()));
        }
    }

    @Test
    public void booleanConnectives() throws Exception {
        LCTRSToITRSProcessorTest.assertConverted("(not (> x 0))", Func.Lnot, Func.Gt);
        LCTRSToITRSProcessorTest.assertConverted("(and (> x 0) (> y 0))", Func.Land);
        LCTRSToITRSProcessorTest.assertConverted("(or (> x 0) (> y 0))", Func.Lor);
        LCTRSToITRSProcessorTest.assertConverted("(=> (> x 0) (> y 0))", Func.Lor, Func.Lnot);
        LCTRSToITRSProcessorTest.assertConverted("(xor (> x 0) (> y 0))", Func.Lnot, Func.Lor, Func.Land);
    }

    @Test
    public void equalityDependsOnTheSort() throws Exception {
        LCTRSToITRSProcessorTest.assertConverted("(= x y)", Func.Eq);
        LCTRSToITRSProcessorTest.assertConverted("(distinct x y)", Func.Neq);
        final Set<String> bool = LCTRSToITRSProcessorTest.symbols("(= (> x 0) (> y 0))");
        assertFalse(bool.contains(Func.Eq.getName()));
        assertTrue(bool.contains(Func.Lor.getName()));
        final Set<String> distinctBool = LCTRSToITRSProcessorTest.symbols("(distinct (> x 0) (> y 0))");
        assertFalse(distinctBool.contains(Func.Neq.getName()));
        assertTrue(distinctBool.contains(Func.Lnot.getName()));
    }

    @Test
    public void arithmetic() throws Exception {
        LCTRSToITRSProcessorTest.assertConverted("(> (- x) 0)", Func.UnaryMinus);
        LCTRSToITRSProcessorTest.assertConverted("(> (+ x 1) 0)", Func.Add);
        LCTRSToITRSProcessorTest.assertConverted("(> (- x 1) 0)", Func.Sub);
        LCTRSToITRSProcessorTest.assertConverted("(> (* x y) 0)", Func.Mul);
        LCTRSToITRSProcessorTest.assertConverted("(<= x y)", Func.Le);
        LCTRSToITRSProcessorTest.assertConverted("(< x y)", Func.Lt);
        LCTRSToITRSProcessorTest.assertConverted("(>= x y)", Func.Ge);
        LCTRSToITRSProcessorTest.assertConverted("(> x y)", Func.Gt);
    }

    @Test
    public void valuesBecomePredefinedConstants() throws Exception {
        final Set<String> symbols = LCTRSToITRSProcessorTest.symbols("(and (> x -3) true)");
        assertTrue(symbols.toString(), symbols.contains("-3"));
        assertTrue(symbols.toString(), symbols.contains("TRUE"));
    }

    @Test
    public void operationsWithoutCounterpartAreRefused() throws Exception {
        for (final String guard : List.of("(> (div x 2) 0)", "(> (mod x 2) 0)", "(> (abs x) 0)",
            "(> (ite (> x 0) x y) 0)", "((_ divisible 2) x)"))
        {
            assertFalse(guard, LctrsTesting.isSuccess(LCTRSToITRSProcessorTest.convert(guard)));
        }
        // the message has the name of the input, not the function symbol ite@Int
        final String message = LCTRSToITRSProcessorTest.convert("(> (ite (> x 0) x y) 0)").getStrategy().toString();
        assertTrue(message, message.contains("The theory symbol ite with 3 arguments is not supported."));
    }

    @Test
    public void definedSymbolsBelowTheRootAreRefused() throws Exception {
        final LCTRSProblem lctrs = LctrsTesting.parse("""
            (format LCTRS)
            (theory Ints)
            (fun f (-> Int Int))
            (fun h (-> Int Int))
            (rule (f x) x)
            (rule (h (f x)) (h (f x)))
            """);
        assertFalse(LctrsTesting.isSuccess(LctrsTesting.process(new LCTRSToITRSProcessor(), lctrs)));
    }

    /**
     * The encoding of the Boolean equality duplicates its arguments. A variadic xor is balanced by the
     * frontend and grows quadratically, explicitly nested equalities grow exponentially and are refused.
     */
    @Test
    public void largeBooleanConversionsAreRefused() throws Exception {
        LCTRSToITRSProcessorTest.assertConverted("(xor (> x 0) (> y 0) (> x y))", Func.Lnot, Func.Lor);
        LCTRSToITRSProcessorTest.assertConverted("(xor" + " (> x y)".repeat(30) + ")", Func.Lnot, Func.Lor);
        // with depth 5, the same shape is small enough
        assertTrue(LctrsTesting.isSuccess(LCTRSToITRSProcessorTest.convert(LCTRSToITRSProcessorTest.nested(5))));
        final int depth = 20;
        assertFalse(LctrsTesting.isSuccess(LCTRSToITRSProcessorTest.convert(LCTRSToITRSProcessorTest.nested(depth))));
        final LCTRSProblem rightHandSide = LctrsTesting.parse("""
            (format LCTRS)
            (theory Ints)
            (fun g (-> Bool Bool))
            (rule (g b) (g %s))
            """.formatted("(xor ".repeat(depth) + "b" + " b)".repeat(depth)));
        assertFalse(LctrsTesting.isSuccess(LctrsTesting.process(new LCTRSToITRSProcessor(), rightHandSide)));
    }

    /**
     * @return Boolean equalities nested depth times
     */
    private static String nested(final int depth) {
        return "(= ".repeat(depth) + "(> x 0)" + " (> y 0))".repeat(depth);
    }

    /**
     * The encoding of the conditions would turn such variables into fresh variables on the right-hand side,
     * which made IdpCand1FilterHeuristic throw a NullPointerException.
     */
    @Test
    public void variablesMissingOnTheLeftAreRefused() throws Exception {
        for (final String rule : List.of(
            "(rule a a :guard (= y 1))",
            "(rule (f x) (f x) :guard (= y 1))",
            "(rule (f x) (f y) :guard (> y x))"))
        {
            final LCTRSProblem lctrs = LctrsTesting.parse("""
                (format LCTRS)
                (theory Ints)
                (fun a Int)
                (fun f (-> Int Int))
                %s
                """.formatted(rule));
            assertFalse(rule, LctrsTesting.isSuccess(LctrsTesting.process(new LCTRSToITRSProcessor(), lctrs)));
        }
        LCTRSToITRSProcessorTest.assertConverted("(> x y)", Func.Gt);
    }

    /**
     * End to end with the default strategy: the conversion of a guard-only variable used to make
     * IdpCand1FilterHeuristic throw a NullPointerException.
     */
    @Test
    public void guardOnlyVariablesCauseNoProcessorErrors() throws Exception {
        final AproveRunner.Run run = AproveRunner.run(
            "(format LCTRS)\n(theory Ints)\n(fun a Int)\n(rule a a :guard (= y 1))\n", "ari", null, 10);
        assertEquals(run.toString(), 0, run.exitStatus());
        assertEquals(run.toString(), List.of(), run.processorErrors());
    }

    /**
     * Non-terminating LCTRSs for the cases of the simulation argument of {@link LCTRSToITRSProcessor}, run end
     * to end with innermost rewriting. The conversion is only sound, so none of them may be proved
     * terminating.
     */
    @Test
    public void nonterminatingExamplesAreNotProved() throws Exception {
        final Map<String, String> examples = new LinkedHashMap<>();
        // the two occurrences of x get the same normal form
        examples.put("nonlinear pattern", """
            (fun f (-> Int Int Int))
            (rule (f x x) (f x x))
            """);
        // h(0) is a normal form of the LCTRS and a stuck Cond_h(FALSE, 0) of the ITRS, both match y
        examples.put("stuck conditional application", """
            (fun f (-> Int Int))
            (fun g (-> Int Int))
            (fun h (-> Int Int))
            (rule (h x) 0 :guard (> x 0))
            (rule (f x) (g (h x)))
            (rule (g y) (f 0))
            """);
        // the ground normal forms of S are h(n) with n <= 0, stuck terms Cond_h(FALSE, n) of the ITRS, so a ground
        // loop needs the pattern f(g(x), x) to match two copies of the same stuck term
        examples.put("nonlinear pattern with a stuck conditional application", """
            (sort S)
            (fun h (-> Int S))
            (fun g (-> S S))
            (fun f (-> S S Int))
            (rule (h x) (h (- x 1)) :guard (> x 0))
            (rule (f (g x) x) (f (g x) x))
            """);
        // x is a logical variable although the expanded guard is true
        examples.put("guard that disappeared", """
            (define-fun ok ((x Int)) Bool true)
            (fun f (-> Int Int))
            (rule (f x) (f x) :guard (ok x))
            """);
        // the ITRS evaluates (> x 0) || b although b may be no value
        examples.put("short-circuiting", """
            (fun f (-> Int Bool Int))
            (rule (f x b) (f x b) :guard (or (> x 0) b))
            """);
        for (final Map.Entry<String, String> example : examples.entrySet()) {
            final AproveRunner.Run run = AproveRunner.run(
                "(format LCTRS)\n(theory Ints)\n" + example.getValue(),
                "ari",
                null,
                5,
                "--rewrite-strategy",
                "innermost");
            final String message = example.getKey() + "\n" + run;
            assertEquals(message, 0, run.exitStatus());
            assertTrue(message, run.output().contains("LCTRSToITRSProof"));
            assertFalse(message, run.output().startsWith("YES"));
            assertEquals(message, List.of(), run.processorErrors());
        }
    }

    /**
     * The reals are refused even if the rules only use integers: the ITRS would not have their sort.
     */
    @Test
    public void otherTheoriesAreRefused() throws Exception {
        for (final String theoryAndRule : List.of(
            "(theory Reals)\n(fun f (-> Real Real))\n(rule (f x) (f (- x 1.0)) :guard (> x 0.0))",
            "(theory Reals_Ints)\n(fun f (-> Int Int))\n(rule (f x) (f (- x 1)) :guard (> x 0))"))
        {
            final LCTRSProblem lctrs = LctrsTesting.parse("(format LCTRS)\n" + theoryAndRule + "\n");
            assertFalse(
                theoryAndRule,
                LctrsTesting.isSuccess(LctrsTesting.process(new LCTRSToITRSProcessor(), lctrs)));
        }
    }

}

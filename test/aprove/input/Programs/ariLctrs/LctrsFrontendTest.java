package aprove.input.Programs.ariLctrs;

import static org.junit.Assert.*;

import java.util.*;

import org.junit.*;

import aprove.input.Utility.*;
import aprove.verification.dpframework.BasicStructures.*;
import aprove.verification.dpframework.LCTRSProblem.*;
import aprove.verification.oldframework.BasicStructures.*;

/**
 * The supported subset of the ARI format (see {@link LctrsBuilder}): name resolution, sort inference and
 * the constructs that are rejected.
 */
public class LctrsFrontendTest {

    private static final String HEADER = """
        (format LCTRS)
        (theory Ints)
        (fun f (-> Int Int))
        """;

    private static LCTRSRule onlyRule(final String ari) throws Exception {
        final Collection<LCTRSRule> rules = LctrsTesting.parse(ari).getRules();
        assertEquals(1, rules.size());
        return rules.iterator().next();
    }

    private static String onlyError(final String ari) throws Exception {
        final List<String> errors = LctrsTesting.errors(ari);
        assertEquals(errors.toString(), 1, errors.size());
        return errors.get(0);
    }

    private static Set<String> symbolNames(final TRSTerm term) {
        final Set<String> res = new TreeSet<>();
        for (final FunctionSymbol f : term.getFunctionSymbols()) {
            res.add(f.getName());
        }
        return res;
    }

    // ---------------------------------------------------------------------------------------------------
    // the standard and the theories
    // ---------------------------------------------------------------------------------------------------

    @Test
    public void omittedStandardIs26() throws Exception {
        LctrsTesting.parse(LctrsFrontendTest.HEADER + "(rule (f x) x)");
    }

    @Test
    public void standard26() throws Exception {
        LctrsTesting.parse("(format LCTRS :smtlib 2.6)\n(theory Ints)\n(fun f (-> Int Int))\n(rule (f x) x)");
    }

    @Test
    public void otherStandardsAreUnsupported() throws Exception {
        final String error =
            LctrsFrontendTest.onlyError("(format LCTRS :smtlib 9.9)\n(theory Ints)\n(fun f (-> Int Int))\n(rule (f x) x)");
        assertTrue(error, error.startsWith("Unsupported: the SMT-LIB standard 9.9"));
    }

    @Test
    public void bitVectorsAreUnsupported() throws Exception {
        assertEquals(
            "Unsupported: the theory FixedSizeBitVectors.",
            LctrsFrontendTest.onlyError("(format LCTRS)\n(theory FixedSizeBitVectors)\n(fun c Bool)"));
    }

    @Test
    public void unknownTheory() throws Exception {
        final String error = LctrsFrontendTest.onlyError("(format LCTRS)\n(theory Strings)\n(fun c Bool)");
        assertTrue(error, error.contains("does not exist"));
    }

    @Test
    public void indexedSortsAreUnsupported() throws Exception {
        assertEquals(
            "Unsupported: the indexed sort (_ BitVec 8).",
            LctrsFrontendTest.onlyError("(format LCTRS)\n(theory Ints)\n(fun g (-> (_ BitVec 8) Int))"));
        // the parentheses make it an indexed sort, even with only one part
        assertEquals(
            "Unsupported: the indexed sort (_ Int).",
            LctrsFrontendTest.onlyError("(format LCTRS)\n(theory Ints)\n(fun a (_ Int))"));
    }

    @Test
    public void declarationsComeInTheOrderOfTheFormat() throws Exception {
        // x would be a variable in the rule and a constant of the signature
        final ParseError error = LctrsFrontendTest.onlyParseError(
            "(format LCTRS)\n(theory Ints)\n(fun a Int)\n(rule a x)\n(fun x Int)");
        assertEquals("The declarations must come in the order theory, define-fun, sort, fun, entrypoint, rule, "
            + "but this fun comes after a rule.", error.getMessage());
        assertEquals(5, error.getLine());
        assertTrue(LctrsFrontendTest.onlyError("(format LCTRS)\n(theory Ints)\n(fun a Int)\n(theory Reals)")
            .endsWith("but this theory comes after a fun."));
        assertTrue(LctrsFrontendTest.onlyError(
            "(format LCTRS)\n(theory Ints)\n(fun a Int)\n(define-fun ok ((x Int)) Bool (> x 0))")
            .endsWith("but this define-fun comes after a fun."));
        assertTrue(LctrsFrontendTest.onlyError(
            "(format LCTRS)\n(theory Ints)\n(fun a Int)\n(rule a 0)\n(entrypoint a)")
            .endsWith("but this entrypoint comes after a rule."));
        // each kind may repeat
        LctrsTesting.parse("(format LCTRS)\n(theory Ints)\n(sort S)\n(sort T)\n(fun a S)\n(fun b T)\n"
            + "(entrypoint a)\n(rule a a)\n(rule b b)");
    }

    @Test
    public void aParameterCanHaveTheNameOfALaterSymbol() throws Exception {
        // x is a variable in the definition and a constant in the rule
        final LCTRSRule rule = LctrsFrontendTest.onlyRule("(format LCTRS)\n(theory Ints)\n"
            + "(define-fun pos ((x Int)) Bool (> x 0))\n(fun x Int)\n(fun f (-> Int Int))\n"
            + "(rule (f y) x :guard (pos y))");
        assertFalse(rule.right().isVariable());
        assertEquals(Set.of(TRSTerm.createVariable("y")), rule.variableSorts().keySet());
    }

    @Test
    public void quantifiersAreUnsupported() throws Exception {
        final String error = LctrsFrontendTest.onlyError(
            LctrsFrontendTest.HEADER + "(rule (f x) x :guard (exists ((y Int)) (= x y)))");
        assertTrue(error, error.startsWith("Unsupported: quantifiers"));
    }

    // ---------------------------------------------------------------------------------------------------
    // variadic theory symbols
    // ---------------------------------------------------------------------------------------------------

    @Test
    public void chainableInGuard() throws Exception {
        final LCTRSRule chained = LctrsFrontendTest.onlyRule(
            LctrsFrontendTest.HEADER + "(rule (f x) (f (+ x 1)) :guard (< 0 x y 10))");
        final LCTRSRule explicit = LctrsFrontendTest.onlyRule(
            LctrsFrontendTest.HEADER + "(rule (f x) (f (+ x 1)) :guard (and (and (< 0 x) (< x y)) (< y 10)))");
        assertEquals(explicit, chained);
    }

    @Test
    public void pairwiseAndLeftAssociativeInGuard() throws Exception {
        final LCTRSRule variadic = LctrsFrontendTest.onlyRule(
            LctrsFrontendTest.HEADER + "(rule (f x) (f y) :guard (and (distinct x y 0) (= y (+ x 1 2))))");
        final LCTRSRule explicit = LctrsFrontendTest.onlyRule(LctrsFrontendTest.HEADER
            + "(rule (f x) (f y) :guard (and (and (and (distinct x y) (distinct x 0)) (distinct y 0))"
            + " (= y (+ (+ x 1) 2))))");
        assertEquals(explicit, variadic);
    }

    @Test
    public void rightAssociativeImplicationInGuard() throws Exception {
        final LCTRSRule variadic = LctrsFrontendTest.onlyRule(
            LctrsFrontendTest.HEADER + "(rule (f x) x :guard (=> (> x 0) (> x 1) (> x 2)))");
        final LCTRSRule explicit = LctrsFrontendTest.onlyRule(
            LctrsFrontendTest.HEADER + "(rule (f x) x :guard (=> (> x 0) (=> (> x 1) (> x 2))))");
        assertEquals(explicit, variadic);
    }

    @Test
    public void associativeSymbolsAndConjunctionsAreBalanced() throws Exception {
        final LCTRSRule variadic = LctrsFrontendTest.onlyRule(
            LctrsFrontendTest.HEADER + "(rule (f x) x :guard (and (> x 0) (> x 1) (> x 2) (> x 3)))");
        final LCTRSRule explicit = LctrsFrontendTest.onlyRule(LctrsFrontendTest.HEADER
            + "(rule (f x) x :guard (and (and (> x 0) (> x 1)) (and (> x 2) (> x 3))))");
        assertEquals(explicit, variadic);
        // 4,950 comparisons, which used to exhaust the stack as a left-nested conjunction
        final LCTRSRule distinct = LctrsFrontendTest.onlyRule(
            LctrsFrontendTest.HEADER + "(rule (f x) x :guard (distinct " + LctrsFrontendTest.numerals(100) + "))");
        assertTrue(LctrsFrontendTest.depth(distinct.guard()) <= 15);
    }

    @Test(timeout = 5000)
    public void expansionsAreLimitedInSize() throws Exception {
        // 44,850 comparisons with 179,399 symbols in all
        final ParseError error = LctrsFrontendTest.onlyParseError(
            LctrsFrontendTest.HEADER + "(rule (f x) x\n  :guard (distinct " + LctrsFrontendTest.numerals(300) + "))");
        assertEquals("The expansion of the variadic symbol distinct has more than 100000 symbols.", error.getMessage());
        assertEquals(5, error.getLine());
        assertEquals(9, error.getColumn());
        // 200 million comparisons, so the expansion has to stop early
        assertEquals(error.getMessage(), LctrsFrontendTest.onlyError(
            LctrsFrontendTest.HEADER + "(rule (f x) x :guard (distinct " + LctrsFrontendTest.numerals(20000) + "))"));
        // every chain doubles its inner argument
        assertEquals(
            "The expansion of the variadic symbol = has more than 100000 symbols.",
            LctrsFrontendTest.onlyError(LctrsFrontendTest.HEADER
                + "(rule (f x) x :guard " + "(= true ".repeat(20) + "true" + " true)".repeat(20) + ")"));
    }

    @Test
    public void nestingDepthIsLimited() throws Exception {
        final String nested = "(+ ".repeat(RawTerm.MAX_NESTING_DEPTH - 1) + "x" + " 1)".repeat(
            RawTerm.MAX_NESTING_DEPTH - 1);
        // the guard (> nested 0) has the maximal depth
        LctrsTesting.parse(LctrsFrontendTest.HEADER + "(rule (f x) x :guard (> " + nested + " 0))");
        final ParseError error = LctrsFrontendTest.onlyParseError(
            LctrsFrontendTest.HEADER + "(rule (f x) x :guard (> (+ " + nested + " 1) 0))");
        assertEquals("The term exceeds the supported nesting depth of 1000.", error.getMessage());
        assertEquals(4, error.getLine());
        // the columns count from 0: the innermost parenthesis of nested is the 1001st
        assertEquals(27 + 3 * (RawTerm.MAX_NESTING_DEPTH - 2), error.getColumn());
    }

    @Test(timeout = 5000)
    public void sharedArgumentsCountTowardsTheExpansionBudget() throws Exception {
        final String header = """
            (format LCTRS)
            (theory Core)
            (define-fun dup ((x Bool)) Bool (and x x))
            (fun f (-> Bool Bool))
            """;
        // Only 32 applications in the input, but over four billion leaves after substitution.
        final String guard = "(dup ".repeat(32) + "b" + ")".repeat(32);
        final ParseError error = LctrsFrontendTest.onlyParseError(header + "(rule (f b) b :guard " + guard + ")");
        assertEquals("With the definitions replaced by their bodies, the term has more than 100000 symbols.",
            error.getMessage());
    }

    /**
     * Each definition is nested less deeply than the limit, but composing them is not.
     */
    @Test
    public void expandedDefinitionsAreLimitedInDepth() throws Exception {
        final String definitions = "(format LCTRS)\n(theory Ints)\n"
            + "(define-fun d0 ((x Int)) Int " + "(+ ".repeat(300) + "x" + " 1)".repeat(300) + ")\n"
            + "(define-fun d1 ((x Int)) Int (d0 (d0 x)))\n";
        final String rules = "(fun f (-> Int Int))\n(rule (f x) (f (- x 1)) :guard (> (d1 x) 0))\n";
        final LCTRSRule rule = LctrsFrontendTest.onlyRule(definitions + rules);
        assertTrue(rule.guard().getDepth() > 600);
        final ParseError inDefinition = LctrsFrontendTest.onlyParseError(
            definitions + "(define-fun d2 ((x Int)) Int (d1 (d1 x)))\n" + rules);
        assertEquals(
            "In the definition of d2: With the definitions replaced by their bodies, the term exceeds the "
                + "supported nesting depth of 1000.",
            inDefinition.getMessage());
        assertEquals(5, inDefinition.getLine());
        final ParseError inGuard = LctrsFrontendTest.onlyParseError(
            definitions + "(fun f (-> Int Int))\n(rule (f x) (f (- x 1)) :guard (> (d1 (d1 x)) 0))\n");
        assertEquals(
            "With the definitions replaced by their bodies, the term exceeds the supported nesting depth of 1000.",
            inGuard.getMessage());
        assertEquals(6, inGuard.getLine());
    }

    @Test
    public void nonAssociativeExpansionIsLimitedInDepth() throws Exception {
        final ParseError error = LctrsFrontendTest.onlyParseError(
            LctrsFrontendTest.HEADER + "(rule (f x) x :guard (> (-" + " x".repeat(1500) + ") 0))");
        assertEquals("The term exceeds the supported nesting depth of 1000.", error.getMessage());
        assertEquals(4, error.getLine());
        assertEquals(24, error.getColumn());
    }

    private static String numerals(final int n) {
        final StringBuilder res = new StringBuilder();
        for (int i = 0; i < n; i++) {
            res.append(i == 0 ? "" : " ").append(i);
        }
        return res.toString();
    }

    private static int depth(final TRSTerm term) {
        int res = 0;
        if (!term.isVariable()) {
            for (final TRSTerm arg : ((TRSFunctionApplication) term).getArguments()) {
                res = Math.max(res, LctrsFrontendTest.depth(arg) + 1);
            }
        }
        return res;
    }

    private static ParseError onlyParseError(final String ari) throws Exception {
        final List<ParseError> errors = new ArrayList<>();
        LctrsTesting.translate(ari).getErrors().forEach(errors::add);
        assertEquals(errors.toString(), 1, errors.size());
        return errors.get(0);
    }

    @Test
    public void variadicInDefinition() throws Exception {
        LctrsTesting.parse("(format LCTRS)\n(theory Ints)\n"
            + "(define-fun sum3 ((a Int) (b Int) (c Int)) Int (+ a b c))\n"
            + "(fun f (-> Int Int))\n"
            + "(rule (f x) x :guard (> (sum3 x x x) 0))");
    }

    @Test
    public void variadicInRuleSideIsRejected() throws Exception {
        final var translator =
            LctrsTesting.translate(LctrsFrontendTest.HEADER + "(rule (f x)\n  (f (+ x 1 2)))");
        final List<ParseError> errors = new ArrayList<>();
        translator.getErrors().forEach(errors::add);
        assertEquals(1, errors.size());
        final ParseError error = errors.get(0);
        assertTrue(error.getMessage(), error.getMessage().contains("only variadic in guards and definitions"));
        assertEquals(5, error.getLine());
        assertEquals(5, error.getColumn());
    }

    // ---------------------------------------------------------------------------------------------------
    // definitions
    // ---------------------------------------------------------------------------------------------------

    @Test
    public void definedSymbolInRuleSideIsUnsupported() throws Exception {
        final String error = LctrsFrontendTest.onlyError("(format LCTRS)\n(theory Ints)\n"
            + "(define-fun inc ((a Int)) Int (+ a 1))\n(fun f (-> Int Int))\n(rule (f x) (f (inc x)))");
        assertTrue(error, error.startsWith("Unsupported: the defined symbol inc"));
    }

    @Test
    public void termSymbolInGuardIsRejected() throws Exception {
        final String error =
            LctrsFrontendTest.onlyError(LctrsFrontendTest.HEADER + "(rule (f x) x :guard (= (f x) 0))");
        assertTrue(error, error.contains("must be logical terms"));
    }

    @Test
    public void definitionWithUnknownIdentifier() throws Exception {
        final String error = LctrsFrontendTest.onlyError(
            "(format LCTRS)\n(theory Ints)\n(define-fun pos ((a Int)) Bool (> b 0))");
        assertTrue(error, error.startsWith("In the definition of pos: ") && error.contains("[b]"));
    }

    // ---------------------------------------------------------------------------------------------------
    // overloads and sort inference
    // ---------------------------------------------------------------------------------------------------

    @Test
    public void equalityIsResolvedByTheSorts() throws Exception {
        final LCTRSRule rule = LctrsFrontendTest.onlyRule("""
            (format LCTRS)
            (theory Ints)
            (fun g (-> Int Bool Int))
            (rule (g x p) x :guard (and (= x 0) (= p true)))
            """);
        final Set<String> names = LctrsFrontendTest.symbolNames(rule.guard());
        assertTrue(names.toString(), names.containsAll(Set.of("=@Int", "=@Bool")));
        assertEquals(LCTRSSort.BOOL, rule.variableSorts().get(TRSTerm.createVariable("p")));
    }

    @Test
    public void numeralsAreRealsInTheoryReals() throws Exception {
        final LCTRSRule rule = LctrsFrontendTest.onlyRule("""
            (format LCTRS)
            (theory Reals)
            (fun h (-> Real Real))
            (rule (h x) (h (+ x 1)) :guard (> x 0.5))
            """);
        assertEquals(LCTRSSort.REAL, rule.variableSorts().get(TRSTerm.createVariable("x")));
    }

    @Test
    public void sortsAreInferredUntilNothingChanges() throws Exception {
        // y gets its sort from z, which gets its sort from x in the next conjunct
        final LCTRSRule rule = LctrsFrontendTest.onlyRule(
            LctrsFrontendTest.HEADER + "(rule (f x) x :guard (and (= y z) (= z x)))");
        assertEquals(LCTRSSort.INT, rule.variableSorts().get(TRSTerm.createVariable("y")));
        assertEquals(Set.of("x", "y", "z"), LctrsTesting.names(rule.logicalVariables()));
    }

    @Test
    public void sortThatCannotBeInferred() throws Exception {
        final List<String> errors =
            LctrsTesting.errors(LctrsFrontendTest.HEADER + "(rule (f x) x :guard (= y z))");
        assertTrue(errors.toString(), errors.stream().allMatch(e -> e.contains("cannot be inferred")));
    }

    @Test
    public void declaredSortsAreUsed() throws Exception {
        final LCTRSRule rule = LctrsFrontendTest.onlyRule("""
            (format LCTRS)
            (theory Ints)
            (fun f (-> Int Int))
            (rule (f x) x :guard (= y z) :var ((y Int) (z Int)))
            """);
        assertEquals(LCTRSSort.INT, rule.variableSorts().get(TRSTerm.createVariable("z")));
    }

    @Test
    public void illSortedTerm() throws Exception {
        final String error = LctrsFrontendTest.onlyError(LctrsFrontendTest.HEADER + "(rule (f x) (f true))");
        assertTrue(error, error.contains("true has the sort Bool, but Int is expected"));
    }

    @Test
    public void logicalVariableOfUninterpretedSort() throws Exception {
        final String error = LctrsFrontendTest.onlyError("""
            (format LCTRS)
            (theory Ints)
            (sort S)
            (fun g (-> S S))
            (rule (g x) y :var ((y S)))
            """);
        assertTrue(error, error.contains("must have a theory sort"));
    }

    @Test
    public void indexedOperationIsRegistered() throws Exception {
        final LCTRSProblem problem =
            LctrsTesting.parse(LctrsFrontendTest.HEADER + "(rule (f x) x :guard ((_ divisible 3) x))");
        final LCTRSSignature signature = problem.getSignature();
        final FunctionSymbol divisible = problem.getRules().iterator().next().guard().getFunctionSymbols().stream()
            .filter(s -> s.getName().contains("divisible")).findAny().orElseThrow();
        assertNotNull(signature.getTheoryOp(divisible));
        assertEquals(1, signature.indexedOps().size());
    }

}

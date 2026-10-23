package aprove.verification.dpframework.LCTRSProblem;

import static org.junit.Assert.*;

import java.math.*;
import java.util.*;

import org.junit.*;

import aprove.verification.dpframework.LCTRSProblem.LCTRSTheoryOp.*;
import aprove.verification.dpframework.LCTRSProblem.Processors.*;
import aprove.verification.oldframework.BasicStructures.*;

/**
 * The function symbols of the theory operations and values are classified by lookup, not by their names.
 */
public class LCTRSBackgroundTheoryTest {

    private static final LCTRSBackgroundTheory INTS = LCTRSBackgroundTheory.of(List.of(LCTRSTheory.INTS));

    private static final LCTRSBackgroundTheory REALS = LCTRSBackgroundTheory.of(List.of(LCTRSTheory.REALS));

    @Test
    public void tableHasTheOperationsOfTheDeclaredTheories() {
        final LCTRSTheoryOp addInt = LCTRSTheoryOp.of(Kind.ADD, LCTRSSort.INT);
        assertEquals(addInt, LCTRSBackgroundTheoryTest.INTS.getOp(addInt.symbol()));
        assertEquals(addInt, LCTRSBackgroundTheoryTest.INTS.getOp(FunctionSymbol.create("+@Int", 2)));
        assertNull(LCTRSBackgroundTheoryTest.INTS.getOp(LCTRSTheoryOp.of(Kind.ADD, LCTRSSort.REAL).symbol()));
        assertNull(LCTRSBackgroundTheoryTest.REALS.getOp(addInt.symbol()));
        // Core is always there, and equality exists on every theory sort
        assertNotNull(LCTRSBackgroundTheoryTest.INTS.getOp(LCTRSTheoryOp.of(Kind.AND).symbol()));
        assertNotNull(LCTRSBackgroundTheoryTest.INTS.getOp(LCTRSTheoryOp.of(Kind.EQUAL, LCTRSSort.BOOL).symbol()));
        assertNotNull(LCTRSBackgroundTheoryTest.INTS.getOp(LCTRSTheoryOp.of(Kind.EQUAL, LCTRSSort.INT).symbol()));
        assertNull(LCTRSBackgroundTheoryTest.INTS.getOp(LCTRSTheoryOp.of(Kind.EQUAL, LCTRSSort.REAL).symbol()));
        // the same name with another arity is another symbol
        assertEquals(Kind.NEGATE, LCTRSBackgroundTheoryTest.INTS.getOp(FunctionSymbol.create("-@Int", 1)).kind());
        assertEquals(Kind.SUBTRACT, LCTRSBackgroundTheoryTest.INTS.getOp(FunctionSymbol.create("-@Int", 2)).kind());
        // names of SMT-LIB and of term symbols are no operations
        assertNull(LCTRSBackgroundTheoryTest.INTS.getOp(FunctionSymbol.create("+", 2)));
        assertNull(LCTRSBackgroundTheoryTest.INTS.getOp(FunctionSymbol.create("f", 1)));
    }

    @Test
    public void indexedOperationsAreNotInTheTable() {
        final LCTRSTheoryOp divisible = LCTRSTheoryOp.divisible(BigInteger.TWO);
        assertNull(LCTRSBackgroundTheoryTest.INTS.getOp(divisible.symbol()));
        for (final LCTRSTheoryOp op : LCTRSBackgroundTheoryTest.INTS.getOps().values()) {
            assertNull(op.index());
            assertEquals(op, LCTRSBackgroundTheoryTest.INTS.getOp(op.symbol()));
        }
    }

    @Test
    public void valuesAreRecognizedByTheirNames() {
        assertEquals(
            new LCTRSValue.IntValue(BigInteger.valueOf(-3)),
            LCTRSBackgroundTheoryTest.INTS.getValue(FunctionSymbol.create("-3", 0)));
        assertEquals(
            new LCTRSValue.BoolValue(true),
            LCTRSBackgroundTheoryTest.INTS.getValue(FunctionSymbol.create("true", 0)));
        assertNull(LCTRSBackgroundTheoryTest.INTS.getValue(FunctionSymbol.create("0.5", 0)));
        assertNotNull(LCTRSBackgroundTheoryTest.REALS.getValue(FunctionSymbol.create("0.5", 0)));
        assertNull(LCTRSBackgroundTheoryTest.INTS.getValue(FunctionSymbol.create("007", 0)));
        assertNull(LCTRSBackgroundTheoryTest.INTS.getValue(FunctionSymbol.create("3", 1)));
    }

    @Test
    public void indexedOperationsMustBeRegistered() {
        final LCTRSTheoryOp divisible = LCTRSTheoryOp.divisible(BigInteger.TWO);
        final LCTRSSignature signature = new LCTRSSignature(LCTRSBackgroundTheoryTest.INTS);
        assertNull(signature.getTheoryOp(divisible.symbol()));
        try {
            signature.symbol(divisible);
            fail("an unregistered indexed operation has a symbol");
        } catch (final IllegalArgumentException e) {
            // expected
        }
        final LCTRSSignature registered =
            new LCTRSSignature(
                LCTRSBackgroundTheoryTest.INTS, Set.of(), Map.of(), Map.of(divisible.symbol(), divisible));
        assertEquals(divisible, registered.getTheoryOp(divisible.symbol()));
        assertEquals(divisible.symbol(), registered.symbol(divisible));
    }

    @Test
    public void extendingASignatureKeepsTheIndexedOperations() {
        final LCTRSTheoryOp divisible = LCTRSTheoryOp.divisible(BigInteger.TWO);
        final LCTRSSignature signature =
            new LCTRSSignature(
                LCTRSBackgroundTheoryTest.INTS, Set.of(), Map.of(), Map.of(divisible.symbol(), divisible));
        final LCTRSSignature extended = signature.extend(
            List.of(LCTRSSort.uninterpreted("S")),
            Map.of(FunctionSymbol.create("f", 1), new LCTRSSortDeclaration(List.of(LCTRSSort.INT), LCTRSSort.INT)));
        assertEquals(divisible, extended.getTheoryOp(divisible.symbol()));
        assertTrue(extended.isTermSymbol(FunctionSymbol.create("f", 1)));
    }

    @Test(expected = IllegalArgumentException.class)
    public void termSymbolsCannotHaveTheNameOfAnOperation() {
        new LCTRSSignature(LCTRSBackgroundTheoryTest.INTS).extend(
            List.of(),
            Map.of(
                FunctionSymbol.create("+@Int", 2),
                new LCTRSSortDeclaration(List.of(LCTRSSort.INT, LCTRSSort.INT), LCTRSSort.INT)));
    }

    @Test
    public void divisibleInGuardsSurvivesTheDependencyPairs() throws Exception {
        final LCTRSProblem lctrs = LctrsTesting.parse("""
            (format LCTRS)
            (theory Ints)
            (define-fun even ((z Int)) Bool ((_ divisible 2) z))
            (fun f (-> Int Int))
            (rule (f x) (f (- x 2)) :guard (and (> x 0) (even x)))
            """);
        final LCTRSTheoryOp divisible = LCTRSTheoryOp.divisible(BigInteger.TWO);
        assertEquals(divisible, lctrs.getSignature().getTheoryOp(divisible.symbol()));
        final LCTRSDPProblem dp = (LCTRSDPProblem) LctrsTesting.obligations(
            LctrsTesting.process(new LCTRSDependencyPairsProcessor(), lctrs)).get(0);
        assertEquals(divisible, dp.getSignature().getTheoryOp(divisible.symbol()));
    }

    @Test
    public void extendKeepsTheDeclarations() {
        final FunctionSymbol f = FunctionSymbol.create("f", 1);
        final LCTRSSortDeclaration intToInt = new LCTRSSortDeclaration(List.of(LCTRSSort.INT), LCTRSSort.INT);
        final LCTRSSignature signature =
            new LCTRSSignature(LCTRSBackgroundTheoryTest.INTS).extend(List.of(), Map.of(f, intToInt));
        assertEquals(intToInt, signature.extend(List.of(), Map.of(f, intToInt)).functions().get(f));
        try {
            signature.extend(List.of(), Map.of(f, new LCTRSSortDeclaration(List.of(LCTRSSort.BOOL), LCTRSSort.BOOL)));
            fail("extend replaced the declaration of f");
        } catch (final IllegalArgumentException e) {
            // expected
        }
    }

    @Test
    public void overloadsAreTheOperationsOfANameAndArity() {
        final LCTRSBackgroundTheory both = LCTRSBackgroundTheory.of(List.of(LCTRSTheory.REALS_INTS));
        assertEquals(
            List.of(LCTRSTheoryOp.of(Kind.NEGATE, LCTRSSort.INT), LCTRSTheoryOp.of(Kind.NEGATE, LCTRSSort.REAL)),
            both.overloads("-", 1));
        assertEquals(
            List.of(LCTRSTheoryOp.of(Kind.SUBTRACT, LCTRSSort.INT)),
            LCTRSBackgroundTheoryTest.INTS.overloads("-", 2));
        assertEquals(List.of(), LCTRSBackgroundTheoryTest.INTS.overloads("-", 3));
        assertEquals(List.of(), LCTRSBackgroundTheoryTest.INTS.overloads("/", 2));
        assertEquals(
            List.of(LCTRSTheoryOp.divisible(BigInteger.TWO)),
            LCTRSBackgroundTheoryTest.INTS.overloads("(_ divisible 2)", 1));
        assertEquals(List.of(), LCTRSBackgroundTheoryTest.REALS.overloads("(_ divisible 2)", 1));
        assertEquals(List.of(), LCTRSBackgroundTheoryTest.INTS.overloads("(_ divisible 0)", 1));
    }

    @Test
    public void operationNamesAreReserved() {
        assertTrue(LCTRSBackgroundTheoryTest.INTS.isOperationName("+"));
        assertTrue(LCTRSBackgroundTheoryTest.INTS.isOperationName("=@Int"));
        assertTrue(LCTRSBackgroundTheoryTest.INTS.isOperationName("abs"));
        assertFalse(LCTRSBackgroundTheoryTest.REALS.isOperationName("abs"));
        assertFalse(LCTRSBackgroundTheoryTest.INTS.isOperationName("f"));
    }

    @Test
    public void declarationsAreThoseOfSmtLib() {
        assertEquals(
            new LCTRSSortDeclaration(List.of(LCTRSSort.BOOL, LCTRSSort.REAL, LCTRSSort.REAL), LCTRSSort.REAL),
            LCTRSTheoryOp.of(Kind.ITE, LCTRSSort.REAL).declaration());
        assertEquals(
            new LCTRSSortDeclaration(List.of(LCTRSSort.INT, LCTRSSort.INT), LCTRSSort.BOOL),
            LCTRSTheoryOp.of(Kind.LESS, LCTRSSort.INT).declaration());
        assertEquals(
            new LCTRSSortDeclaration(List.of(LCTRSSort.REAL), LCTRSSort.INT),
            LCTRSTheoryOp.of(Kind.TO_INT).declaration());
        for (final LCTRSTheoryOp op : LCTRSBackgroundTheory.of(List.of(LCTRSTheory.REALS_INTS)).getOps().values()) {
            assertEquals(op.toString(), op.arity(), op.declaration().arity());
        }
    }

    @Test
    public void operationsNeedFittingSorts() {
        for (final Runnable invalid : List.<Runnable>of(
            () -> LCTRSTheoryOp.of(Kind.ADD, LCTRSSort.BOOL),
            () -> LCTRSTheoryOp.of(Kind.ADD),
            () -> LCTRSTheoryOp.of(Kind.NOT, LCTRSSort.BOOL),
            () -> LCTRSTheoryOp.of(Kind.EQUAL, LCTRSSort.uninterpreted("S")),
            () -> LCTRSTheoryOp.of(Kind.DIVISIBLE),
            () -> LCTRSTheoryOp.divisible(BigInteger.ZERO)))
        {
            try {
                invalid.run();
                fail("an operation with the wrong sort was created");
            } catch (final IllegalArgumentException e) {
                // expected
            }
        }
    }

}

package aprove.verification.dpframework.IDPProblem.PfFunctions;

import static org.junit.Assert.*;

import java.math.*;
import java.util.*;

import org.junit.*;

import aprove.verification.dpframework.BasicStructures.*;
import aprove.verification.dpframework.IDPProblem.PfFunctions.PredefinedFunction.*;
import aprove.verification.dpframework.IDPProblem.PfFunctions.domains.*;
import aprove.verification.oldframework.Algebra.GeneralPolynomials.Coefficients.*;
import immutables.*;

public class PfNeqTest {

    private static final PredefinedFunction<? extends Domain> NEQ =
        PredefinedSemanticsFactory.getFunction(
            Func.Neq,
            ImmutableCreator.create(List.of(DomainFactory.INTEGERS, DomainFactory.INTEGERS)));

    private static TRSTerm evaluate(final long a, final long b) {
        return PfNeqTest.NEQ.evaluate(ImmutableCreator.create(List.of(PfNeqTest.integer(a), PfNeqTest.integer(b))));
    }

    private static TRSFunctionApplication integer(final long value) {
        return PredefinedSemanticsFactory.getIntTerm(
            BigIntImmutable.create(BigInteger.valueOf(value)),
            DomainFactory.INTEGERS);
    }

    @Test
    public void isPfNeq() {
        assertTrue(PfNeqTest.NEQ instanceof PfNeq);
    }

    @Test
    public void differentValuesAreUnequal() {
        // the old implementation computed >, so 1 != 2 was false
        assertEquals(PredefinedSemanticsFactory.BOOLEAN_TERM_TRUE, PfNeqTest.evaluate(1, 2));
        assertEquals(PredefinedSemanticsFactory.BOOLEAN_TERM_TRUE, PfNeqTest.evaluate(2, 1));
        assertEquals(PredefinedSemanticsFactory.BOOLEAN_TERM_TRUE, PfNeqTest.evaluate(-3, 0));
    }

    @Test
    public void equalValuesAreNotUnequal() {
        assertEquals(PredefinedSemanticsFactory.BOOLEAN_TERM_FALSE, PfNeqTest.evaluate(0, 0));
        assertEquals(PredefinedSemanticsFactory.BOOLEAN_TERM_FALSE, PfNeqTest.evaluate(-7, -7));
    }

}

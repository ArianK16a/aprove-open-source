package aprove.verification.dpframework.LCTRSProblem;

import java.math.*;
import java.util.regex.*;

import immutables.*;

/**
 * A value of a theory sort, i.e. an element of the domain of the sort. In a term, a value is the constant
 * whose name is {@link #name()}. This name is canonical: two values are equal iff their names are equal,
 * so values can be compared syntactically, and {@link #parse} inverts it.
 *
 * <p>Values are typed: <code>1</code> is the integer one and <code>1.0</code> the real number one. A real
 * value is a rational number, since the calculations of the supported theories map rational numbers to
 * rational numbers (e.g. <code>1.0 / 3.0</code> to <code>1/3</code>).</p>
 */
public sealed interface LCTRSValue extends Immutable
    permits LCTRSValue.BoolValue, LCTRSValue.IntValue, LCTRSValue.RealValue
{

    LCTRSSort sort();

    /**
     * @return the canonical name: <code>true</code> or <code>false</code>; an integer like <code>-3</code>;
     * a real number with a finite decimal representation like <code>-0.25</code> or <code>2.0</code>, with
     * no trailing zero except the one of an integral number; any other real number as a reduced fraction
     * like <code>-1/3</code>
     */
    String name();

    /**
     * @return the value in SMT-LIB, which has no negative literals and no fractions
     */
    String toSmtLib();

    /**
     * @return the value with this canonical name or null if the name is no canonical name of a value
     */
    static LCTRSValue parse(final String name) {
        if (name.equals("true") || name.equals("false")) {
            return new BoolValue(name.equals("true"));
        }
        if (name.isEmpty() || name.charAt(0) != '-' && !Character.isDigit(name.charAt(0))) {
            return null;
        }
        final LCTRSValue res;
        if (Patterns.INTEGER.matcher(name).matches()) {
            res = new IntValue(new BigInteger(name));
        } else if (Patterns.DECIMAL.matcher(name).matches()) {
            res = RealValue.of(new BigDecimal(name));
        } else if (Patterns.FRACTION.matcher(name).matches()) {
            final int slash = name.indexOf('/');
            res = RealValue.of(new BigInteger(name.substring(0, slash)), new BigInteger(name.substring(slash + 1)));
        } else {
            return null;
        }
        return res.name().equals(name) ? res : null;
    }

    /**
     * The patterns of candidates for canonical names.
     */
    final class Patterns {

        private static final Pattern INTEGER = Pattern.compile("-?[0-9]+");

        private static final Pattern DECIMAL = Pattern.compile("-?[0-9]+\\.[0-9]+");

        private static final Pattern FRACTION = Pattern.compile("-?[0-9]+/[1-9][0-9]*");

        private Patterns() {
        }

    }

    /**
     * <code>true</code> or <code>false</code>.
     */
    record BoolValue(boolean value) implements LCTRSValue {

        @Override
        public LCTRSSort sort() {
            return LCTRSSort.BOOL;
        }

        @Override
        public String name() {
            return Boolean.toString(this.value);
        }

        @Override
        public String toSmtLib() {
            return this.name();
        }

    }

    /**
     * An integer.
     */
    record IntValue(BigInteger value) implements LCTRSValue {

        public static IntValue of(final long value) {
            return new IntValue(BigInteger.valueOf(value));
        }

        @Override
        public LCTRSSort sort() {
            return LCTRSSort.INT;
        }

        @Override
        public String name() {
            return this.value.toString();
        }

        @Override
        public String toSmtLib() {
            return this.value.signum() < 0 ? "(- " + this.value.negate() + ")" : this.name();
        }

    }

    /**
     * A rational number <code>numerator / denominator</code> where the fraction is reduced and the
     * denominator is positive; use {@link #of} to reduce it.
     */
    record RealValue(BigInteger numerator, BigInteger denominator) implements LCTRSValue {

        private static final BigInteger TWO = BigInteger.valueOf(2);

        private static final BigInteger FIVE = BigInteger.valueOf(5);

        public RealValue {
            if (denominator.signum() <= 0 || !numerator.gcd(denominator).equals(BigInteger.ONE)) {
                throw new IllegalArgumentException("The fraction " + numerator + "/" + denominator + " is not reduced.");
            }
        }

        public static RealValue of(final BigInteger numerator, final BigInteger denominator) {
            if (denominator.signum() == 0) {
                throw new ArithmeticException("Division by zero");
            }
            final BigInteger gcd = numerator.gcd(denominator);
            final BigInteger sign = BigInteger.valueOf(denominator.signum());
            return new RealValue(numerator.divide(gcd).multiply(sign), denominator.divide(gcd).multiply(sign));
        }

        public static RealValue of(final BigDecimal value) {
            return value.scale() <= 0
                ? RealValue.of(value.toBigIntegerExact(), BigInteger.ONE)
                : RealValue.of(value.unscaledValue(), BigInteger.TEN.pow(value.scale()));
        }

        /**
         * @return the decimal representation of this number or null if it has none
         */
        private BigDecimal toDecimal() {
            BigInteger rest = this.denominator;
            for (final BigInteger factor : new BigInteger[] {RealValue.TWO, RealValue.FIVE}) {
                while (rest.mod(factor).signum() == 0) {
                    rest = rest.divide(factor);
                }
            }
            if (!rest.equals(BigInteger.ONE)) {
                return null;
            }
            final BigDecimal res =
                new BigDecimal(this.numerator).divide(new BigDecimal(this.denominator)).stripTrailingZeros();
            return res.scale() <= 0 ? res.setScale(1) : res;
        }

        @Override
        public LCTRSSort sort() {
            return LCTRSSort.REAL;
        }

        @Override
        public String name() {
            final BigDecimal decimal = this.toDecimal();
            return decimal == null ? this.numerator + "/" + this.denominator : decimal.toPlainString();
        }

        @Override
        public String toSmtLib() {
            final BigDecimal decimal = this.toDecimal();
            final String abs =
                decimal == null
                    ? "(/ " + this.numerator.abs() + ".0 " + this.denominator + ".0)"
                    : decimal.abs().toPlainString();
            return this.numerator.signum() < 0 ? "(- " + abs + ")" : abs;
        }

    }

}

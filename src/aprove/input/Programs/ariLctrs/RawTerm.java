package aprove.input.Programs.ariLctrs;

import java.util.*;
import java.util.regex.*;

/**
 * A term of the input as it is written, before its identifiers are resolved: the parser cannot tell a
 * variable from a constant or an overloaded theory symbol, so {@link LctrsResolver} classifies the names
 * using the declarations.
 *
 * @param name the identifier at the root; for an indexed identifier the whole name, like
 * <code>(_ divisible 2)</code>
 * @param arguments the arguments, empty for an identifier without arguments
 * @param line the line of the term in the input
 * @param column the column of the term in the input
 */
public record RawTerm(String name, List<RawTerm> arguments, int line, int column) {

    /**
     * The deepest nesting of terms that is supported. The default stack of the JVM suffices for it, and it
     * is about twice the deepest nesting in the benchmark collections (508).
     */
    public static final int MAX_NESTING_DEPTH = 1000;

    /** The literals of numbers: numerals and decimals, with a sign for negative numbers. */
    private static final Pattern NUMBER_LITERAL = Pattern.compile("-?[0-9]+(\\.[0-9]+)?");

    static boolean isNumberLiteral(final String name) {
        // most names are variables, so the first character usually saves the matcher
        return !name.isEmpty() && (name.charAt(0) == '-' || Character.isDigit(name.charAt(0)))
            && RawTerm.NUMBER_LITERAL.matcher(name).matches();
    }

    static String tooDeepMessage() {
        return "The term exceeds the supported nesting depth of " + RawTerm.MAX_NESTING_DEPTH + ".";
    }

    public RawTerm {
        Objects.requireNonNull(name);
        arguments = List.copyOf(arguments);
    }

    /**
     * @return the term in the syntax of the input
     */
    @Override
    public String toString() {
        if (this.arguments.isEmpty()) {
            return this.name;
        }
        final StringJoiner res = new StringJoiner(" ", "(", ")");
        res.add(this.name);
        this.arguments.forEach(arg -> res.add(arg.toString()));
        return res.toString();
    }

}

package aprove.verification.dpframework.LCTRSProblem;

import java.util.*;

import aprove.prooftree.Export.Utility.*;
import aprove.verification.dpframework.BasicStructures.*;
import aprove.verification.oldframework.BasicStructures.*;
import immutables.*;

/**
 * A constrained rewrite rule <code>left -> right [guard]</code> of an LCTRS with the sorts of its variables.
 *
 * <p>The variables of the guard and the variables of the right-hand side that do not occur in the left-hand
 * side are the <em>logical variables</em>. The rule can only be applied with a substitution that maps these
 * to values and makes the guard valid (Kop and Nishida, Term Rewriting with Logical Constraints, 2013).</p>
 *
 * @param guard the guard, {@link #TRUE} for a rule without guard
 * @param variableSorts the sorts of the variables of the three terms; the sorts of other variables are
 * dropped
 */
public record LCTRSRule(
    TRSFunctionApplication left,
    TRSTerm right,
    TRSTerm guard,
    Map<TRSVariable, LCTRSSort> variableSorts) implements Immutable
{

    /** The guard of a rule that is given without a guard. */
    public static final TRSFunctionApplication TRUE = LCTRSSignature.boolValue(true);

    public LCTRSRule {
        Objects.requireNonNull(left);
        Objects.requireNonNull(right);
        Objects.requireNonNull(guard);
        final Set<TRSVariable> occurring = new LinkedHashSet<>(left.getVariables());
        occurring.addAll(right.getVariables());
        occurring.addAll(guard.getVariables());
        for (final TRSVariable variable : occurring) {
            if (variableSorts.get(variable) == null) {
                throw new IllegalArgumentException("The variable " + variable + " of " + left + " -> " + right
                    + " has no sort.");
            }
        }
        final Map<TRSVariable, LCTRSSort> sorts = new LinkedHashMap<>(variableSorts);
        sorts.keySet().retainAll(occurring);
        variableSorts = Collections.unmodifiableMap(sorts);
    }

    public boolean hasGuard() {
        return !LCTRSRule.TRUE.equals(this.guard);
    }

    /**
     * @return the variables of the guard and the variables of the right-hand side that do not occur in the
     * left-hand side
     */
    public Set<TRSVariable> logicalVariables() {
        final Set<TRSVariable> res = new LinkedHashSet<>(this.right.getVariables());
        res.removeAll(this.left.getVariables());
        res.addAll(this.guard.getVariables());
        return res;
    }

    /**
     * @return true iff the left-hand side is a term symbol applied to proper terms. Then no calculation step
     * can overlap with the rule.
     */
    public boolean isStandard(final LCTRSSignature signature) {
        if (!signature.isTermSymbol(this.left.getRootSymbol())) {
            return false;
        }
        for (final TRSTerm arg : this.left.getArguments()) {
            if (!signature.isProperTerm(arg)) {
                return false;
            }
        }
        return true;
    }

    /**
     * Checks that this is a rule of an LCTRS over the signature: the root of the left-hand side is a term
     * symbol, the guard a logical term of sort Bool, both sides are well-sorted terms of the same sort, and
     * the logical variables have theory sorts.
     *
     * @throws IllegalArgumentException if it is no such rule
     */
    public void checkWellFormed(final LCTRSSignature signature) {
        if (!signature.isTermSymbol(this.left.getRootSymbol())) {
            throw new IllegalArgumentException("The root of the left-hand side of " + this + " is no term symbol.");
        }
        if (!signature.isLogicalTerm(this.guard)) {
            throw new IllegalArgumentException("The guard of " + this + " is no logical term.");
        }
        if (!LCTRSSort.BOOL.equals(signature.checkSorts(this.guard, this.variableSorts))) {
            throw new IllegalArgumentException("The guard of " + this + " is no well-sorted term of sort Bool.");
        }
        final LCTRSSort sort = signature.checkSorts(this.left, this.variableSorts);
        if (sort == null || !sort.equals(signature.checkSorts(this.right, this.variableSorts))) {
            throw new IllegalArgumentException("The sides of " + this + " are no well-sorted terms of the same sort.");
        }
        // a logical variable is instantiated by a value, but there are no values of an uninterpreted sort
        for (final TRSVariable variable : this.logicalVariables()) {
            if (!this.variableSorts.get(variable).isTheorySort()) {
                throw new IllegalArgumentException(
                    "The logical variable " + variable + " of " + this + " has no theory sort.");
            }
        }
    }

    public String export(final Export_Util eu, final LCTRSSignature signature) {
        final String rule =
            LCTRSRule.exportTerm(this.left, eu, signature) + " " + eu.rightarrow() + " "
                + LCTRSRule.exportTerm(this.right, eu, signature);
        return this.hasGuard() ? rule + " [" + LCTRSRule.exportTerm(this.guard, eu, signature) + "]" : rule;
    }

    /**
     * @return the rule with the names of the function symbols in prefix notation, for debugging. Use
     * {@link #export} to show the rule to the user.
     */
    @Override
    public String toString() {
        final String rule = this.left + " -> " + this.right;
        return this.hasGuard() ? rule + " [" + this.guard + "]" : rule;
    }

    /**
     * Exports a term of an LCTRS, where the operations of the theories have their names in SMT-LIB and the
     * binary ones are written infix (see {@link LCTRSTheoryOp#isInfix()}).
     */
    public static String exportTerm(final TRSTerm term, final Export_Util eu, final LCTRSSignature signature) {
        return eu.escape(LCTRSRule.toString(term, false, signature));
    }

    private static String toString(final TRSTerm term, final boolean nested, final LCTRSSignature signature) {
        if (term.isVariable()) {
            return ((TRSVariable) term).getName();
        }
        final TRSFunctionApplication app = (TRSFunctionApplication) term;
        final FunctionSymbol f = app.getRootSymbol();
        final String name = signature.getName(f);
        final List<TRSTerm> args = app.getArguments();
        if (args.isEmpty()) {
            return name;
        }
        final LCTRSTheoryOp op = signature.getTheoryOp(f);
        if (op != null && op.isInfix()) {
            final String res =
                LCTRSRule.toString(args.get(0), true, signature) + " " + name + " "
                    + LCTRSRule.toString(args.get(1), true, signature);
            return nested ? "(" + res + ")" : res;
        }
        final StringJoiner res = new StringJoiner(", ", name + "(", ")");
        for (final TRSTerm arg : args) {
            res.add(LCTRSRule.toString(arg, false, signature));
        }
        return res.toString();
    }

}

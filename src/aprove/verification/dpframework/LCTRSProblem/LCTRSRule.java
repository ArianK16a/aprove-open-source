package aprove.verification.dpframework.LCTRSProblem;

import java.util.*;

import aprove.prooftree.Export.Utility.*;
import aprove.verification.dpframework.BasicStructures.*;
import aprove.verification.dpframework.BasicStructures.Utility.FreshVarGenerator;
import aprove.verification.oldframework.BasicStructures.*;
import immutables.*;

/**
 * A constrained rewrite rule <code>left -> right [guard]</code> of an LCTRS with the sorts of its variables
 * and its logical variables.
 *
 * <p>The rule can only be applied with a substitution that maps the <em>logical variables</em> to values
 * and makes the guard valid (Kop and Nishida, Term Rewriting with Logical Constraints, 2013; Kop,
 * Termination of LCTRSs, 2016). The logical variables comprise the variables of the guard and the
 * variables of the right-hand side that do not occur in the left-hand side. This is more than the
 * <em>theory variables</em> of the ARI format, which are the variables sent to an SMT solver (those of
 * guards and definitions); the ARI format does not define a different rewrite relation.</p>
 *
 * <p>The four-argument constructor derives the logical variables from the rule as written.
 * When transforming a rule, pass its logical variables explicitly. For example, expanding a
 * definition that ignores an argument can remove a variable from the guard while the variable
 * must still be instantiated by a value.</p>
 *
 * @param guard the guard, {@link #TRUE} for a rule without guard
 * @param variableSorts the sorts of the variables of the three terms; the sorts of other variables are
 * dropped
 * @param logicalVariables the logical variables; they comprise at least the variables of the guard and the
 * variables of the right-hand side that do not occur in the left-hand side, and have theory sorts. Logical
 * variables that do not occur in the rule are dropped, since every theory sort has values.
 */
public record LCTRSRule(
    TRSFunctionApplication left,
    TRSTerm right,
    TRSTerm guard,
    Map<TRSVariable, LCTRSSort> variableSorts,
    Set<TRSVariable> logicalVariables) implements Immutable
{

    /** The guard of a rule that is given without a guard. */
    public static final TRSFunctionApplication TRUE = LCTRSSignature.boolValue(true);

    public LCTRSRule {
        Objects.requireNonNull(left);
        Objects.requireNonNull(right);
        Objects.requireNonNull(guard);
        final Set<TRSVariable> leftVariables = left.getVariables();
        final Set<TRSVariable> guardVariables = guard.getVariables();
        final Set<TRSVariable> occurring = new LinkedHashSet<>(leftVariables);
        occurring.addAll(right.getVariables());
        occurring.addAll(guardVariables);
        for (final TRSVariable variable : occurring) {
            if (variableSorts.get(variable) == null) {
                throw new IllegalArgumentException("The variable " + variable + " of " + left + " -> " + right
                    + " has no sort.");
            }
            if (!logicalVariables.contains(variable)
                && (guardVariables.contains(variable) || !leftVariables.contains(variable)))
            {
                throw new IllegalArgumentException("The variable " + variable + " of " + left + " -> " + right
                    + " [" + guard + "] must be logical.");
            }
        }
        final Map<TRSVariable, LCTRSSort> sorts = new LinkedHashMap<>(variableSorts);
        sorts.keySet().retainAll(occurring);
        variableSorts = Collections.unmodifiableMap(sorts);
        final Set<TRSVariable> logical = new LinkedHashSet<>(logicalVariables);
        logical.retainAll(occurring);
        // a logical variable is instantiated by a value, but there are no values of an uninterpreted sort
        for (final TRSVariable variable : logical) {
            if (!variableSorts.get(variable).isTheorySort()) {
                throw new IllegalArgumentException("The logical variable " + variable + " of " + left + " -> "
                    + right + " has the sort " + variableSorts.get(variable) + ", which is no theory sort.");
            }
        }
        logicalVariables = Collections.unmodifiableSet(logical);
    }

    /**
     * Creates a rule whose logical variables are the guard variables and the variables that occur on
     * the right-hand side but not on the left-hand side.
     */
    public LCTRSRule(
        final TRSFunctionApplication left,
        final TRSTerm right,
        final TRSTerm guard,
        final Map<TRSVariable, LCTRSSort> variableSorts)
    {
        final Set<TRSVariable> logical = new LinkedHashSet<>(right.getVariables());
        logical.removeAll(left.getVariables());
        logical.addAll(guard.getVariables());
        this(left, right, guard, variableSorts, logical);
    }

    /**
     * @return the variables of the rule (of its sides and its guard)
     */
    public Set<TRSVariable> getVariables() {
        return this.variableSorts.keySet();
    }

    /**
     * Renames all parts of the rule consistently. Initialize the generator with the variables to avoid
     * and reuse it across rules to give equal variables the same new name.
     */
    public LCTRSRule renameVariables(final FreshVarGenerator generator) {
        final Map<TRSVariable, LCTRSSort> sorts = new LinkedHashMap<>();
        this.variableSorts.forEach((variable, sort) -> sorts.put(variable.renameVariables(generator), sort));
        final Set<TRSVariable> logical = new LinkedHashSet<>();
        this.logicalVariables.forEach(variable -> logical.add(variable.renameVariables(generator)));
        return new LCTRSRule(
            this.left.renameVariables(generator),
            this.right.renameVariables(generator),
            this.guard.renameVariables(generator),
            sorts,
            logical);
    }

    public boolean hasGuard() {
        return !LCTRSRule.TRUE.equals(this.guard);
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
     * symbol, the guard a logical term of sort Bool, and both sides are well-sorted terms of the same sort.
     * (The constructor checks the logical variables.)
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
    }

    public String export(final Export_Util eu, final LCTRSSignature signature) {
        final String rule =
            LCTRSRule.exportTerm(this.left, eu, signature) + " " + eu.rightarrow() + " "
                + LCTRSRule.exportTerm(this.right, eu, signature);
        final TRSTerm guard = this.exportedGuard(signature);
        return LCTRSRule.TRUE.equals(guard) ? rule : rule + " [" + LCTRSRule.exportTerm(guard, eu, signature) + "]";
    }

    /**
     * @return the guard with a conjunct <code>x = x</code> for each logical variable x that does not occur in
     * it, so that the restriction of x to values is visible, and the guard of an LCTRS rule in the ARI format
     * has the same logical variables
     */
    private TRSTerm exportedGuard(final LCTRSSignature signature) {
        final List<TRSTerm> conjuncts = new ArrayList<>();
        if (this.hasGuard()) {
            conjuncts.add(this.guard);
        }
        final Set<TRSVariable> inGuard = this.guard.getVariables();
        for (final TRSVariable variable : this.logicalVariables) {
            if (!inGuard.contains(variable)) {
                conjuncts.add(signature.apply(
                    LCTRSTheoryOp.of(LCTRSTheoryOp.Kind.EQUAL, this.variableSorts.get(variable)),
                    variable,
                    variable));
            }
        }
        return signature.and(conjuncts);
    }

    /**
     * @return the rule with the names of the function symbols in prefix notation, for debugging. Use
     * {@link #export} to show the rule to the user.
     */
    @Override
    public String toString() {
        final String rule = this.left + " -> " + this.right;
        final String guarded = this.hasGuard() ? rule + " [" + this.guard + "]" : rule;
        return this.logicalVariables.isEmpty() ? guarded : guarded + " " + this.logicalVariables;
    }

    /**
     * Exports a term of an LCTRS, where the operations of the theories have their names in SMT-LIB and the
     * binary ones are written infix (see {@link LCTRSTheoryOp#isInfix()}).
     */
    private static String exportTerm(final TRSTerm term, final Export_Util eu, final LCTRSSignature signature) {
        final StringBuilder res = new StringBuilder();
        LCTRSRule.append(res, term, false, signature);
        return eu.escape(res.toString());
    }

    private static void append(
        final StringBuilder res,
        final TRSTerm term,
        final boolean nested,
        final LCTRSSignature signature)
    {
        if (term.isVariable()) {
            res.append(((TRSVariable) term).getName());
            return;
        }
        final TRSFunctionApplication app = (TRSFunctionApplication) term;
        final FunctionSymbol f = app.getRootSymbol();
        final String name = signature.getName(f);
        final List<TRSTerm> args = app.getArguments();
        final LCTRSTheoryOp op = signature.getTheoryOp(f);
        if (op != null && op.isInfix()) {
            res.append(nested ? "(" : "");
            LCTRSRule.append(res, args.get(0), true, signature);
            res.append(" ").append(name).append(" ");
            LCTRSRule.append(res, args.get(1), true, signature);
            res.append(nested ? ")" : "");
            return;
        }
        res.append(name);
        String separator = "(";
        for (final TRSTerm arg : args) {
            res.append(separator);
            LCTRSRule.append(res, arg, false, signature);
            separator = ", ";
        }
        res.append(args.isEmpty() ? "" : ")");
    }

}

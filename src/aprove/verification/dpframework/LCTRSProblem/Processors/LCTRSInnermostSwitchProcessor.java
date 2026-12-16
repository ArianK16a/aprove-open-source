package aprove.verification.dpframework.LCTRSProblem.Processors;

import java.util.*;

import aprove.prooftree.Export.Utility.*;
import aprove.prooftree.Obligations.*;
import aprove.prooftree.Proofs.*;
import aprove.strategies.Abortions.*;
import aprove.strategies.Annotations.*;
import aprove.strategies.ExecutableStrategies.*;
import aprove.verification.dpframework.*;
import aprove.verification.dpframework.BasicStructures.*;
import aprove.verification.dpframework.LCTRSProblem.*;
import aprove.verification.oldframework.BasicStructures.*;
import aprove.verification.oldframework.Logic.*;
import aprove.verification.oldframework.Utility.*;
import aprove.verification.oldframework.Utility.GenericStructures.*;

/**
 * Replaces full rewriting of an LCTRS by innermost rewriting if the LCTRS is non-overlapping. Then a term
 * is terminating iff it is innermost terminating (Gramlich, Abstract Relations between Restricted
 * Termination and Confluence Properties of Rewrite Systems, 1995), so the switch is sound and complete,
 * also for the start terms of an entrypoint.
 *
 * <p>The theorem is applied to the (infinite) TRS whose rules are the calculation rules
 * <code>f(v_1, ..., v_n) -> v</code> and the instances <code>l tau -> r tau</code> of the rules of the
 * LCTRS where tau maps the logical variables to values and satisfies the guard. This TRS is
 * non-overlapping if</p>
 * <ul>
 * <li>all rules are standard, so no calculation rule overlaps with another rule,</li>
 * <li>every variable of a right-hand side occurs in its left-hand side, so two instances of a rule that
 * have the same left-hand side have the same right-hand side, and</li>
 * <li>no instances of two rules overlap, except an instance with itself at the root. With the variables of
 * the two rules renamed apart, an overlap of a left-hand side with a non-variable subterm of a left-hand
 * side needs their most general unifier theta. Its instances only exist if theta maps every logical
 * variable to a variable or a value, since values are constants, and if the conjunction of the two guards
 * instantiated by theta is satisfiable, since its variables are instantiated by values. With
 * <code>UseGuards</code>, an SMT solver checks the latter.</li>
 * </ul>
 */
public class LCTRSInnermostSwitchProcessor extends Processor.ProcessorSkeleton {

    public static class Arguments {

        /** Whether an SMT solver is asked if the guards of two overlapping rules exclude each other. */
        public boolean useGuards = true;

        /** The time limit of the SMT solver for one overlap in milliseconds. */
        public int guardTimeout = 500;

        public void setUseGuards(final boolean useGuards) {
            this.useGuards = useGuards;
        }

        public void setGuardTimeout(final int guardTimeout) {
            this.guardTimeout = guardTimeout;
        }

    }

    /** The prefixes of the variables of the two rules of an overlap. */
    private static final String OUTER = "1.", INNER = "2.";

    private final Arguments arguments;

    @ParamsViaArgumentObject
    public LCTRSInnermostSwitchProcessor(final Arguments arguments) {
        this.arguments = arguments;
    }

    @Override
    public boolean isApplicable(final BasicObligation obl) {
        return obl instanceof LCTRSProblem lctrs && lctrs.getStrategy() == LCTRSProblem.Strategy.FULL;
    }

    @Override
    public Result process(
        final BasicObligation obl,
        final BasicObligationNode oblNode,
        final Abortion aborter,
        final RuntimeInformation rti) throws AbortionException
    {
        final LCTRSProblem lctrs = (LCTRSProblem) obl;
        final LCTRSSignature signature = lctrs.getSignature();
        final Export_Util plain = new PLAIN_Util();
        for (final LCTRSRule rule : lctrs.getRules()) {
            if (!rule.isStandard(signature)) {
                return ResultFactory.unsuccessful("The rule " + rule.export(plain, signature) + " is not standard.");
            }
            if (!rule.left().getVariables().containsAll(rule.right().getVariables())) {
                return ResultFactory.unsuccessful(
                    "The right-hand side of " + rule.export(plain, signature) + " has a fresh variable.");
            }
        }
        final LCTRSSmt smt = new LCTRSSmt(signature, this.arguments.guardTimeout);
        // the pairs of rules whose left-hand sides overlap, but whose instances do not
        final Set<Pair<LCTRSRule, LCTRSRule>> excluded = new LinkedHashSet<>();
        final List<LCTRSRule> rules = new ArrayList<>(lctrs.getRules());
        for (int i = 0; i < rules.size(); i++) {
            final LCTRSRule outerRule = rules.get(i);
            final Renamed outer = Renamed.of(outerRule, LCTRSInnermostSwitchProcessor.OUTER);
            for (int j = 0; j < rules.size(); j++) {
                aborter.checkAbortion();
                final LCTRSRule innerRule = rules.get(j);
                final Renamed inner = Renamed.of(innerRule, LCTRSInnermostSwitchProcessor.INNER);
                final List<TRSFunctionApplication> subterms = new ArrayList<>();
                // an overlap at the root is symmetric, and a rule overlaps with itself there trivially
                if (i < j) {
                    subterms.add(outer.left());
                }
                for (final Pair<Position, TRSFunctionApplication> subterm : outer.left()
                    .getNonRootNonVariablePositionsWithSubTerms())
                {
                    subterms.add(subterm.y);
                }
                for (final TRSFunctionApplication subterm : subterms) {
                    final TRSSubstitution mgu = subterm.getMGU(inner.left());
                    if (mgu == null) {
                        continue;
                    }
                    if (this.instancesOverlap(outer, inner, mgu, signature, smt, aborter)) {
                        return ResultFactory.unsuccessful(
                            "The rule " + innerRule.export(plain, signature) + " overlaps with "
                                + outerRule.export(plain, signature)
                                + (subterm == outer.left() ? " at the root." : " below the root."));
                    }
                    excluded.add(new Pair<>(outerRule, innerRule));
                }
            }
        }
        return ResultFactory.proved(
            lctrs.withStrategy(LCTRSProblem.Strategy.INNERMOST),
            YNMImplication.EQUIVALENT,
            new LCTRSInnermostSwitchProof(signature, excluded));
    }

    /**
     * @param mgu the most general unifier of a subterm of the left-hand side of outer and the left-hand side
     * of inner
     * @return false if no instances of the two rules overlap there: the unifier maps a logical variable to
     * a term that is no value, or the SMT solver shows that the guards exclude each other
     */
    private boolean instancesOverlap(
        final Renamed outer,
        final Renamed inner,
        final TRSSubstitution mgu,
        final LCTRSSignature signature,
        final LCTRSSmt smt,
        final Abortion aborter) throws AbortionException
    {
        for (final Renamed rule : List.of(outer, inner)) {
            for (final TRSVariable variable : rule.logicalVariables()) {
                final TRSTerm instance = variable.applySubstitution(mgu);
                if (!instance.isVariable() && !signature.isValue(((TRSFunctionApplication) instance).getRootSymbol())) {
                    return false;
                }
            }
        }
        if (!this.arguments.useGuards) {
            return true;
        }
        final Map<TRSVariable, LCTRSSort> sorts = new LinkedHashMap<>(outer.variableSorts());
        sorts.putAll(inner.variableSorts());
        final LCTRSSmt.Formula formula = smt.new Formula();
        for (final Renamed rule : List.of(outer, inner)) {
            if (!rule.guard().equals(LCTRSRule.TRUE)) {
                // the renaming keeps the variables of the two rules apart already
                formula.add(rule.guard().applySubstitution(mgu), sorts, "");
            }
        }
        return !formula.isUnsatisfiable(aborter);
    }

    /**
     * The parts of a rule that matter for its overlaps, with its variables renamed by a prefix.
     */
    private record Renamed(
        TRSFunctionApplication left,
        TRSTerm guard,
        Map<TRSVariable, LCTRSSort> variableSorts,
        Set<TRSVariable> logicalVariables)
    {

        private static Renamed of(final LCTRSRule rule, final String prefix) {
            final Map<TRSVariable, TRSVariable> renaming = new LinkedHashMap<>();
            final Map<TRSVariable, LCTRSSort> sorts = new LinkedHashMap<>();
            rule.variableSorts().forEach((variable, sort) -> {
                final TRSVariable renamed = TRSTerm.createVariable(prefix + variable.getName());
                renaming.put(variable, renamed);
                sorts.put(renamed, sort);
            });
            final Set<TRSVariable> logical = new LinkedHashSet<>();
            rule.logicalVariables().forEach(variable -> logical.add(renaming.get(variable)));
            return new Renamed(
                (TRSFunctionApplication) rule.left().renameVariables(renaming),
                rule.guard().renameVariables(renaming),
                sorts,
                logical);
        }

    }

    private static class LCTRSInnermostSwitchProof extends Proof.DefaultProof {

        private final LCTRSSignature signature;

        private final Set<Pair<LCTRSRule, LCTRSRule>> excluded;

        private LCTRSInnermostSwitchProof(
            final LCTRSSignature signature,
            final Set<Pair<LCTRSRule, LCTRSRule>> excluded)
        {
            this.signature = signature;
            this.excluded = excluded;
            this.setShortName("LCTRSInnermostSwitchProof");
            this.setLongName("Innermost Switch");
        }

        @Override
        public String export(final Export_Util o, final VerbosityLevel level) {
            final StringBuilder res = new StringBuilder(
                "The LCTRS is non-overlapping: its rules are standard, have no fresh variables on the right-hand "
                    + "side, and no instances of their left-hand sides overlap, except an instance with itself at "
                    + "the root.");
            if (!this.excluded.isEmpty()) {
                res.append(" The following rules overlap syntactically, but their instances do not, since the "
                    + "logical variables are instantiated by values that satisfy the guards:");
                for (final Pair<LCTRSRule, LCTRSRule> rules : this.excluded) {
                    res.append(o.linebreak()).append(rules.x.export(o, this.signature)).append(" and ")
                        .append(rules.y.export(o, this.signature));
                }
                res.append(o.linebreak());
            } else {
                res.append(" ");
            }
            return res.append("So a term is terminating iff it is innermost terminating (Gramlich, 1995).").toString();
        }

    }

}

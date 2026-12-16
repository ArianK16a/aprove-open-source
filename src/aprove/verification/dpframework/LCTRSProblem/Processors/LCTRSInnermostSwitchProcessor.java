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
import aprove.verification.dpframework.BasicStructures.Utility.FreshVarGenerator;
import aprove.verification.dpframework.LCTRSProblem.*;
import aprove.verification.oldframework.BasicStructures.*;
import aprove.verification.oldframework.Logic.*;
import aprove.verification.oldframework.Utility.*;

/**
 * Switches an overlay system to innermost rewriting. A sort is duplicated if a nonlogical variable
 * of that sort occurs more than once on a right-hand side. On these sorts and all their possible
 * subterm sorts we require every root redex to have a unique reduct. This is a sufficient check
 * for local confluence on duplicated sorts, including for infinitely branching systems.
 *
 * <p>Consider the TRS of calculation rules and all rule instances obtained by instantiating logical
 * variables with values satisfying the guard. This includes fresh right-hand side variables.
 * Standard left-hand sides exclude overlaps with calculations. We exclude proper overlaps and,
 * on the checked sorts, root overlaps with different reducts, including between instances of the
 * same rule. Thus every redex that can be copied has a unique root reduct.</p>
 *
 * <p><b>Moving an innermost step forward.</b> Fix an infinite reduction and mark one innermost
 * redex in its first term. Track its residuals. A step disjoint from a mark preserves it, a step
 * at the mark consumes it, and a step strictly above it must contain it under a pattern variable
 * by overlay. In that case carry the mark to the corresponding position in every right-hand side
 * copy of that variable. Marks remain disjoint and contain the original redex, since no step can
 * occur strictly inside it. Outside the checked sorts a mark cannot split, so choose the contraction
 * eventually taken at its sole residual, or any contraction if none is taken. On the checked sorts
 * all contractions at marks already agree.</p>
 *
 * <p>Replace every marked occurrence throughout the reduction by this chosen reduct. Steps at
 * marks disappear. To replay a step above marks, first synchronize repeated left-hand variables:
 * for each variable take the union of the marked positions within its occurrences and perform the
 * same contraction at the missing positions in every copy. This is possible since the copies were
 * equal before replacement and the positions are disjoint innermost redexes. The original rule now
 * applies with the updated substitution and gives exactly the next term with its marks replaced.
 * Infinitely many steps survive, since only steps at marks disappear and each consumes a mark,
 * while only surviving steps can create marks. Thus some innermost step preserves nontermination.
 * Iterating gives an infinite innermost reduction from the same start term.</p>
 */
public class LCTRSInnermostSwitchProcessor extends Processor.ProcessorSkeleton {

    public static class Arguments {

        /** Whether an SMT solver is asked if the guards of two overlapping rules exclude each other. */
        public boolean useGuards = true;

        /** The time limit of the SMT solver in milliseconds. It is called once, for all overlaps together. */
        public int guardTimeout = 5000;

        public void setUseGuards(final boolean useGuards) {
            this.useGuards = useGuards;
        }

        public void setGuardTimeout(final int guardTimeout) {
            this.guardTimeout = guardTimeout;
        }

    }

    /** The number of overlaps whose guards are considered, so that a huge system cannot exhaust the memory. */
    private static final int MAX_GUARDED_OVERLAPS = 10_000;

    private final Arguments arguments;

    private final LCTRSSmt.Solver solver;

    @ParamsViaArgumentObject
    public LCTRSInnermostSwitchProcessor(final Arguments arguments) {
        this(arguments, LCTRSSmt.SMTLIB);
    }

    /**
     * @param solver the SMT solver, which the tests replace
     */
    LCTRSInnermostSwitchProcessor(final Arguments arguments, final LCTRSSmt.Solver solver) {
        this.arguments = arguments;
        this.solver = solver;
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
        }
        final Set<LCTRSSort> checkedSorts = LCTRSInnermostSwitchProcessor.confluenceSorts(lctrs);
        // the overlaps that are only possible if their guards are satisfiable together
        final List<LCTRSSmt.Conjunction> guardedOverlaps = new ArrayList<>();
        final List<LCTRSRule> rules = new ArrayList<>(lctrs.getRules());
        // the inner rule of an overlap is a variant whose variables are apart from those of all rules
        final Set<TRSVariable> variables = new LinkedHashSet<>();
        rules.forEach(rule -> variables.addAll(rule.getVariables()));
        final FreshVarGenerator generator = new FreshVarGenerator(variables);
        final List<LCTRSRule> variants = new ArrayList<>();
        final Map<FunctionSymbol, List<Integer>> byRoot = new HashMap<>();
        for (int i = 0; i < rules.size(); i++) {
            final LCTRSRule rule = rules.get(i);
            variants.add(rule.renameVariables(generator));
            byRoot.computeIfAbsent(rule.left().getRootSymbol(), key -> new ArrayList<>()).add(i);
        }
        // proper overlaps: no redex may lie strictly inside the pattern of another one, on any sort
        for (final LCTRSRule outer : rules) {
            for (final TRSFunctionApplication subterm : outer.left().getNonVariableSubTerms()) {
                if (subterm.equals(outer.left())) {
                    continue;
                }
                for (final int j : byRoot.getOrDefault(subterm.getRootSymbol(), List.of())) {
                    aborter.checkAbortion();
                    final TRSSubstitution mgu = subterm.getMGU(variants.get(j).left());
                    if (mgu != null
                        && !this.canBeExcluded(outer, variants.get(j), mgu, false, signature, guardedOverlaps))
                    {
                        return LCTRSInnermostSwitchProcessor.overlap(rules.get(j), outer, "below the root", signature);
                    }
                }
            }
        }
        // root overlaps: on the checked sorts, a redex may only have one reduct
        for (int i = 0; i < rules.size(); i++) {
            final LCTRSRule outer = rules.get(i);
            final FunctionSymbol root = outer.left().getRootSymbol();
            if (!checkedSorts.contains(signature.getDeclaration(root).resultSort())) {
                continue;
            }
            final boolean hasFreshVariables = !outer.left().getVariables().containsAll(outer.right().getVariables());
            for (final int j : byRoot.get(root)) {
                aborter.checkAbortion();
                // root overlaps are symmetric, and only fresh values let a rule disagree with itself
                if (j < i || j == i && !hasFreshVariables) {
                    continue;
                }
                final LCTRSRule inner = variants.get(j);
                final TRSSubstitution mgu = outer.left().getMGU(inner.left());
                if (mgu != null && !outer.right().applySubstitution(mgu).equals(inner.right().applySubstitution(mgu))
                    && !this.canBeExcluded(outer, inner, mgu, i == j, signature, guardedOverlaps))
                {
                    return LCTRSInnermostSwitchProcessor.overlap(
                        rules.get(j), outer, "at the root with potentially different reducts", signature);
                }
            }
        }
        if (!guardedOverlaps.isEmpty()) {
            final LCTRSSmt smt = new LCTRSSmt(signature, this.arguments.guardTimeout, 1, this.solver);
            if (!smt.areUnsatisfiable(guardedOverlaps, aborter)) {
                return ResultFactory.unsuccessful("The guards of two overlapping rules may be satisfiable together.");
            }
        }
        return ResultFactory.proved(
            lctrs.withStrategy(LCTRSProblem.Strategy.INNERMOST),
            YNMImplication.EQUIVALENT,
            new LCTRSInnermostSwitchProof(checkedSorts));
    }

    private static Result overlap(
        final LCTRSRule inner,
        final LCTRSRule outer,
        final String where,
        final LCTRSSignature signature)
    {
        final Export_Util plain = new PLAIN_Util();
        return ResultFactory.unsuccessful("The rule " + inner.export(plain, signature) + " overlaps with "
            + outer.export(plain, signature) + " " + where + ".");
    }

    /** Close duplicated sorts under the argument sorts of all symbols, including theory operations. */
    private static Set<LCTRSSort> confluenceSorts(final LCTRSProblem problem) {
        final Set<LCTRSSort> sorts = new LinkedHashSet<>();
        for (final LCTRSRule rule : problem.getRules()) {
            rule.right().getVariableCount().forEach((variable, count) -> {
                if (count > 1 && !rule.logicalVariables().contains(variable)) {
                    sorts.add(rule.variableSorts().get(variable));
                }
            });
        }
        if (sorts.isEmpty()) {
            return sorts;
        }
        final LCTRSSignature signature = problem.getSignature();
        final List<LCTRSSortDeclaration> declarations = new ArrayList<>(signature.functions().values());
        signature.theories().getOps().values().forEach(op -> declarations.add(op.declaration()));
        signature.indexedOps().values().forEach(op -> declarations.add(op.declaration()));
        final Map<LCTRSSort, Set<LCTRSSort>> arguments = new HashMap<>();
        for (final LCTRSSortDeclaration declaration : declarations) {
            arguments.computeIfAbsent(declaration.resultSort(), key -> new LinkedHashSet<>())
                .addAll(declaration.argumentSorts());
        }
        final Deque<LCTRSSort> pending = new ArrayDeque<>(sorts);
        while (!pending.isEmpty()) {
            for (final LCTRSSort argument : arguments.getOrDefault(pending.remove(), Set.of())) {
                if (sorts.add(argument)) {
                    pending.add(argument);
                }
            }
        }
        return sorts;
    }

    /**
     * Examines an overlap without calling the solver. If only its guards can exclude it, the condition for the
     * overlap is added to guardedOverlaps.
     *
     * @param outer a rule
     * @param inner a rule whose variables are apart from those of outer
     * @param mgu the most general unifier of a subterm of the left-hand side of outer and the left-hand side
     * of inner
     * @param self whether this is a root overlap of a rule with a renamed copy of itself
     * @return false if no guard can exclude the overlap (or the guards are not considered)
     */
    private boolean canBeExcluded(
        final LCTRSRule outer,
        final LCTRSRule inner,
        final TRSSubstitution mgu,
        final boolean self,
        final LCTRSSignature signature,
        final List<LCTRSSmt.Conjunction> guardedOverlaps)
    {
        for (final LCTRSRule rule : List.of(outer, inner)) {
            for (final TRSVariable variable : rule.logicalVariables()) {
                final TRSTerm instance = variable.applySubstitution(mgu);
                if (!instance.isVariable() && !signature.isValue(((TRSFunctionApplication) instance).getRootSymbol())) {
                    // a logical variable is only instantiated by values, so there is no overlap
                    return true;
                }
            }
        }
        // Without guards, fresh values in two instances can be chosen independently.
        if (!this.arguments.useGuards || !outer.hasGuard() && !inner.hasGuard()
            || guardedOverlaps.size() == LCTRSInnermostSwitchProcessor.MAX_GUARDED_OVERLAPS)
        {
            return false;
        }
        final Map<TRSVariable, LCTRSSort> sorts = new LinkedHashMap<>(outer.variableSorts());
        sorts.putAll(inner.variableSorts());
        final List<TRSTerm> conjuncts = new ArrayList<>();
        for (final LCTRSRule rule : List.of(outer, inner)) {
            if (rule.hasGuard()) {
                conjuncts.add(rule.guard().applySubstitution(mgu));
            }
        }
        if (self) {
            // The unifier identifies all left-hand variables. The two results differ exactly when
            // some fresh variable has different values in the two independently guarded instances.
            final List<TRSTerm> equalities = new ArrayList<>();
            outer.right().getVariablePositions().forEach((variable, positions) -> {
                if (!outer.left().getVariables().contains(variable)) {
                    final TRSTerm copy = inner.right().getSubterm(positions.get(0));
                    final LCTRSTheoryOp eq = LCTRSTheoryOp.of(LCTRSTheoryOp.Kind.EQUAL, sorts.get(variable));
                    equalities.add(signature.apply(eq, variable, copy));
                }
            });
            conjuncts.add(signature.apply(LCTRSTheoryOp.of(LCTRSTheoryOp.Kind.NOT), signature.and(equalities)));
        }
        guardedOverlaps.add(new LCTRSSmt.Conjunction(conjuncts, sorts));
        return true;
    }

    private static class LCTRSInnermostSwitchProof extends Proof.DefaultProof {

        private final Set<LCTRSSort> checkedSorts;

        private LCTRSInnermostSwitchProof(final Set<LCTRSSort> checkedSorts) {
            this.checkedSorts = checkedSorts;
            this.setShortName("LCTRSInnermostSwitchProof");
            this.setLongName("Innermost Switch");
        }

        @Override
        public String export(final Export_Util o, final VerbosityLevel level) {
            final String reason = this.checkedSorts.isEmpty()
                ? "Only values can be duplicated by the rules."
                : "For the duplicated sorts and their possible subterm sorts " + this.checkedSorts
                    + ", all feasible root overlaps, including self-overlaps, have identical reducts.";
            return "The rules are standard and admit no proper overlaps. "
                + reason + " Thus full and innermost termination are equivalent.";
        }

    }

}

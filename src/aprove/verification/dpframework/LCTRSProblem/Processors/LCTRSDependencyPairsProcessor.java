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
import aprove.verification.dpframework.TRSProblem.*;
import aprove.verification.oldframework.BasicStructures.*;
import aprove.verification.oldframework.Logic.*;
import aprove.verification.oldframework.Utility.*;

/**
 * Computes the dependency pairs of an LCTRS: <code>l# -> p# [phi]</code> for every rule
 * <code>l -> r [phi]</code> and every subterm p of r with a defined symbol at its root. The LCTRS is
 * terminating iff the dependency pair problem (DP(R), R) is finite.
 *
 * <p>The dependency pair problem regards full rewriting and all terms. So for an LCTRS with innermost
 * rewriting or with an entrypoint, only finiteness carries over ({@link YNMImplication#SOUND}).</p>
 */
@NoParams
public class LCTRSDependencyPairsProcessor extends Processor.ProcessorSkeleton {

    @Override
    public boolean isApplicable(final BasicObligation obl) {
        return obl instanceof LCTRSProblem;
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

        // the tuple symbols and their sort
        String dpSortName = "dpsort";
        while (signature.sorts().contains(LCTRSSort.uninterpreted(dpSortName))) {
            dpSortName += "'";
        }
        final LCTRSSort dpSort = LCTRSSort.uninterpreted(dpSortName);
        final Set<FunctionSymbol> allSymbols = new LinkedHashSet<>(signature.functions().keySet());
        final Map<FunctionSymbol, FunctionSymbol> tupleSymbols = new LinkedHashMap<>();
        final Map<FunctionSymbol, LCTRSSortDeclaration> tupleDeclarations = new LinkedHashMap<>();
        for (final FunctionSymbol f : lctrs.getDefinedSymbols()) {
            final FunctionSymbol tuple = QTRSProblem.getTupleSymbol(f, tupleSymbols, allSymbols);
            tupleDeclarations.put(
                tuple,
                new LCTRSSortDeclaration(signature.functions().get(f).argumentSorts(), dpSort));
        }
        final LCTRSSignature dpSignature = signature.extend(List.of(dpSort), tupleDeclarations);

        final Set<LCTRSRule> pairs = new LinkedHashSet<>();
        for (final LCTRSRule rule : lctrs.getRules()) {
            aborter.checkAbortion();
            final TRSFunctionApplication left = rule.left();
            final TRSFunctionApplication tupleLeft =
                TRSTerm.createFunctionApplication(tupleSymbols.get(left.getRootSymbol()), left.getArguments());
            for (final TRSFunctionApplication subterm : rule.right().getNonVariableSubTerms()) {
                final FunctionSymbol tuple = tupleSymbols.get(subterm.getRootSymbol());
                if (tuple != null) {
                    final TRSTerm tupleRight = TRSTerm.createFunctionApplication(tuple, subterm.getArguments());
                    // the pair keeps the logical variables of the rule (those that do not occur in it are dropped)
                    pairs.add(new LCTRSRule(
                        tupleLeft,
                        tupleRight,
                        rule.guard(),
                        rule.variableSorts(),
                        rule.logicalVariables()));
                }
            }
        }

        final boolean complete = lctrs.getStrategy() == LCTRSProblem.Strategy.FULL && lctrs.getEntrypoint() == null;
        return ResultFactory.proved(
            new LCTRSDPProblem(dpSignature, dpSort, pairs, lctrs.getRules()),
            complete ? YNMImplication.EQUIVALENT : YNMImplication.SOUND,
            new LCTRSDependencyPairsProof(lctrs.getStrategy(), lctrs.getEntrypoint()));
    }

    /**
     * The proof of the dependency pair transformation.
     */
    private static class LCTRSDependencyPairsProof extends Proof.DefaultProof {

        private final LCTRSProblem.Strategy strategy;

        private final FunctionSymbol entrypoint;

        private LCTRSDependencyPairsProof(final LCTRSProblem.Strategy strategy, final FunctionSymbol entrypoint) {
            this.strategy = strategy;
            this.entrypoint = entrypoint;
            this.setShortName("LCTRSDependencyPairsProof");
            this.setLongName("Dependency Pairs");
        }

        @Override
        public String export(final Export_Util o, final VerbosityLevel level) {
            final StringBuilder res = new StringBuilder();
            res.append("Computed the dependency pairs of the LCTRS. ");
            res.append("With full rewriting, it is terminating iff they have no infinite chain.");
            if (this.strategy == LCTRSProblem.Strategy.INNERMOST) {
                res.append(" Innermost rewriting is ignored: finiteness still shows innermost termination, but an ");
                res.append("infinite chain does not disprove it.");
            }
            if (this.entrypoint != null) {
                res.append(" The entrypoint ").append(o.escape(this.entrypoint.getName()));
                res.append(" is ignored, i.e., all terms are regarded as start terms.");
            }
            return res.toString();
        }

    }

}

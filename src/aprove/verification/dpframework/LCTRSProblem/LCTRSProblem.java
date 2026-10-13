package aprove.verification.dpframework.LCTRSProblem;

import java.util.*;

import aprove.*;
import aprove.prooftree.Export.ProofPurposeDescriptors.*;
import aprove.prooftree.Export.Utility.*;
import aprove.prooftree.Obligations.*;
import aprove.verification.dpframework.BasicStructures.*;
import aprove.verification.oldframework.BasicStructures.*;

/**
 * A logically constrained term rewrite system (LCTRS) as defined by Kop and Nishida (Term Rewriting with
 * Logical Constraints, FroCoS 2013) and as given in the ARI format: a many-sorted TRS whose rules
 * <code>l -> r [phi]</code> have a guard phi, a term of sort Bool over the theory symbols.
 *
 * <p>There are two kinds of rewrite steps: a rule step with a rule and a substitution that maps the logical
 * variables of the rule to values and satisfies the guard, and a calculation step that replaces a theory
 * symbol applied to values by its value.</p>
 *
 * <p>The question is whether the LCTRS is terminating with the given {@link Strategy}: on all terms, or
 * only on the terms whose root is the entrypoint if there is one.</p>
 */
public final class LCTRSProblem extends DefaultBasicObligation {

    /**
     * The rewrite steps that are regarded.
     */
    public enum Strategy {

        /** All rewrite steps. */
        FULL,

        /** Only innermost steps: rule steps where all proper subterms of the redex are normal forms. */
        INNERMOST

    }

    private final LCTRSSignature signature;

    private final Set<LCTRSRule> rules;

    private final FunctionSymbol entrypoint;

    private final Strategy strategy;

    private final Set<FunctionSymbol> definedSymbols;

    /**
     * @param rules the rules, whose order is kept
     * @param entrypoint the term symbol at the root of the start terms or null if all terms are start terms.
     * This is an extension of the ARI format that is used for integer transition systems.
     */
    public LCTRSProblem(
        final LCTRSSignature signature,
        final Collection<LCTRSRule> rules,
        final FunctionSymbol entrypoint,
        final Strategy strategy)
    {
        super("LCTRS", "Logically Constrained TRS");
        this.signature = signature;
        this.rules = Collections.unmodifiableSet(new LinkedHashSet<>(rules));
        this.entrypoint = entrypoint;
        this.strategy = Objects.requireNonNull(strategy);
        final Set<FunctionSymbol> defined = new LinkedHashSet<>();
        for (final LCTRSRule rule : this.rules) {
            defined.add(rule.left().getRootSymbol());
        }
        this.definedSymbols = Collections.unmodifiableSet(defined);
        if (Globals.useAssertions) {
            assert entrypoint == null || signature.isTermSymbol(entrypoint) : "unknown entrypoint " + entrypoint;
            for (final LCTRSRule rule : this.rules) {
                rule.checkWellFormed(signature);
            }
        }
    }

    public LCTRSSignature getSignature() {
        return this.signature;
    }

    public Set<LCTRSRule> getRules() {
        return this.rules;
    }

    /**
     * @return the term symbol at the root of the start terms or null if all terms are start terms
     */
    public FunctionSymbol getEntrypoint() {
        return this.entrypoint;
    }

    public Strategy getStrategy() {
        return this.strategy;
    }

    /**
     * @return the LCTRS with the same rules and start terms and the given strategy
     */
    public LCTRSProblem withStrategy(final Strategy newStrategy) {
        return new LCTRSProblem(this.signature, this.rules, this.entrypoint, newStrategy);
    }

    /**
     * @param newEntrypoint the term symbol at the root of the start terms, or null for all terms
     * @return the LCTRS with the same rules and strategy and the given start terms
     */
    public LCTRSProblem withEntrypoint(final FunctionSymbol newEntrypoint) {
        return new LCTRSProblem(this.signature, this.rules, newEntrypoint, this.strategy);
    }

    /**
     * @return the term symbols that occur at the root of a left-hand side
     */
    public Set<FunctionSymbol> getDefinedSymbols() {
        return this.definedSymbols;
    }

    /**
     * @return true iff all rules are standard, see {@link LCTRSRule#isStandard}
     */
    public boolean isStandard() {
        return this.rules.stream().allMatch(rule -> rule.isStandard(this.signature));
    }

    @Override
    public String export(final Export_Util o) {
        final List<String> lines = new ArrayList<>();
        lines.add(o.escape("LCTRS over " + this.signature.exportTheories()));
        lines.addAll(this.signature.exportDeclarations(o));
        lines.add(this.rules.isEmpty() ? "There are no rules." : "Rules:");
        this.rules.forEach(rule -> lines.add(rule.export(o, this.signature)));
        if (this.strategy == Strategy.INNERMOST) {
            lines.add("Innermost rewriting");
        }
        if (this.entrypoint != null) {
            lines.add(o.escape("Start terms: the terms with root " + this.entrypoint.getName()));
        }
        return String.join(o.linebreak(), lines) + o.linebreak();
    }

    @Override
    public ProofPurposeDescriptor getProofPurposeDescriptor() {
        final String termination = this.strategy == Strategy.INNERMOST ? "Innermost Termination" : "Termination";
        return new DefaultProofPurposeDescriptor(
            this,
            this.entrypoint == null ? termination : termination + " with start terms");
    }

    @Override
    public String getStrategyName() {
        return "lctrs";
    }

    @Override
    public String toString() {
        return this.export(new PLAIN_Util());
    }

}

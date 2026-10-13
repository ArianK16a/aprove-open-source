package aprove.verification.dpframework.LCTRSProblem.Processors;

import java.math.*;
import java.util.*;

import aprove.prooftree.Export.Utility.*;
import aprove.prooftree.Obligations.*;
import aprove.prooftree.Proofs.*;
import aprove.strategies.Abortions.*;
import aprove.strategies.Annotations.*;
import aprove.strategies.ExecutableStrategies.*;
import aprove.verification.dpframework.*;
import aprove.verification.dpframework.BasicStructures.*;
import aprove.verification.dpframework.IDPProblem.*;
import aprove.verification.dpframework.IDPProblem.PfFunctions.*;
import aprove.verification.dpframework.IDPProblem.PfFunctions.PredefinedFunction.*;
import aprove.verification.dpframework.IDPProblem.PfFunctions.domains.*;
import aprove.verification.dpframework.IDPProblem.utility.*;
import aprove.verification.dpframework.LCTRSProblem.*;
import aprove.verification.oldframework.Algebra.GeneralPolynomials.Coefficients.*;
import aprove.verification.oldframework.BasicStructures.*;
import aprove.verification.oldframework.Logic.*;
import aprove.verification.oldframework.Utility.*;
import immutables.*;

/**
 * Converts an LCTRS over the integers with innermost rewriting into an ITRS by dropping the sorts.
 *
 * <p>The theory symbols of Core and Ints become the pre-defined symbols of the ITRS, the guard of a rule
 * becomes its condition (which is then encoded as usual for ITRSs).</p>
 *
 * <p>Restrictions:</p>
 * <ul>
 * <li>An ITRS is evaluated innermost, so the processor only applies to an LCTRS with innermost rewriting,
 * see {@link LCTRSInnermostSwitchProcessor}.</li>
 * <li>The ITRS has more terms than the LCTRS, as it is unsorted. So only termination carries over
 * ({@link YNMImplication#SOUND}), and an entrypoint is ignored.</li>
 * <li>The processor fails for other theories than Core and Ints, for the theory symbols without
 * counterpart in ITRSs (<code>div</code> and <code>mod</code> round differently there; <code>abs</code>,
 * <code>ite</code>, <code>divisible</code>), for rules whose left-hand side contains a theory symbol that
 * is no value, and for rules whose left-hand side contains a defined symbol below the root. The latter
 * are excluded since the encoding of the conditions rewrites a term <code>f(...)</code> to a term
 * <code>Cond_f(...)</code> even if no rule of the LCTRS is applicable, so such a left-hand side could not
 * match anymore.</li>
 * <li>The processor fails for rules with variables in the guard or on the right-hand side that do not
 * occur on the left-hand side. The encoding of the conditions would turn them into fresh variables on
 * the right-hand side, and it is not established how the processors for ITRSs treat such variables.</li>
 * </ul>
 *
 * <p><b>Soundness.</b> Let R be the LCTRS and I the ITRS, both with innermost rewriting. The conversion
 * only needs to translate symbols occurring on rule sides or in guards, together with all values.
 * A variable stays unchanged, a term symbol is renamed apart from predefined symbols, and a value
 * becomes the corresponding constant. Each translated operation is a context of predefined functions
 * containing each argument at least once (twice for Boolean equality). On values it computes the
 * same result as in R. A rule with a nonliteral guard becomes <code>l^ -&gt; Cond(g^, ...)</code>
 * and <code>Cond(TRUE, ...) -&gt; r^</code>. Literal true gives a direct rule and false gives none.</p>
 *
 * <p>Assume I terminates innermost and R has an infinite innermost reduction.</p>
 * <ol>
 * <li><b>Restricting the symbols.</b> A start term can use even operations absent from the rules,
 * for which the ITRS I has no interpretation. A minimal nonterminating term must eventually
 * take a root step by a rule, since a calculation would end in a value. In the result every subterm
 * rooted at an absent non-value symbol comes from the normal substitution. These subterms stay
 * normal and no step creates new ones. Replace maximal such subterms consistently and injectively
 * by fresh variables of matching sorts. This preserves equality, hence nonlinear matching.
 * Only ordinary pattern variables can match them, and neither they nor their replacements are
 * values. Thus all redexes and normal forms are preserved, giving an infinite innermost reduction
 * over the translated symbols.</li>
 * <li><b>Representation.</b> Let <code>nf</code> be the normal form of a fixed innermost strategy of I. For
 * an R-normal term, <code>N(x) = x</code> and <code>N(f(t1, ..., tn)) = nf(f^(N(t1), ..., N(tn)))</code>.
 * Then <code>N(v) = v^</code> for a value and <code>N(c(t...)) = c^(N(t...))</code> for a constructor,
 * since no left-hand side of I has the root <code>c^</code>. A term s that is not R-normal is represented
 * by <code>L(f(s1, ..., sn)) = f^(L(s1), ..., L(sn))</code>, an R-normal term by <code>L(s) = N(s)</code>.
 * </li>
 * <li><b>Matching.</b> For a left-hand side <code>l = f(l1, ..., ln)</code> and an R-normal substitution
 * sigma, <code>N(li sigma) = li^ sigmaN</code> with <code>sigmaN(x) = N(sigma(x))</code>, since each li consists
 * of variables, values and constructors. As sigmaN is a substitution, nonlinear patterns like
 * <code>f(g(x), x)</code> still match.</li>
 * <li><b>Catching up.</b> <code>u^ sigmaN</code> reduces innermost to <code>L(u sigma)</code>, by induction on
 * u: first every copy of the arguments, then <code>nf</code> if <code>u sigma</code> is R-normal.</li>
 * <li><b>One step.</b> If s reduces to s' in one innermost step of R, then <code>L(s)</code> reduces to
 * <code>L(s')</code> in at least one innermost step of I. At the root with a rule, <code>L(s) =
 * l^ sigmaN</code> rewrites directly to <code>r^ sigmaN</code> or to <code>Cond(g^ sigmaN, ...)</code>.
 * In the latter case the guard is ground and evaluates to <code>TRUE</code> because its variables
 * occur on the left and are bound to values.
 * The second rule gives <code>r^ sigmaN</code>. In either case the result catches up to
 * <code>L(s')</code>. A calculation at the root is evaluated by the pre-defined functions. Below the root,
 * the steps for the argument are applied to each of its copies, followed by <code>nf</code> if s' is
 * R-normal.</li>
 * </ol>
 * <p>The additional steps of I (logical variables instantiated by other terms, <code>true || t</code> for a
 * t that is no value, a stuck <code>Cond(...)</code>) are never needed: the proof only chooses which steps to
 * take, and <code>nf</code> absorbs all others in R-normal subterms. The entrypoint only restricts the start
 * terms of R.</p>
 */
@NoParams
public class LCTRSToITRSProcessor extends Processor.ProcessorSkeleton {

    @Override
    public boolean isApplicable(final BasicObligation obl) {
        return obl instanceof LCTRSProblem lctrs && lctrs.getStrategy() == LCTRSProblem.Strategy.INNERMOST;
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
        if (signature.hasSort(LCTRSSort.REAL)) {
            return ResultFactory.unsuccessful("ITRSs only have Booleans and integers, but the LCTRS has real numbers.");
        }
        final Set<FunctionSymbol> defined = lctrs.getDefinedSymbols();
        for (final LCTRSRule rule : lctrs.getRules()) {
            if (!rule.isStandard(signature)) {
                return ResultFactory.unsuccessful(
                    "The left-hand side of " + rule.export(plain, signature) + " contains a theory symbol.");
            }
            for (final TRSTerm arg : rule.left().getArguments()) {
                if (!Collections.disjoint(arg.getFunctionSymbols(), defined)) {
                    return ResultFactory.unsuccessful(
                        "The left-hand side of " + rule.export(plain, signature)
                            + " contains a defined symbol below the root.");
                }
            }
            final Set<TRSVariable> left = rule.left().getVariables();
            if (!left.containsAll(rule.right().getVariables()) || !left.containsAll(rule.guard().getVariables())) {
                return ResultFactory.unsuccessful(
                    "The guard or the right-hand side of " + rule.export(plain, signature)
                        + " contains a variable that does not occur on the left-hand side.");
            }
        }
        final Converter converter = new Converter(lctrs);
        final Set<IGeneralizedRule> conditionalRules = new LinkedHashSet<>();
        try {
            for (final LCTRSRule rule : lctrs.getRules()) {
                aborter.checkAbortion();
                conditionalRules.add(converter.convert(rule));
            }
        } catch (final NotConvertibleException e) {
            return ResultFactory.unsuccessful(e.getMessage());
        }
        final Set<GeneralizedRule> rules = IGeneralizedRule.removeConditions(conditionalRules);
        final Collection<String> usedNames = new LinkedHashSet<>();
        for (final GeneralizedRule rule : rules) {
            for (final FunctionSymbol f : rule.getFunctionSymbols()) {
                usedNames.add(f.getName());
            }
        }
        final IDPPredefinedMap predefinedMap =
            new IDPPredefinedMap(ImmutableCreator.create(converter.predefined), usedNames);
        final RuleAnalysis<GeneralizedRule> ruleAnalysis =
            new RuleAnalysis<GeneralizedRule>(ImmutableCreator.create(rules), predefinedMap);
        final IQTermSet q = new IQTermSet(new QTermSet(ruleAnalysis.getLeftHandSides()), predefinedMap);
        return ResultFactory.proved(
            ITRSProblem.create(ruleAnalysis, q),
            YNMImplication.SOUND,
            new LCTRSToITRSProof(converter.renaming, lctrs.getEntrypoint()));
    }

    /**
     * The largest converted term, like the largest expansion of the frontend. The encoding of the Boolean
     * equality duplicates its arguments, so nested equalities grow exponentially; their size is computed
     * before they are built.
     */
    private static final long MAX_CONVERTED_SIZE = 100_000;

    /**
     * Thrown for a term that cannot be converted: a theory symbol without counterpart in ITRSs, or a term
     * whose conversion is too large.
     */
    private static class NotConvertibleException extends Exception {

        private static final long serialVersionUID = 1L;

        private NotConvertibleException(final String message) {
            super(message);
        }

        private static NotConvertibleException unsupported(final String name, final int arity) {
            return new NotConvertibleException(
                "The theory symbol " + name + " with " + arity + " arguments is not supported.");
        }

    }

    /**
     * A converted term with its number of symbols, counting shared subterms once per occurrence.
     */
    private record Converted(TRSTerm term, long size) {
    }

    /**
     * Converts the terms and rules of one LCTRS and collects the pre-defined symbols that are used.
     */
    private static class Converter {

        private final LCTRSSignature signature;

        /** The pre-defined function symbols that occur in the converted terms, with their semantics. */
        private final Map<FunctionSymbol, PredefinedFunction<? extends Domain>> predefined = new LinkedHashMap<>();

        /** The term symbols that are renamed since their name is used by a pre-defined symbol. */
        private final Map<FunctionSymbol, FunctionSymbol> renaming = new LinkedHashMap<>();

        private Converter(final LCTRSProblem lctrs) {
            this.signature = lctrs.getSignature();
            final Set<String> reserved = new LinkedHashSet<>();
            reserved.add(PredefinedSemanticsFactory.BOOLEAN_FS_TRUE.getName());
            reserved.add(PredefinedSemanticsFactory.BOOLEAN_FS_FALSE.getName());
            for (final Func func : Func.values()) {
                reserved.add(func.getName());
            }
            final Set<String> used = new LinkedHashSet<>(reserved);
            for (final FunctionSymbol f : this.signature.functions().keySet()) {
                used.add(f.getName());
            }
            final FreshNameGenerator names = new FreshNameGenerator(used, FreshNameGenerator.APPEND_NUMBERS);
            for (final FunctionSymbol f : this.signature.functions().keySet()) {
                if (reserved.contains(f.getName())) {
                    this.renaming.put(f, FunctionSymbol.create(names.getFreshName(f.getName(), false), f.getArity()));
                }
            }
        }

        private IGeneralizedRule convert(final LCTRSRule rule) throws NotConvertibleException {
            return IGeneralizedRule.create(
                (TRSFunctionApplication) this.convert(rule.left()).term(),
                this.convert(rule.right()).term(),
                rule.hasGuard() ? this.convert(rule.guard()).term() : null);
        }

        private Converted convert(final TRSTerm term) throws NotConvertibleException {
            if (term.isVariable()) {
                return new Converted(term, 1);
            }
            final TRSFunctionApplication app = (TRSFunctionApplication) term;
            final FunctionSymbol f = app.getRootSymbol();
            final Converted[] args = new Converted[f.getArity()];
            for (int i = 0; i < args.length; i++) {
                args[i] = this.convert(app.getArguments().get(i));
            }
            if (this.signature.isTermSymbol(f)) {
                return Converter.node(this.renaming.getOrDefault(f, f), args);
            }
            final LCTRSValue value = this.signature.getValue(f);
            if (value instanceof final LCTRSValue.BoolValue bool) {
                return new Converted(
                    bool.value()
                        ? PredefinedSemanticsFactory.BOOLEAN_TERM_TRUE
                        : PredefinedSemanticsFactory.BOOLEAN_TERM_FALSE,
                    1);
            }
            if (value instanceof final LCTRSValue.IntValue integer) {
                final TRSTerm constant = PredefinedSemanticsFactory.getIntTerm(
                    BigIntImmutable.create(integer.value()),
                    DomainFactory.INTEGERS);
                return new Converted(constant, 1);
            }
            final LCTRSTheoryOp op = this.signature.getTheoryOp(f);
            if (op == null) {
                throw NotConvertibleException.unsupported(this.signature.getName(f), f.getArity());
            }
            return switch (op.kind()) {
            case NOT -> this.bool(Func.Lnot, args);
            case AND -> this.bool(Func.Land, args);
            case OR -> this.bool(Func.Lor, args);
            case IMPLIES -> this.bool(Func.Lor, this.bool(Func.Lnot, args[0]), args[1]);
            case XOR -> this.bool(Func.Lnot, this.equivalent(args[0], args[1]));
            case EQUAL -> this.equality(op.sort(), args[0], args[1]);
            case DISTINCT -> LCTRSSort.BOOL.equals(op.sort())
                ? this.bool(Func.Lnot, this.equivalent(args[0], args[1]))
                : this.integer(Func.Neq, args);
            case NEGATE -> this.integer(Func.UnaryMinus, args);
            case ADD -> this.integer(Func.Add, args);
            case SUBTRACT -> this.integer(Func.Sub, args);
            case MULTIPLY -> this.integer(Func.Mul, args);
            case LESS_EQUAL -> this.integer(Func.Le, args);
            case LESS -> this.integer(Func.Lt, args);
            case GREATER_EQUAL -> this.integer(Func.Ge, args);
            case GREATER -> this.integer(Func.Gt, args);
            // div and mod round differently in ITRSs; the others have no counterpart
            default -> throw NotConvertibleException.unsupported(this.signature.getName(f), f.getArity());
            };
        }

        /**
         * @return the equality of the two terms of the given sort, which is Bool or Int
         */
        private Converted equality(final LCTRSSort sort, final Converted a, final Converted b)
            throws NotConvertibleException
        {
            return LCTRSSort.BOOL.equals(sort) ? this.equivalent(a, b) : this.integer(Func.Eq, a, b);
        }

        /**
         * @return the term <code>(a && b) || (!a && !b)</code>
         */
        private Converted equivalent(final Converted a, final Converted b) throws NotConvertibleException {
            return this.bool(
                Func.Lor,
                this.bool(Func.Land, a, b),
                this.bool(Func.Land, this.bool(Func.Lnot, a), this.bool(Func.Lnot, b)));
        }

        private Converted bool(final Func func, final Converted... args) throws NotConvertibleException {
            return this.apply(func, DomainFactory.BOOLEAN, args);
        }

        private Converted integer(final Func func, final Converted... args) throws NotConvertibleException {
            return this.apply(func, DomainFactory.INTEGERS, args);
        }

        /**
         * @return the application of the pre-defined function on the given domain to the arguments
         */
        private Converted apply(final Func func, final Domain domain, final Converted... args)
            throws NotConvertibleException
        {
            final FunctionSymbol f = FunctionSymbol.create(func.getName(), func.getArity());
            this.predefined.computeIfAbsent(
                f,
                key -> PredefinedSemanticsFactory.getFunction(
                    func,
                    ImmutableCreator.create(Collections.nCopies(func.getArity(), domain))));
            return Converter.node(f, args);
        }

        /**
         * @return the application of f to the arguments, whose size is checked before it is built
         */
        private static Converted node(final FunctionSymbol f, final Converted... args) throws NotConvertibleException {
            long size = 1;
            final TRSTerm[] terms = new TRSTerm[args.length];
            for (int i = 0; i < args.length; i++) {
                size += args[i].size();
                terms[i] = args[i].term();
            }
            // the arguments are within the bound, so the sum cannot overflow
            if (size > LCTRSToITRSProcessor.MAX_CONVERTED_SIZE) {
                throw new NotConvertibleException("A converted term has more than "
                    + LCTRSToITRSProcessor.MAX_CONVERTED_SIZE + " symbols.");
            }
            return new Converted(TRSTerm.createFunctionApplication(f, terms), size);
        }

    }

    /**
     * The proof of the conversion.
     */
    private static class LCTRSToITRSProof extends Proof.DefaultProof {

        private final Map<FunctionSymbol, FunctionSymbol> renaming;

        private final FunctionSymbol entrypoint;

        private LCTRSToITRSProof(final Map<FunctionSymbol, FunctionSymbol> renaming, final FunctionSymbol entrypoint) {
            this.renaming = renaming;
            this.entrypoint = entrypoint;
            this.setShortName("LCTRSToITRSProof");
            this.setLongName("LCTRS to ITRS");
        }

        @Override
        public String export(final Export_Util o, final VerbosityLevel level) {
            final StringBuilder res = new StringBuilder();
            res.append("Converted the LCTRS to an ITRS: the sorts are dropped, the theory symbols become the ");
            res.append("pre-defined symbols and the guards become conditions. ");
            res.append("Like the LCTRS, the ITRS is evaluated innermost.");
            if (this.entrypoint != null) {
                res.append(" The entrypoint ").append(o.escape(this.entrypoint.getName()));
                res.append(" is ignored, i.e., all terms are regarded as start terms.");
            }
            if (!this.renaming.isEmpty()) {
                res.append(o.linebreak()).append("The following function symbols were renamed:");
                for (final Map.Entry<FunctionSymbol, FunctionSymbol> entry : this.renaming.entrySet()) {
                    res.append(o.linebreak()).append(o.escape(entry.getKey().getName())).append(" ");
                    res.append(o.rightarrow()).append(" ").append(o.escape(entry.getValue().getName()));
                }
            }
            return res.toString();
        }

    }

}

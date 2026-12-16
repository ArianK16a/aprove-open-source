package aprove.verification.dpframework.LCTRSProblem.Processors;

import java.util.*;

import aprove.solver.Engines.*;
import aprove.strategies.Abortions.*;
import aprove.verification.dpframework.BasicStructures.*;
import aprove.verification.dpframework.LCTRSProblem.*;
import aprove.verification.oldframework.BasicStructures.*;
import aprove.verification.oldframework.Logic.*;
import aprove.verification.oldframework.Utility.GenericStructures.*;

/**
 * Asks an SMT solver whether logical terms of an LCTRS are satisfiable. The terms are written in SMT-LIB,
 * with the logic of the theories of the LCTRS. The answers are cached, and the number of solver calls can
 * be bounded.
 *
 * <p>Everything that is not an answer <code>unsat</code> counts as "not shown unsatisfiable": an answer
 * <code>sat</code> or <code>unknown</code>, a failure of the solver, and a call beyond the budget.</p>
 */
final class LCTRSSmt {

    /**
     * Runs an SMT solver on a complete script.
     */
    @FunctionalInterface
    interface Solver {

        /**
         * @return YES for sat, NO for unsat, MAYBE for unknown, or null if the solver failed
         */
        YNM solve(String script, Abortion aborter) throws AbortionException;

    }

    /** The solver of {@link SMTLIBEngine}, by default z3. */
    static final Solver SMTLIB = (script, aborter) -> {
        // The script sets the logic. SMTLIBEngine ignores the separate logic argument.
        final Pair<YNM, Map<String, String>> answer = new SMTLIBEngine().solve(script, null, aborter);
        return answer == null ? null : answer.x;
    };

    private final LCTRSSignature signature;

    /** The time limit of the solver for one call in milliseconds. */
    private final int timeout;

    /** The number of calls of the solver after which no new script is checked. */
    private final int maxCalls;

    private final Solver solver;

    /** The answers for the scripts that were already checked. */
    private final Map<String, Boolean> unsatisfiable = new LinkedHashMap<>();

    /**
     * @param timeout the time limit of the solver for one call in milliseconds
     * @param maxCalls the number of calls of the solver after which no new script is checked
     * @param solver usually {@link #SMTLIB}
     */
    LCTRSSmt(final LCTRSSignature signature, final int timeout, final int maxCalls, final Solver solver) {
        this.signature = signature;
        this.timeout = timeout;
        this.maxCalls = maxCalls;
        this.solver = solver;
    }

    /**
     * @return the number of calls of the solver so far
     */
    int getCalls() {
        return this.unsatisfiable.size();
    }

    /**
     * A conjunction of logical terms.
     *
     * @param terms the conjuncts, terms of sort Bool
     * @param sorts the sorts of their variables
     */
    record Conjunction(List<TRSTerm> terms, Map<TRSVariable, LCTRSSort> sorts) {
    }

    /**
     * Asks with a single call of the solver whether one of the conjunctions is satisfiable.
     *
     * @return true iff the solver showed that all conjunctions are unsatisfiable; false if one is satisfiable,
     * the solver gave no answer or the budget of calls is used up
     */
    boolean areUnsatisfiable(final List<Conjunction> conjunctions, final Abortion aborter) throws AbortionException {
        // Satisfying one disjunct is enough, so the conjunctions may share their constants.
        final Set<String> declarations = new LinkedHashSet<>();
        final StringBuilder disjunction = new StringBuilder("(or false");
        for (final Conjunction conjunction : conjunctions) {
            disjunction.append("\n  (and true");
            for (final TRSTerm term : conjunction.terms()) {
                disjunction.append(' ');
                this.appendTerm(term, conjunction.sorts(), disjunction, declarations);
            }
            disjunction.append(')');
        }
        disjunction.append(')');
        final String script = "(set-option :timeout " + this.timeout + ")\n"
            + "(set-logic " + this.signature.theories().getSmtLogic() + ")\n"
            + String.join("", declarations)
            + "(assert " + disjunction + ")\n(check-sat)\n";
        final Boolean cached = this.unsatisfiable.get(script);
        if (cached != null) {
            return cached;
        }
        if (this.getCalls() >= this.maxCalls) {
            return false;
        }
        final boolean unsat = this.solver.solve(script, aborter) == YNM.NO;
        this.unsatisfiable.put(script, unsat);
        return unsat;
    }

    /**
     * Appends the term in SMT-LIB to res and the declarations of its variables to declarations. The name of a
     * constant includes its sort, since a variable can have different sorts in different conjunctions.
     */
    private void appendTerm(
        final TRSTerm term,
        final Map<TRSVariable, LCTRSSort> sorts,
        final StringBuilder res,
        final Set<String> declarations)
    {
        if (term.isVariable()) {
            final LCTRSSort sort = sorts.get(term);
            if (sort == null) {
                throw new IllegalArgumentException("The variable " + term + " has no sort.");
            }
            final String name = "|" + ((TRSVariable) term).getName() + ":" + sort + "|";
            declarations.add("(declare-const " + name + " " + sort + ")\n");
            res.append(name);
            return;
        }
        final TRSFunctionApplication app = (TRSFunctionApplication) term;
        final FunctionSymbol f = app.getRootSymbol();
        final LCTRSValue value = this.signature.getValue(f);
        if (value != null) {
            res.append(value.toSmtLib());
            return;
        }
        final LCTRSTheoryOp op = this.signature.getTheoryOp(f);
        if (op != null && op.kind() == LCTRSTheoryOp.Kind.DIVISIBLE) {
            // Z3 does not know divisible; the index is positive, so this is equivalent
            res.append("(= (mod ");
            this.appendTerm(app.getArgument(0), sorts, res, declarations);
            res.append(' ').append(op.index()).append(") 0)");
            return;
        }
        res.append('(').append(this.signature.getName(f));
        for (final TRSTerm arg : app.getArguments()) {
            res.append(' ');
            this.appendTerm(arg, sorts, res, declarations);
        }
        res.append(')');
    }

}

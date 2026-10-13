package aprove.verification.dpframework.LCTRSProblem;

import static org.junit.Assert.*;

import java.io.*;
import java.util.*;

import aprove.input.Utility.*;
import aprove.prooftree.Obligations.*;
import aprove.strategies.Abortions.*;
import aprove.strategies.ExecutableStrategies.*;
import aprove.verification.dpframework.*;
import aprove.verification.dpframework.BasicStructures.*;
import aprove.verification.oldframework.BasicStructures.*;
import aprove.verification.oldframework.Logic.*;

/**
 * Helpers for the tests of LCTRSs: parsing inputs in the ARI format and running processors.
 */
public final class LctrsTesting {

    private LctrsTesting() {
    }

    /**
     * Parses the input with the translator for <code>.ari</code> files.
     *
     * @return the translator after the translation, with its state and errors
     */
    public static aprove.verification.oldframework.Input.Translator translate(final String ari) throws Exception {
        final aprove.input.Programs.ari.Translator translator = new aprove.input.Programs.ari.Translator();
        translator.translate(new StringReader(ari));
        return translator;
    }

    /**
     * @return the LCTRS of the input, which must have no errors
     */
    public static LCTRSProblem parse(final String ari) throws Exception {
        final var translator = LctrsTesting.translate(ari);
        assertTrue(translator.getErrors().toString(), translator.getErrors().isEmpty());
        assertTrue(String.valueOf(translator.getState()), translator.getState() instanceof LCTRSProblem);
        return (LCTRSProblem) translator.getState();
    }

    /**
     * @return the messages of the errors of the input, which must have at least one
     */
    public static List<String> errors(final String ari) throws Exception {
        final var translator = LctrsTesting.translate(ari);
        final List<String> res = new ArrayList<>();
        for (final ParseError error : translator.getErrors()) {
            res.add(error.getMessage());
        }
        assertFalse("expected errors for:\n" + ari, res.isEmpty());
        return res;
    }

    /**
     * The integration tests that need an SMT solver are skipped without z3, which {@link
     * aprove.solver.Engines.SMTLIBEngine} runs from the PATH.
     */
    public static void assumeZ3() {
        final String path = System.getenv("PATH");
        boolean found = false;
        for (final String directory : path == null ? new String[0] : path.split(File.pathSeparator)) {
            found |= new File(directory, "z3").canExecute();
        }
        org.junit.Assume.assumeTrue("z3 is not on the PATH", found);
    }

    public static Result process(final Processor processor, final BasicObligation obligation)
        throws AbortionException
    {
        assertTrue(processor.isApplicable(obligation));
        return processor.process(obligation, new BasicObligationNode(obligation), AbortionFactory.create(), null);
    }

    public static boolean isSuccess(final Result result) {
        return result.getStrategy() instanceof Success;
    }

    public static Implication implication(final Result result) {
        return result.getObligationChild().getImplication();
    }

    /**
     * @return the obligations that remain after a successful result
     */
    public static List<BasicObligation> obligations(final Result result) {
        assertTrue("the processor was not successful", LctrsTesting.isSuccess(result));
        final List<BasicObligation> res = new ArrayList<>();
        for (final BasicObligationNode node : ((Success) result.getStrategy()).getPositions()) {
            res.add(node.getBasicObligation());
        }
        return res;
    }

    /**
     * @return the only rule of the LCTRS whose left-hand side has the given root
     */
    public static LCTRSRule rule(final Collection<LCTRSRule> rules, final String root) {
        LCTRSRule res = null;
        for (final LCTRSRule rule : rules) {
            if (rule.left().getRootSymbol().getName().equals(root)) {
                assertNull("more than one rule for " + root, res);
                res = rule;
            }
        }
        assertNotNull("no rule for " + root, res);
        return res;
    }

    public static Set<String> names(final Collection<TRSVariable> variables) {
        final Set<String> res = new TreeSet<>();
        variables.forEach(variable -> res.add(variable.getName()));
        return res;
    }

}

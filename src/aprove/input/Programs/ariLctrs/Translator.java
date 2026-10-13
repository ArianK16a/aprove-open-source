package aprove.input.Programs.ariLctrs;

import java.io.*;

import org.antlr.runtime.*;

import aprove.input.Generated.ariLctrs.*;
import aprove.input.Programs.ariTrs.*;
import aprove.input.Utility.*;
import aprove.verification.dpframework.LCTRSProblem.*;
import aprove.verification.oldframework.Input.*;
import aprove.verification.oldframework.Input.Translator.*;

/**
 * Translator for logically constrained TRSs in the ARI format. The result is an {@link LCTRSProblem}.
 * Files with the extension <code>ari</code> are passed on to this translator by
 * {@link aprove.input.Programs.ari.Translator} if they declare the format LCTRS.
 */
public class Translator extends TranslatorSkeleton {

    @Override
    public Language getLanguage() {
        return Language.LCTRS;
    }

    @Override
    public void translate(final Reader reader) {
        try {
            final ariLctrsLexer lexer = new ariLctrsLexer(new ANTLRReaderStream(reader));
            final ariLctrsParser parser = new ariLctrsParser(new CommonTokenStream(lexer));
            final LctrsBuilder builder = new LctrsBuilder();
            try {
                parser.lctrs(builder);
            } finally {
                // an unexpected character is often the cause of a syntax error
                for (final RecognitionException re : lexer.getLexerErrors()) {
                    this.addError(re, "Unexpected character");
                }
            }
            final LCTRSProblem problem = builder.build();
            this.getErrors().addAll(builder.getErrors());
            final LCTRSProblem overridden = problem == null ? null : this.applyCliOverrides(problem);
            if (!this.hasErrors()) {
                this.setState(overridden);
            }
        } catch (final StackOverflowError e) {
            // only a last resort: the parser limits the nesting of terms
            this.addError(RawTerm.tooDeepMessage());
        } catch (final RecognitionException re) {
            this.addError(re, "Syntax error at " + (re.token == null ? "this position" : re.token.getText()));
        } catch (final IOException e) {
            final ParseError pe = new ParseError();
            pe.setMessage(e.getMessage());
            this.getErrors().add(pe);
        }
    }

    /**
     * Applies the command line options <code>--rewrite-strategy</code>, <code>--goal</code> and
     * <code>--startterm</code> (see {@link CliOverrides}), and reports the values that are not supported for
     * LCTRSs instead of ignoring them.
     *
     * @return the problem with the rewrite strategy and the start terms of the options
     */
    private LCTRSProblem applyCliOverrides(final LCTRSProblem problem) {
        final CliOverrides overrides = CliOverrides.get();
        if (overrides == null) {
            return problem;
        }
        LCTRSProblem res = problem;
        if (overrides.goal != null && !overrides.goal.equals("termination")) {
            this.addError("Unsupported: only the goal termination is supported for LCTRSs, not " + overrides.goal
                + ".");
        }
        if (overrides.rewriteStrategy != null) {
            switch (overrides.rewriteStrategy) {
            case "full" -> res = res.withStrategy(LCTRSProblem.Strategy.FULL);
            case "innermost" -> res = res.withStrategy(LCTRSProblem.Strategy.INNERMOST);
            default -> this.addError("Unsupported: the rewrite strategy " + overrides.rewriteStrategy
                + " is not supported for LCTRSs, only full and innermost.");
            }
        }
        if (overrides.startTerm != null) {
            switch (overrides.startTerm) {
            case "all" -> res = res.withEntrypoint(null);
            default -> this.addError("Unsupported: the start terms " + overrides.startTerm
                + " are not supported for LCTRSs, only all.");
            }
        }
        return res;
    }

    private void addError(final String message) {
        final ParseError pe = new ParseError(ParseError.ERROR);
        pe.setMessage(message);
        this.getErrors().add(pe);
    }

    private void addError(final RecognitionException re, final String message) {
        final ParseError pe = new ParseError();
        pe.setLine(re.line);
        pe.setColumn(re.charPositionInLine);
        pe.setMessage(message);
        this.getErrors().add(pe);
    }

}

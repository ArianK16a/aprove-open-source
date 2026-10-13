package aprove.input.Programs.ari;

import static org.junit.Assert.*;

import java.io.*;

import org.junit.*;

import aprove.input.Programs.ariTrs.*;
import aprove.verification.dpframework.LCTRSProblem.*;
import aprove.verification.oldframework.Input.*;

public class TranslatorTest {

    private static final String LCTRS = """
        (theory Ints)
        (fun f (-> Int Int))
        (rule (f x) (f (- x 1)) :guard (> x 0))
        """;

    @After
    public void clearOverrides() {
        CliOverrides.clear();
    }

    @Test
    public void declaredFormat() {
        assertEquals("LCTRS", Translator.declaredFormat("(format LCTRS)"));
        assertEquals("LCTRS", Translator.declaredFormat("(format LCTRS :smtlib 2.6)"));
        assertEquals("TRS", Translator.declaredFormat("  ; a comment\n(format TRS)"));
        assertEquals("CTRS", Translator.declaredFormat("(format CTRS oriented)"));
        assertEquals("higher-order", Translator.declaredFormat("(format higher-order)"));
        assertEquals("LCTRS", Translator.declaredFormat("( format\tLCTRS)"));
        assertNull(Translator.declaredFormat(""));
        assertNull(Translator.declaredFormat("(fun f 1)"));
        assertNull(Translator.declaredFormat("(format)"));
        assertNull(Translator.declaredFormat("x (format LCTRS)"));
    }

    @Test
    public void commentInsideTheFormatDeclaration() throws Exception {
        assertEquals("LCTRS", Translator.declaredFormat("(format ; comment\nLCTRS)"));
        LctrsTesting.parse("(format ; comment\nLCTRS)\n" + TranslatorTest.LCTRS);
    }

    @Test
    public void commentsBeforeTheFormatDeclaration() throws Exception {
        LctrsTesting.parse("; first\n;second\n\n(format LCTRS)\n" + TranslatorTest.LCTRS);
    }

    @Test
    public void carriageReturnsEndComments() throws Exception {
        assertEquals("LCTRS", Translator.declaredFormat("; a comment\r(format LCTRS)"));
        LctrsTesting.parse(("; a comment\n(format LCTRS)\n" + TranslatorTest.LCTRS).replace('\n', '\r'));
    }

    @Test
    public void longWhitespaceBeforeTheFormatDeclaration() throws Exception {
        // the regular expression that was used before exhausted the stack
        LctrsTesting.parse(" ".repeat(20_000) + "(format LCTRS)\n" + TranslatorTest.LCTRS);
        LctrsTesting.parse(";\n".repeat(20_000) + "(format LCTRS)\n" + TranslatorTest.LCTRS);
    }

    @Test
    public void otherFormatsGoToTheTrsTranslator() throws Exception {
        final var translator = LctrsTesting.translate("(format TRS)\n(fun f 1)\n(rule (f x) x)\n");
        assertTrue(translator.getErrors().toString(), translator.getErrors().isEmpty());
        assertNotNull(translator.getState());
        assertFalse(translator.getState() instanceof LCTRSProblem);
        assertEquals(Language.QTRS, translator.getLanguage());
    }

    @Test
    public void missingFormatGoesToTheTrsTranslator() throws Exception {
        // the TRS translator decides, as before the format dispatch
        final var translator = LctrsTesting.translate("(fun f 1)\n(rule (f x) x)\n");
        assertFalse(translator.getState() instanceof LCTRSProblem);
        assertEquals(Language.QTRS, translator.getLanguage());
    }

    @Test
    public void defaultIsFullRewritingFromAllTerms() throws Exception {
        final LCTRSProblem problem = LctrsTesting.parse("(format LCTRS)\n" + TranslatorTest.LCTRS);
        assertEquals(LCTRSProblem.Strategy.FULL, problem.getStrategy());
        assertEquals(Language.LCTRS, LctrsTesting.translate("(format LCTRS)\n" + TranslatorTest.LCTRS).getLanguage());
    }

    @Test
    public void rewriteStrategyOverride() throws Exception {
        CliOverrides.set(null, "innermost", null);
        assertEquals(
            LCTRSProblem.Strategy.INNERMOST,
            LctrsTesting.parse("(format LCTRS)\n" + TranslatorTest.LCTRS).getStrategy());
        CliOverrides.clear();
        CliOverrides.set(null, "full", null);
        assertEquals(
            LCTRSProblem.Strategy.FULL,
            LctrsTesting.parse("(format LCTRS)\n" + TranslatorTest.LCTRS).getStrategy());
        CliOverrides.clear();
        CliOverrides.set(null, "outermost", null);
        assertTrue(LctrsTesting.errors("(format LCTRS)\n" + TranslatorTest.LCTRS).get(0).startsWith("Unsupported:"));
    }

    @Test
    public void goalOverride() throws Exception {
        CliOverrides.set("termination", null, null);
        LctrsTesting.parse("(format LCTRS)\n" + TranslatorTest.LCTRS);
        CliOverrides.clear();
        CliOverrides.set("complexity", null, null);
        assertTrue(LctrsTesting.errors("(format LCTRS)\n" + TranslatorTest.LCTRS).get(0).startsWith("Unsupported:"));
    }

    @Test
    public void startTermOverride() throws Exception {
        final String withEntrypoint = "(format LCTRS)\n"
            + TranslatorTest.LCTRS.replace("(rule", "(entrypoint f)\n(rule");
        assertNotNull(LctrsTesting.parse(withEntrypoint).getEntrypoint());
        CliOverrides.set(null, null, "all");
        assertNull(LctrsTesting.parse(withEntrypoint).getEntrypoint());
        CliOverrides.clear();
        CliOverrides.set(null, null, "basic");
        assertTrue(LctrsTesting.errors(withEntrypoint).get(0).startsWith("Unsupported:"));
    }

}

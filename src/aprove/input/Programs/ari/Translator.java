package aprove.input.Programs.ari;

import java.io.*;

import aprove.input.Utility.*;
import aprove.verification.oldframework.Input.*;
import aprove.verification.oldframework.Input.Translator.*;

/**
 * Translator for files in the ARI format (<code>.ari</code>): it reads the declared format and passes the
 * input on to the translator of that format.
 *
 * <p>Logically constrained TRSs (<code>(format LCTRS)</code>) go to {@link aprove.input.Programs.ariLctrs},
 * all other inputs, including those with an unknown or without a format declaration, to
 * {@link aprove.input.Programs.ariTrs}, which reports the errors.</p>
 */
public class Translator extends TranslatorSkeleton {

    private aprove.verification.oldframework.Input.Translator delegate;

    @Override
    public Language getLanguage() {
        return this.delegate == null ? null : this.delegate.getLanguage();
    }

    @Override
    public void translate(final Reader reader) throws TranslationException {
        final String text;
        try {
            text = Translator.readAll(reader);
        } catch (final IOException e) {
            final ParseError pe = new ParseError();
            pe.setMessage(e.getMessage());
            this.getErrors().add(pe);
            return;
        }
        this.delegate = "LCTRS".equals(Translator.declaredFormat(text))
            ? new aprove.input.Programs.ariLctrs.Translator()
            : new aprove.input.Programs.ariTrs.Translator();
        this.delegate.setProtoAnnotation(this.getProtoAnnotation());
        this.delegate.translate(new StringReader(text));
        this.getErrors().addAll(this.delegate.getErrors());
        this.setState(this.delegate.getState());
    }

    /**
     * Reads the name of the format of an input in the ARI format, which is declared by the first item
     * <code>(format name ...)</code>. Only whitespace and comments may precede it.
     *
     * <p>This is a loop over the characters, not a regular expression, so that long inputs cannot exhaust
     * the stack.</p>
     *
     * @return the name, or null if the input does not start with a format declaration
     */
    public static String declaredFormat(final CharSequence text) {
        int i = Translator.skip(text, 0);
        if (i >= text.length() || text.charAt(i) != '(') {
            return null;
        }
        i = Translator.skip(text, i + 1);
        final int keywordEnd = Translator.symbolEnd(text, i);
        if (!"format".contentEquals(text.subSequence(i, keywordEnd))) {
            return null;
        }
        i = Translator.skip(text, keywordEnd);
        final int nameEnd = Translator.symbolEnd(text, i);
        return nameEnd > i ? text.subSequence(i, nameEnd).toString() : null;
    }

    /**
     * @return the first position from i on that is neither whitespace nor in a comment
     */
    private static int skip(final CharSequence text, final int start) {
        int i = start;
        while (i < text.length()) {
            final char c = text.charAt(i);
            if (c == ';') {
                // a comment ends at the end of the line, which may also be a carriage return
                while (i < text.length() && text.charAt(i) != '\n' && text.charAt(i) != '\r') {
                    i++;
                }
            } else if (Character.isWhitespace(c)) {
                i++;
            } else {
                break;
            }
        }
        return i;
    }

    /**
     * @return the end of the symbol that starts at position i (i itself if there is none)
     */
    private static int symbolEnd(final CharSequence text, final int start) {
        int i = start;
        while (i < text.length()) {
            final char c = text.charAt(i);
            if (Character.isWhitespace(c) || c == '(' || c == ')' || c == ';' || c == '"' || c == '|') {
                break;
            }
            i++;
        }
        return i;
    }

    private static String readAll(final Reader reader) throws IOException {
        final StringBuilder res = new StringBuilder();
        final char[] buffer = new char[8192];
        int n;
        while ((n = reader.read(buffer)) != -1) {
            res.append(buffer, 0, n);
        }
        return res.toString();
    }

}

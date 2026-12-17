package aprove.test;

import java.io.*;
import java.nio.charset.*;
import java.nio.file.*;
import java.util.*;
import java.util.concurrent.*;

/**
 * Runs AProVE in a separate JVM on the class path of the tests, for end-to-end tests of strategies and
 * processors. A separate JVM is needed since AProVE keeps global state (options, thread pools, symbols).
 */
public final class AproveRunner {

    private AproveRunner() {
    }

    /**
     * The outcome of a run. Its string form shows all of it, for the messages of failed assertions.
     *
     * @param output the standard output; its first line is the answer (YES, NO, MAYBE, ...)
     */
    public record Run(int exitStatus, String output, String errors) {

        /**
         * @return the lines in which the strategy reports that a processor failed with an exception
         */
        public List<String> processorErrors() {
            return this.errors.lines().filter(line -> line.contains("with some error.")).toList();
        }

        @Override
        public String toString() {
            return "exit status " + this.exitStatus + "\n--- output ---\n" + this.output + "\n--- errors ---\n"
                + this.errors;
        }

    }

    /**
     * Runs <code>aprove.Main -m wst -p plain</code>.
     *
     * @param input the content of the input file
     * @param extension the extension of the input file without the dot, which selects the frontend
     * @param strategy the content of a strategy file, or null for the default strategy
     * @param timeoutSeconds the time limit given to AProVE
     * @param extraArguments further command line arguments, e.g. <code>--rewrite-strategy innermost</code>
     */
    public static Run run(
        final String input,
        final String extension,
        final String strategy,
        final int timeoutSeconds,
        final String... extraArguments) throws IOException, InterruptedException
    {
        final Path dir = Files.createTempDirectory("aprove-test");
        try {
            final Path inputFile = dir.resolve("input." + extension);
            Files.writeString(inputFile, input, StandardCharsets.UTF_8);
            final List<String> command = new ArrayList<>();
            command.add(Path.of(System.getProperty("java.home"), "bin", "java").toString());
            command.add("-ea");
            command.add("-cp");
            command.add(System.getProperty("java.class.path"));
            command.add("aprove.Main");
            command.addAll(List.of("-m", "wst", "-p", "plain", "-t", Integer.toString(timeoutSeconds)));
            if (strategy != null) {
                final Path strategyFile = dir.resolve("test.strategy");
                Files.writeString(strategyFile, strategy, StandardCharsets.UTF_8);
                command.addAll(List.of("-s", strategyFile.toString()));
            }
            command.addAll(List.of(extraArguments));
            command.add(inputFile.toString());
            final Process process = new ProcessBuilder(command).directory(dir.toFile()).start();
            final CompletableFuture<String> output = AproveRunner.read(process.getInputStream());
            final CompletableFuture<String> errors = AproveRunner.read(process.getErrorStream());
            if (!process.waitFor(timeoutSeconds + 30L, TimeUnit.SECONDS)) {
                process.destroyForcibly();
                throw new IOException("AProVE did not stop within " + (timeoutSeconds + 30) + " seconds.");
            }
            return new Run(process.exitValue(), output.join(), errors.join());
        } finally {
            try (var files = Files.walk(dir)) {
                files.sorted(Comparator.reverseOrder()).forEach(file -> file.toFile().delete());
            }
        }
    }

    /**
     * Reads a stream of the process in the background, so that a full pipe cannot block the process.
     */
    private static CompletableFuture<String> read(final InputStream stream) {
        return CompletableFuture.supplyAsync(() -> {
            try (stream) {
                return new String(stream.readAllBytes(), StandardCharsets.UTF_8);
            } catch (final IOException e) {
                throw new UncheckedIOException(e);
            }
        });
    }

}

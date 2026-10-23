/**
 * Termination of logically constrained term rewrite systems (LCTRSs), as given in the ARI format.
 *
 * <p><b>From the input to the proof:</b></p>
 * <ol>
 * <li>{@link aprove.input.Programs.ariLctrs.LctrsBuilder} collects the declarations of the input, and
 * <code>LctrsResolver</code> resolves the names and sorts of the rules.</li>
 * <li>The result is an {@link aprove.verification.dpframework.LCTRSProblem.LCTRSProblem} with full
 * rewriting.</li>
 * <li>{@link aprove.verification.dpframework.LCTRSProblem.Processors.LCTRSInnermostSwitchProcessor} switches
 * to innermost rewriting if this does not change termination.</li>
 * <li>{@link aprove.verification.dpframework.LCTRSProblem.Processors.LCTRSToITRSProcessor} converts the
 * innermost LCTRS into an ITRS, which the existing strategy for ITRSs analyzes.</li>
 * </ol>
 *
 * <p><b>The model:</b> a problem has a signature
 * ({@link aprove.verification.dpframework.LCTRSProblem.LCTRSSignature}) and rules
 * ({@link aprove.verification.dpframework.LCTRSProblem.LCTRSRule}). The signature consists of the declared
 * sorts and symbols and of the background theory
 * ({@link aprove.verification.dpframework.LCTRSProblem.LCTRSBackgroundTheory}), which provides the theory sorts, the
 * values and the operations of SMT-LIB. Terms are ordinary <code>TRSTerm</code>s; the signature tells which
 * function symbols are values or operations.</p>
 *
 * <p><b>Not in the default strategy:</b>
 * {@link aprove.verification.dpframework.LCTRSProblem.Processors.LCTRSDependencyPairsProcessor} computes
 * dependency pairs directly on the LCTRS, as an
 * {@link aprove.verification.dpframework.LCTRSProblem.LCTRSDPProblem}.
 * {@link aprove.verification.dpframework.LCTRSProblem.Processors.LCTRSDependencyGraphProcessor} splits such a
 * problem into the strongly connected components of its dependency graph.</p>
 */
package aprove.verification.dpframework.LCTRSProblem;

## Wrong

1. **Table 1, last row, and line 17.** The two statements about tests are proved only for the reading with no stray mass.
   - `covering_test_accepts` assumes `Hypothesis (coveredSets N r) μ ε 0`, which means all of the mass is within ε.
   - `no_confirmation` rules out exact confirmation only for δ = 0. Its alternatives fail by η/2, which breaks the δ reading only when η > 2δ, so for δ > 0 the bound stays finite.
   - Line 28 defines "near" with a stray fraction δ, and for δ > 0 the covering test fails. `iid_coverAccept_ge` only guarantees acceptance with probability (1 − δ)^n. If the stray δ is spread out, the test rejects a distribution that satisfies the hypothesis, with probability tending to 1.
   - Nothing in `lean/` proves either cell for δ > 0.

   **Fix:** add "with no stray mass (δ = 0)" and "when it fails by a margin η at distance r + 2ε" to the cell or to the note under the table. Add a line to "What could sink it": the reading we test is stricter than the "most of its mass" reading of [Loaiza24].

2. **Line 77: "we cannot state that step in Lean" is false at the pinned Mathlib.**
   - Mathlib has `Manifold.IsSmoothEmbedding` in `Mathlib/Geometry/Manifold/SmoothEmbedding.lean`. With it you can state, in Mathlib's own terms, that the image of a C¹ embedding of a second-countable d-manifold, d < D, has volume zero.
   - The [FMN16] definition that line 41 already uses can also be written down directly. Take a chart φ on U with a differentiable inverse ψ and φ(M ∩ U) = A ∩ φ(U). Then M ∩ U = ψ(A ∩ φ(U)), which is `LocallyLowerDim` at once.
   - The author's rule is that any math should be Lean-verifiable, so prove the step. At the least, write "we did not" instead of "we cannot".
   - The same paragraph says "One step is not in Lean", but Corollary 6 of [FMN16] (claim 5) is a second.
   - Lines 19 and 30 ("a machine-checked proof in every cell") need the same exception for the manifold reading of rows 3 and 4.

## Needs a qualification

1. **Line 30, what is already in print.** The ledger lists three sources the plan doesn't mention here:
   - [KRW19], on "space-filling manifolds", and [EED22], on a curve "so interwoven that it looks as a d-dimensional manifold". Both state the idea behind row 2 informally.
   - [AIE26], described in the ledger as "the closest result we found to our first claim".

   Add one sentence naming them so the novelty claim stays fair.
2. **Line 84, B1.** "Two cases that do not meet" reads as "the two cases can't both hold". The source says "at least one must be" true, and both can be. Write: "two cases of which at least one holds and both may, so it does not decide exactly".
3. **Line 84, B3.** The ledger also quotes [FMN16]: "the bounds here are linear in the dimension d rather than exponential in it". B3 predicted growth "at least exponentially in d". Before scoring B3 as held, say what that sentence refers to, and why the V/τ^d term in N_p (with τ < 1) still makes B3 hold.
4. **Claim 5 and line 42.** Corollary 6 is stated for the [FMN16] class G: boundaryless C² submanifolds of the unit ball. Say that this is the manifold class, not every manifold of bounded dimension, volume and reach.
5. **Lines 95–109: the extra Methods part.** The twelve-part format has no Methods part. Placing it after part 4 also means parts 3 and 4 use "covered by N balls", "fails by a margin" and "test" before they are defined. Either fold the short definitions into the start of part 4, or mark the extra part `[AUTHOR NEEDED]`.
6. **D ≥ 2 in rows 1–2 and claim 1(c).** With D = 1 a graph curve is the whole line, so row 1's "false when there is a density" fails there. Claim 1(a) allows D ≥ 1. State D ≥ 2 wherever the curve has to be lower-dimensional.

## Wants more

1. The three-part "answer we expect" at the top of `records/predictions.md` is the real advance prediction for the abstract, but the plan counts only the A, B and C items. Report how it fared:
   - Parts 1 and 2 held.
   - Compare part 3's "shrinks about like one over the sample size" with the 1/η lower bound and the N·ln n/η upper bound.
   - Untestability of the exact reading was not foreseen.
2. "What could sink it" could say that the covering test's gap includes the ball radius. The test accepts at distance ε and rejects only at r + 2ε. For manifolds, a smaller r means a larger N.

## Verdict

The plan is careful, and almost everything checks out.
- Every theorem I read says what the claims ledger says, hypotheses included, and `lake build` passes with the axiom audit.
- The numbers are right: 19,900 ≥ 19,867 for claim 3, 9·ln 19 ≈ 26.5 (so at least 27) for claim 4, and 10⁶/(2⁸·8!) ≈ 0.097 for the Gaussian.

Two things are wrong. The main table extends the test results to the stray-mass reading, where they are unproved and the covering test fails. And the plan says a step can't be stated in Lean when the pinned Mathlib can state it. Each fix is a sentence or a short lemma.

SCORE: 80

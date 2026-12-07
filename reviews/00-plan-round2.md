## Wrong
None.

## Needs a qualification
1. **Rows 3–4, Note 4 and line 17: for manifolds, the margin is measured against the stand-in class, not the manifold class.** The tests reject only a distribution that is far from every set covered by N balls (`FarFromAll`, the hypothesis of `covering_test_rejects` and `tolerant_test_rejects`).
   - Claim 5 gets the direction right. Note 4, though, says only that for manifolds the rows are "not machine-checked from end to end". That reads as "true once Corollary 6 is granted", and for the reject side it isn't.
   - Counterexample: put equal mass on N ≥ 2 tiny balls that are more than 2(1 + r + 2ε) apart. Every manifold of the [FMN16] class lies in the unit ball, so it comes within r + 2ε of at most one of them and leaves at least half the mass farther away. The covering test still accepts with probability 1.
   - So for manifolds there is a third gap, between the class and its cover, beside the gaps in distance and stray mass. [FMN16] has a gap of this kind too: V/C against CV, and Cτ against τ/C.
   - Fix: add one sentence to Note 4, and make "misses it by a margin" in line 17 point to it.
2. **Claim 3: "The covering test then rejects distributions that satisfy the hypothesis."**
   - It rejects some of them: those whose stray mass is spread out, with probability tending to 1. It accepts others for sure, such as any that also satisfies δ = 0.
   - No Lean theorem states this. It does follow from `covering_test_rejects` applied to the point-plus-spread distribution μ₀ built in the proof of `no_confirmation_stray`.
   - Fix: write "can reject some of them" and name that route, or add the short lemma.
3. **Line 73: "the proofs were attempted before any chunk was written".** This holds only for the first proofs. The proofs in `9815a6f` came after the first review of this plan, as line 75 says. Write "the first proofs".
4. **Line 101, B1.** The recorded forecast says "two cases that do not meet", and the bullet now gives the source's wording in its place. Keep the new wording, but quote the recorded words too. Then say that B1 counts as held on the reading "the cases leave a gap". On the reading "the cases cannot both hold", it is a partial miss.

## Wants more
1. **Line 112, the rate with stray mass.** Telling a coin of bias δ from one of bias δ + 2g takes on the order of δ/g² flips. That suggests the test's square-root rate is the true order when δ > 0, which would make part 3 of the expected answer a miss there. A Hellinger or KL bound for product measures in Lean would settle it.
2. **Claim 1(c), the noise sentence.** "Gives a distribution with a density" is `conv_absolutelyContinuous_vol`. Name it next to `not_onSet_of_noise`.
3. **Line 50.** Every graph curve is infinitely long, since ℓ(γ(t)) = t. "Nothing limits its length" must mean its length inside a bounded region, so say that.
4. **Line 118 and unused results.**
   - The list of results that were not predicted leaves out the δ = 0 and finite-values theorems from line 75, `no_confirmation_of_subset`, and `uniformBall_covered_not_submanifold`.
   - Three proved results back no claim: `exists_affineSubspace_through`, `nearSet_of_meanSq_le` and `CoveredBy.union`. Say which chunk uses each, or drop them.
5. **What the commits can show.**
   - `chunks/` and `reviews/` are untracked. So the commits can't show that reviews are "never edited", or that the first review came before `9815a6f`. Committing each review when it is saved would fix that.
   - `records/predictions.md` says it was written at 01:20 UTC, but its commit is at 01:18.

## Verdict
Every theorem I read says what the plan says it does, hypotheses included. The build passes with the axiom audit (199 declarations), and it also passed when I rebuilt it myself. Every worked number checks: 19,900 ≥ 19,867; 1,134 ≥ 1,118.6; 9 ln 19 ≈ 26.5; 94 ln 19 ≈ 276.8; (11/8) ln 19 ≈ 4.05; 10⁶/(2⁸·8!) ≈ 0.097. All the round-1 points are fixed. The one remaining point of substance is the first qualification: for manifolds, row 4's test can only reject distributions that are far from every set covered by the balls, not every distribution that is far from the manifold class. Table 1's notes should say so.

SCORE: 91

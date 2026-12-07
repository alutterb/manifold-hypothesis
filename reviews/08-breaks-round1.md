## Wrong
1. **Line 93 says more than `no_confirmation_stray_ball` proves. Line 69 drops the condition that limits it.** Line 93 says that for a test promised data in a ball, "when the class is small beside the ball", the number of samples grows without limit as the margin goes to zero.
   - **With no stray mass this holds.** The condition of `no_confirmation_ball`, N·((r + ε)/R)^D ≤ 1/2, does not involve η.
   - **With stray mass it does not.** Write s = N·((r + ε₁)/R)^D. `no_confirmation_stray_ball` and `_sq_ball` need s ≤ g. For a fixed class, ball and ε₁, s is a fixed positive number, so the theorems stop at g = s. The proved floor stops there as well:
     - about (1 − δ)/(2s)·ln((1 − α)/β) for the plain bound;
     - about δ(1 − δ)/(4s²)·ln((1 − α)²/β) for the bound with the square.
   - **The example of line 73 shows the size.** With D = 16 and r + ε₁ = 1/2, the square floor stops near 15,600.
   - **Line 69's "Only the tests have changed" leaves out this new condition on the class.**
   - **Fix:** limit line 93 to the case with no stray mass. Say that with stray mass the ball bounds hold only for g at least the share. Add this to "Data in a bounded region" under *Where it fails*.
2. **Line 97 contradicts the ledger.** It says "We opened no source for the method and cite none." The ledger entry for [GPVW12] quotes that paper's sentence on Le Cam's lemma. Its "Used for" line names this same method: "exhibiting two distributions that few samples cannot tell apart. Our lower bound is of this kind". **Fix:** cite [GPVW12] here, with the ledger's note that our proof is direct and does not use their lemma.

## Needs a qualification
1. **Lines 146 and 158 drop ε > 0 and δ > 0.** "The reading *near* is true of every distribution" needs these conditions. At distance zero the reading fails for every density. Line 38 records this as fixed in chunk 07, and line 150 already has the right wording; reuse it.
2. **Line 159 drops independence.** `not_onSet_isSubmanifold_of_noise` is about X + Z with Z independent of X. Noise that depends on the clean point can have a density and still leave the data on a curve. Line 29 records this condition. **Fix:** "Noise that is independent of the data and has a density".
3. **Line 108: "the hypothesis has no content".** Read as *on*, it is false for every distribution with a density, and that is content. Chunk 01's review raised this. **Fix:** "no content a sample can check".
4. **Line 148 drops chunk 06's caveat.** Chunk 06 said our theorems suggest a reason for the published gaps but do not prove one, because the gap in [FMN16] is in a mean squared distance and in the bounds on its class. `no_confirmation_stray` is also about tests over all of ℝ^D (see Wrong 1). **Fix:** add "by analogy" and that reason.
5. **Lines 89 and 136: "Four theorems" is too few.** `no_refutation_of_forall_finite_subset` (chunk 07) also needs a measurable rejection set. So do the lemmas behind `no_refutation_exact`. Name it, or write "four of the main theorems".
6. **Line 44 describes the Lean class wrongly.** `compactSubmanifolds d` contains every compact real-analytic submanifold of dimension d. `exists_compactSubmanifold_through_finite` states only that the manifold belongs to this class. That it is a moved round sphere appears only in the proof and the docstring. **Fix:** write "the ones we build are each a round sphere moved…". For "any class that contains our moved spheres" (lines 48 and 158), either state that form in Lean or say it is read off the proof.

## Wants more
1. **The limit in Wrong 1 can probably be removed for the covered class itself.** I have not checked this in Lean.
   - Let ρ be uniform on K ≥ 2(N − 1) points in B. Space them pairwise more than 2(r + ε₁) apart, and at least that far from x₀.
   - Every member within ε₁ of x₀ is then within ε₁ of at most N − 1 of these points (`card_le_of_coveredBy`). One member reaches exactly N − 1 at distance 0.
   - So both mixtures see the same far fraction p ≥ 1/2, and their weights differ by g/p. The condition no longer involves g.
   - This needs B to have room for the points, and it does not obviously extend to a manifold class.
2. **Line 3: list which theorems changed.** `sample_size_ge_of_sqDominated`, `no_confirmation_stray_sq` (with its covered version and example) and `no_confirmation_stray` were presented in chunk 06. They are changed or re-proved, not new. The decision log will need that list.
3. **Line 60: in the two proofs with stray mass, neither distribution stays in a bounded region.** The distribution that satisfies the hypothesis also puts δ of its mass on the large ball. So a test confined to a ball meets neither distribution, not just the second.

## Verdict
The new Lean results say what the chunk's theorem statements say. I checked `Confined.lean`, the two `_on` theorems, `OnSet.mix`, `onSet_dirac` and the changed `sample_size_ge_of_sqDominated` against the text. The step that drops measurability is correct and clearly explained, the list of past corrections matches the reviews, and the build passes in the log and in my own run (278 declarations). Two things must be fixed: line 93 claims unbounded growth with stray mass for data in a ball, which the theorems do not give for a fixed class, and line 97 contradicts the ledger. Several summary sentences also drop conditions that earlier reviews had restored.

SCORE: 86

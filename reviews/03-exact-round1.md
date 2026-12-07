## Wrong
None.

## Needs a qualification
1. **Line 41, [GPVW12].** The text describes noise that is independent of the clean point and has a density, which is what `conv_absolutelyContinuous_vol` needs, and then says "This is the model of [GPVW12]". The ledger supports less than that. Its quote and note say only that the data are a point on a manifold plus noise, and nothing about the noise itself. I also have a reason to doubt the match. As I recall, the main model of *Minimax Manifold Estimation* draws the noise uniformly from the disc normal to the manifold at the clean point. Such noise depends on the point and has no density in ℝ^D, so the theorem does not cover it. I can't check this without the source. **Fix:** say only that [GPVW12] model data as a point on a manifold plus noise, or check their noise model and say whether the theorem applies to it.
2. **Line 80 leaves out that the charts must be smooth.** "A submanifold of lower dimension has volume zero" needs `hk : k ≠ 0` in `IsSubmanifold.locallyLowerDim`. With continuous charts (k = 0) the sentence is false. An Osgood curve is a Jordan curve of positive area. By the Schoenflies theorem a homeomorphism of the plane flattens it, so it satisfies `IsSubmanifold 0 1`. Lines 19 and 39 state the condition. **Fix:** add "whose charts have a continuous derivative" here, and also at line 41 ("no other one-dimensional submanifold").
3. **Line 35 leaves out independence.** "If the noise has a density, the measured data do too, whatever the clean data were" fails when the noise depends on the data. Take X uniform on the unit square and noise (X₁, −X₂). The noise has a density, but X + noise = (2X₁, 0) lies on a line. **Fix:** "If the noise is independent of the data and has a density", as the theorem at line 37 says.
4. **Line 72: "and that assumption is a bound."** `reject_le_of_empirical` shows only that the null has to leave out some distributions on finitely many points. Nothing in Lean shows that the assumption has to be a bound. "No atoms" also leaves those distributions out, and it is not a bound. **Fix:** "and the usual such assumption is a bound."
5. **Lines 25 and 27.** Line 25 omits D ≥ 2, which `not_hypothesis_graphCurves_dist_zero` needs (`hD`). Line 27 puts the D ≥ 2 condition in "the second theorem", but it belongs to the third displayed theorem (`not_onSet_graphCurve`). **Fix:** add "for D ≥ 2" at line 25, and name the theorem at line 27.

## Wants more
1. Line 86 says no test refutes the reading "for the rest". But `no_refutation_exact` covers every distribution, including those with a density, for which the reading is proved false. Line 59 says so. Repeating it in the summary would make the sharpest point plain: a sample cannot tell a Gaussian from data on a winding curve.
2. Line 53 says the reading "may hold or fail" for the remaining distributions. One example of each would help. A uniform distribution on a segment holds. An even mixture of a point mass and a Gaussian fails, which is a two-line corollary of `not_onSet_graphCurve`.
3. Line 65: "at least 1 − n²/m" needs m ≥ n, and `exists_empirical_iid_real_ge` assumes `n ≤ m`.

## Verdict
I read every Lean theorem and definition the chunk cites. Each says what the prose says: μ ≪ vol stands for the density, `Nontrivial E` for D ≥ 1, the rejection set R is measurable, the acceptance set A can be any set, and the proof sketches follow the Lean proofs. This round's build log shows a passing build, and so did my own run. The commit list supports the dating of A5. Nothing is wrong, and each qualification needs one clause. The chunk is easy to follow, and its two arguments, picks from a long list and mixing in a little spread-out mass, are explained in a way a reader can keep in mind.

SCORE: 92

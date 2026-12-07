# 03. On a manifold: false for every density, and beyond any test for the rest

*Covers claims 1 (c) and 1 (d) of the plan. The theorems are in `lean/ManifoldHypothesis/Exact.lean`, `lean/ManifoldHypothesis/Untestable.lean`, `lean/ManifoldHypothesis/Unbounded.lean` and `lean/ManifoldHypothesis/Testing.lean`. One statement here was predicted before any proof was tried: A5 of `records/predictions.md`, that a density gives mass zero to a countable union of differentiable images of lower-dimensional spaces. The predictions were committed in `8246ada` at 01:18 UTC on 7 December 2026, and the first Lean file in `6b50087` at 01:57. The rest was not predicted: the form for submanifolds given by charts, the theorem about noise, the remark on finitely many values, and the two theorems about tests.*

Chunk 02 showed that with nothing bounded every distribution is near a curve. This chunk takes the other reading for a distribution: all of its mass sits on a manifold of dimension below D. Under this reading some distributions satisfy the hypothesis and some do not. The difficulty is that the line between them is drawn by how the numbers were measured and stored, and that no sample can find it.

## It is false for every distribution with a density

A distribution has a density when its mass is given by integrating a function against volume. What we use is one consequence: such a distribution gives mass zero to every set of volume zero. The Lean statements assume exactly that (`μ ≪ vol`), and below *a distribution with a density* means a distribution with this property.

The key insight is that a surface has no volume. A sheet of paper in a room, however crumpled, takes up none of the room's volume.

**Theorem** (`addHaar_image_eq_zero_of_finrank_lt`, `measure_iUnion_image_eq_zero`). Let d < D, and let g be a map from ℝ^d into ℝ^D that is differentiable on a set s. Then the image g(s) has volume zero. So a distribution with a density gives mass zero to g(s), and to any countable union of such images, whose dimensions may differ.

The map g needs only to be differentiable. Its derivative does not have to be continuous. The proof extends g to a map of ℝ^D into itself whose derivative is never invertible, and applies the form of Sard's theorem that Mathlib has for such maps (`addHaar_image_eq_zero_of_det_fderivWithin_eq_zero`). A countable union of sets of volume zero has volume zero, which gives the rest.

A submanifold of dimension d < D is a set of this kind near each of its points. A chart carries the part of it near a point into a d-dimensional flat, so the inverse of the chart carries a piece of the flat back onto that part (`IsSubmanifold.locallyLowerDim`). Countably many such neighbourhoods cover the submanifold, and each part has volume zero.

**Theorem** (`not_onSet_of_isSubmanifold`). A probability distribution on ℝ^D with a density does not sit on any submanifold of dimension d < D whose charts have a continuous derivative.

**Theorem** (`not_onSet_graphCurve`, `not_hypothesis_graphCurves_zero`). Let D ≥ 2. A probability distribution with a density sits on no graph curve. So the hypothesis for `graphCurves` at (0, 0), which is the reading *on*, is false for it.

So the reading *the data lie on a low-dimensional manifold* is false for every distribution with a density. No bound is involved. It is false for a manifold of any size and bending. It is also false for a countable union of manifolds of different dimensions, all below D, which is the form the hypothesis takes in [Brown23] (`not_onSet_iUnion_isSubmanifold`). That last theorem was proved after the plan passed review.

Allowing some of the mass to stray does not rescue the reading while the distance stays at zero. For D ≥ 2, a distribution with a density gives mass zero to every graph curve, so the hypothesis for `graphCurves` fails at (0, δ) for every δ < 1 (`not_hypothesis_graphCurves_dist_zero`, cited in chunk 02).

The condition D ≥ 2 in `not_onSet_graphCurve` is there because a graph curve has dimension 1. On the real line a graph curve is the whole line, and every distribution sits on it.

Two wider statements are also in Lean. A distribution with a density does not sit on any set that is, near each of its points, contained in a differentiable image of a piece of a lower-dimensional space (`LocallyLowerDim`, `not_onSet_of_locallyLowerDim`), or on any countable union of differentiable images of lower-dimensional spaces (`not_onSet_iUnion_image`). A manifold with boundary is a set of the first kind, by the same reasoning with a half-flat in place of the flat. We did not write that last step in Lean.

The fact is known. [Loaiza24] notes that "being manifold-supported implies that it is not a full-dimensional density (i.e. with respect to the D-dimensional Lebesgue measure)". What is added here is the checked statement, for the published definition of a submanifold, with countable unions included.

## Noise decides it, and so does rounding

Measured data carry noise. If the noise is independent of the clean data and has a density, the measured data have a density too, whatever the clean data were.

**Theorem** (`conv_absolutelyContinuous_vol`). Draw a point from any distribution μ and add an independent noise vector drawn from a distribution with a density. The law of the sum gives mass zero to every set of volume zero.

So the theorems above apply to the noisy data. They sit on no submanifold of lower dimension whose charts have a continuous derivative (`not_onSet_isSubmanifold_of_noise`), and on no countable union of differentiable images of lower-dimensional spaces (`not_onSet_of_noise`).

The size of the noise does not matter. Take clean data on a circle in the plane and add independent noise drawn uniformly from a disc of radius one billionth. The uniform distribution on a ball has a density (`uniformBall_le` in `Spread.lean`), so the noisy data sit on no graph curve and on no other one-dimensional submanifold whose charts have a continuous derivative.

Data as a point on a manifold plus noise is a standard model. In [GPVW12] the data are "unobserved variables drawn from a distribution supported on a manifold" plus noise. Their noise is of another kind than ours. They write that "the noise is perpendicular to the manifold", so it depends on the clean point, and our theorem does not cover it.

Rounding goes the other way. Data stored with finite precision take finitely many values, and a distribution on finitely many points always sits on a graph curve.

**Theorem** (`onSet_graphCurve_of_finite`). If all of the mass of μ sits on a finite set, then μ sits on the image of a graph curve.

This is chunk 02's curve through a finite set, applied to the set of values. An 8-bit image with a million pixels takes at most 256 to the power one million values, which is finite.

Put the two side by side. The same underlying data are on no manifold when measured with continuous noise, and on a smooth curve once the measurement is rounded. Under the exact reading with nothing bounded, whether the hypothesis holds is decided in these two cases by how the numbers were stored, and by nothing else about the data.

## No test can refute it

There remain distributions that have no density and do not sit on finitely many points. For those the exact reading with nothing bounded may hold or fail. Can a sample tell?

Let a test reject the hypothesis on a set R of samples of size n. Its false alarm rate is the largest probability with which it rejects a distribution that satisfies the hypothesis. One would like a test with a small false alarm rate that still rejects some distribution often.

**Theorem** (`no_refutation_exact`). Let R be a measurable set of samples of size n in ℝ^D, D ≥ 1. Suppose that for every probability distribution μ that sits on a graph curve, n independent draws from μ land in R with probability at most α. Then for every probability distribution ν at all, n independent draws from ν land in R with probability at most α.

So a test that rarely rejects when the hypothesis is true rarely rejects anything. It rejects a Gaussian, or the uniform distribution on a cube, no more often than its false alarm rate. This holds at every sample size n.

The key insight is that sampling from a long list is the same as sampling from the distribution the list came from, until an entry is picked twice.

1. Take any distribution ν. Draw m points from it and write them down. The list is a finite set, so by chunk 02 it lies on a graph curve.
2. Now draw n times from the list, uniformly and with replacement. This is sampling from a distribution that sits on the list, and so on a graph curve. The test must reject it with probability at most α.
3. If the n picks are n different entries, they are n independent draws from ν. The picks are all different with probability at least ((m + 1 − n)/m)^n, which for m ≥ n is at least 1 − n²/m.
4. So there is a list such that picks from it land in R with at least ((m + 1 − n)/m)^n times the probability that draws from ν do (`exists_empirical_iid_ge`). Picks from a list land in R with probability at most α, so draws from ν land in R with probability at most α divided by that factor. The list can be as long as we like, so the factor is as close to 1 as we like (`reject_le_of_empirical`).

Step 4 uses an average. Averaged over lists drawn from ν, the probability that picks from the list land in R is at least the factor times the probability under ν, by step 3. Some list does at least as well as the average.

Nothing in the argument is special to curves. It uses only that every finite set lies in a member of the class. The Lean statement `reject_le_of_empirical` is the general form: a test that rejects with probability at most α whenever the data are picks from a finite list rejects every distribution with probability at most α.

This says something about practice. Take a procedure that reads a sample and reports that the data do not lie on a manifold, because a dimension estimate comes out too high or a fit fails. It is a test of this kind, if it uses no random numbers of its own and the set of samples on which it reports is measurable. Suppose it makes that report with probability p for some distribution. Then for any number below p there is a distribution on a smooth curve for which it makes the report with a probability above that number. So its reports can be trusted only on the assumption that the data are not of that winding kind, and the usual such assumption is a bound. The published tests state one: [RDC25] build "hypothesis tests for manifolds and fiber bundles with a specified embedded reach".

## No test can confirm it

The other direction fails too, for a simpler reason.

**Theorem** (`no_confirmation_exact`). Let A be any set of samples of size n in ℝ^D, D ≥ 1, and suppose n independent draws from some distribution μ land in A with probability at least 1 − α. Then for every α′ > α there is a distribution ν that sits on no set of volume zero, such that n independent draws from ν land in A with probability at least 1 − α′.

Read A as the samples on which a test answers that the data lie on a manifold. If the test says so with probability 1 − α for some distribution that does lie on one, it says so with nearly the same probability for a distribution that sits on no set of volume zero. A submanifold of lower dimension whose charts have a continuous derivative has volume zero (`measure_eq_zero_of_locallyLowerDim` with `IsSubmanifold.locallyLowerDim`), so that distribution sits on none.

The construction mixes in a little of something spread out. Let ν draw from μ with probability 1 − η and from the uniform distribution on a ball with probability η. The uniform part gives no mass to a set of volume zero, so at least η of the mass of ν lies outside any such set. But n draws from ν contain no draw from the uniform part with probability (1 − η)^n, and then they are n draws from μ (`iid_real_ge`). Taking η small against 1/n makes (1 − η)^n as close to 1 as we like.

## What this row of the table says

For a distribution in ℝ^D with D ≥ 2, the reading *on a manifold, nothing bounded* is false whenever there is a density and true whenever the values are finitely many. A sample shows none of this. A test with a measurable rejection set that rarely rejects when the reading is true rarely rejects any distribution. That includes a Gaussian, for which the reading is false, so a sample cannot tell a Gaussian from data on a winding curve. And no test confirms the reading, at any sample size. Whether the reading holds is decided by how the data were measured and stored.

The limits are those of chunk 02, since the theorem on refutation rests on the curve through a finite set. For a class that does not contain a host for every finite set, such as a bounded class, the argument does not apply, and chunk 05 shows that a bounded version can be refuted. The theorem on refutation also asks that the rejection set be measurable. The theorem on confirmation holds for any set.

## Changes after this chunk passed review

The review (`reviews/03-exact-round1.md`) passed this chunk with a score of 92 and asked for five qualifications. The chunk as it stood for that review is in commit `4811ae5`. All five are applied above.

- The chunk said its noise model was that of [GPVW12]. It is not. That paper's noise is perpendicular to the manifold and depends on the clean point, and our theorem asks for independent noise with a density. The text now says so, and the ledger carries the sentence.
- The sentence that a submanifold of lower dimension has volume zero now carries the condition that its charts have a continuous derivative, in both places where it was missing.
- The sentence on noise now says that the noise is independent of the clean data.
- The assumption a procedure needs is now called the usual one, and no longer said to be a bound of necessity.
- The condition D ≥ 2 is stated for the theorem at distance zero and attached to the right theorem.

Two smaller points were also taken up. The summary now says that the theorem on refutation covers every distribution, including those with a density. The bound 1 − n²/m is stated for m ≥ n. The review suggested one example each of a distribution without a density for which the reading holds and fails. We did not add them, because they are not in Lean.

- The header named only `Exact.lean` and `Untestable.lean` as the files of the theorems. It now names `Unbounded.lean` and `Testing.lean` as well, which hold `onSet_graphCurve_of_finite` and `iid_real_ge`. This correction was made in the check before the pull request, after the loop's reviews.

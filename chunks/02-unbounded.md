# 02. With nothing bounded, every sample is on a curve and every distribution is near one

*Covers claims 1 (a) and 1 (b) of the plan and the first evidence for claim 2. The class is `graphCurves` from chunk 01: smooth curves that are graphs over a line, with no limit on how much curve a region holds or on how sharply it bends. The theorems are in `lean/ManifoldHypothesis/Unbounded.lean` unless another file is named. The four main statements are predictions A1 to A4 of `records/predictions.md`, written down before any proof was tried. The predictions were committed in `8246ada` at 01:18 UTC on 7 December 2026, and the first Lean file in `6b50087` at 01:57. Three statements were not predicted: the theorem for bounded data, that a graph curve is infinitely long, and the failure at distance zero.*

## A curve through every sample

Suppose no bound is put on the manifold. What does the hypothesis then say about the n points in hand? The key insight is that a curve can visit any finite list of points one after another, and nothing in the hypothesis stops it from being as long and as winding as that takes.

**Theorem** (`exists_graphCurve_through_finite`). In ℝ^D with D ≥ 1, every finite set of points lies on the image of a graph curve.

So the reading *the sample lies on a low-dimensional manifold*, with nothing bounded, is true of every sample. It is true of pure noise, and of points placed by an adversary. Because it holds for every sample, it tells us nothing about the one we have.

The proof builds the curve in three steps.

1. Pick a linear function ℓ on ℝ^D that takes a different value at each sample point. One exists because the differences between distinct sample points are finitely many nonzero vectors, and some linear function vanishes on none of them (`exists_dual_forall_ne_zero`). In the plane, this is choosing a direction along which no two sample points are level. The Lean proof adds one more nonzero vector to the list, so that ℓ is not the zero function even when the sample is a single point.
2. Let the curve visit the sample point x at the time t = ℓ(x). The times are all different, so a polynomial curve c passes through each point at its time. This is Lagrange interpolation, and each coordinate of c is a polynomial of degree at most the number of points minus one.
3. Fix a vector u with ℓ(u) = 1 and set γ(t) = c(t) + (t − ℓ(c(t)))·u. Then ℓ(γ(t)) = t for every t. Each coordinate of γ is still a polynomial in t, so γ is real-analytic, and the two properties together make it a graph curve. At the time of a sample point the correction is zero, since ℓ(c(ℓ(x))) = ℓ(x), so γ still passes through every sample point.

A small case shows the steps. Take the three points (0, 0), (1, 1) and (2, 0) in the plane, and let ℓ read the first coordinate. The times are 0, 1 and 2. The interpolating curve is c(t) = (t, 2t − t²), a parabola, and it already satisfies ℓ(c(t)) = t, so no correction is needed. Now add the point (1, 3). It has the same first coordinate as (1, 1), so this ℓ no longer separates the points, and step 1 has to tilt the direction. With four points the curve has degree up to three, and it bends more to fit. A thousand points make a curve of degree up to 999.

The fact itself is in print. [RDC25] writes: "Classical Lagrange interpolation asserts that any finite sample of points can be fit exactly by a manifold. The resulting manifold may have extremely high curvature". What the Lean theorem adds is that the fitted set is a manifold in a checked sense, in every dimension D ≥ 1. By chunk 01 a graph curve does not cross itself, is a closed set with no loose end, and is a one-dimensional submanifold as [FMN16] defines one (`IsGraphCurve.isSubmanifold` in `Defs.lean`).

A sample that is on a set is within any distance of it. So the reading *near a manifold* is also true of every sample when nothing is bounded.

## A flat through few points

The hypothesis can also hold for free without any bending.

**Theorem** (`exists_affineSubspace_through`). Any n + 1 points lie in a flat, that is an affine subspace, of dimension at most n.

So if the class allows flats of dimension up to n, a sample of n + 1 points lies on a member. This matters when the dimension allowed is large and the sample is small. A claim that data lie on a manifold of dimension at most 40 cannot be contradicted by 41 points on the grounds of bending, because the flat through them does not bend. A flat extends without end, so a class that also bounds the volume of its members excludes it, and we prove nothing for that case.

## A curve near every distribution

A sample is finite, and a curve can thread it. A distribution can spread its mass over all of ℝ^D, and when D ≥ 2 no graph curve passes through every point of the space. Being near asks for less: all but δ of the mass within ε.

**Theorem** (`hypothesis_graphCurves`). Let μ be any probability distribution on ℝ^D, D ≥ 1. For every ε > 0 and every δ > 0, the hypothesis for the class `graphCurves` holds for μ at (ε, δ). That is, some graph curve has all but δ of the mass of μ within ε of it.

Nothing is assumed about μ. It may have a density, heavy tails, or mass spread over the whole space. The Lean statement asks only that the total mass be finite.

The proof has three steps (`exists_graphCurve_near_measure`).

1. Some closed and bounded region holds all but δ of the mass. This is true of every probability distribution on ℝ^D, because the mass outside a ball of radius R goes to zero as R grows.
2. Finitely many balls of radius ε cover that region.
3. The previous theorem gives a graph curve through the centres of those balls. Every point of the region is within ε of a centre, and the centre is on the curve.

So the reading *the distribution concentrates near a low-dimensional manifold*, with nothing bounded, is true of every distribution. It is true of the standard Gaussian in a thousand dimensions with ε = 0.01 and δ = 0.01. The stretch of curve that does this is very long, and the hypothesis read this way puts no limit on its length.

The stray mass δ is there only for the tails. When the data are bounded, none is needed.

**Theorem** (`hypothesis_graphCurves_of_compact`). If all of the mass of μ sits on a closed and bounded set, then for every ε > 0 the hypothesis for `graphCurves` holds for μ at (ε, 0).

Pixel intensities are bounded, and so are vectors scaled to unit length. For such data the *near* reading with nothing bounded holds with no stray mass at all.

The distance ε cannot be taken to zero in these two theorems. Take a distribution with a density in ℝ^D, D ≥ 2. It gives mass zero to every graph curve, so at distance zero all of its mass is stray, and the hypothesis for `graphCurves` fails at (0, δ) for every δ < 1 (`not_hypothesis_graphCurves_dist_zero` in `Exact.lean`). With δ = 0 as well the reading is *on*, the subject of chunk 03.

The statistics literature knows the phenomenon and assumes it away. [KRW19] impose regularity conditions on their class "to avoid pathological cases, such as space-filling manifolds". [EED22] explain why some control of the geometry is needed: "otherwise we could have a 1-dimesional submanifold so interwoven that it looks as a d-dimensional manifold for some d ⩾ 2" (the spelling is the source's). The two theorems above say this in the terms of the hypothesis. With no control, an interwoven curve comes within ε of nearly all of any distribution.

We did not find this statement about distributions in the sources we opened, and we did not search exhaustively. The closest result we found is [AIE26], which is dated two weeks before this work. It concerns a different kind of data, the distances between points measured inside the manifold, and concludes that "For the manifold hypothesis to constrain finite intrinsic distance data, the candidate manifolds must therefore satisfy further conditions."

## What the fit costs

The curve that threads a sample pays for it in length, and the price can be computed. A graph curve as a whole is infinitely long (`IsGraphCurve.eVariationOn_eq_top`), so the price is in the stretch that does the threading.

**Theorem** (`length_ge_of_near_separated`). Take any curve and a set T of times. Suppose that at times in T the curve comes within ε of each of m + 1 points, any two of which are at least s apart. Then the part of the curve traced at the times in T has length at least m·(s − 2ε).

The reason is short. To get from within ε of one point to within ε of another, the curve has to travel at least s − 2ε. It has to do this m times, in whatever order it visits the points. The theorem needs no smoothness and holds for any map from the line into the space. In Lean the length is `eVariationOn γ T`, the supremum over finite increasing lists of times in T of the summed distances between consecutive points of the curve. For T one can take the stretch of time from the first visit to the last.

So the stretch of a curve that passes through 1,000 points pairwise at least 1 apart has length at least 999. Read the other way (`card_sub_one_mul_le_of_length_le`), a stretch of curve of length at most L comes within ε of at most 1 + L/(s − 2ε) points that are pairwise at least s apart, when s > 2ε. A sample with more such points is not within ε of any stretch of curve of length at most L.

This is the first place where a bound gives the hypothesis content. With no limit on the length of the stretch, every sample fits. With one, a sample can fail to fit, and counting well-separated sample points shows it. Chunk 04 does the same for a bound that also covers manifolds of higher dimension.

## What these theorems do not say

They are about curves, which have dimension one and are not compact. For a version of the hypothesis that asks for a compact manifold, or for a manifold of a prescribed dimension of two or more, with nothing else bounded, we prove nothing. They also do not cover the reading *on* for a distribution, where the answer is different. That is chunk 03.

## Changes after this chunk passed review

The review (`reviews/02-unbounded-round1.md`) passed this chunk with a score of 93 and asked for three qualifications. The chunk as it stood for that review is in commit `405003e`. All three are applied above: the sentence about a curve through every point of the space now says *graph curve* and D ≥ 2, the header names the two commits that date the predictions, and `IsGraphCurve.isSubmanifold` is placed in `Defs.lean`. The proof of the first theorem also gained two clauses the review asked for, on why ℓ is not zero and why the curve is real-analytic.

The review suggested giving the length of the stretch of curve for the Gaussian in a thousand dimensions as a number. We did not, because the step from a length to a number of balls is not in Lean.

The first sentence of *What these theorems do not say* has since been overtaken. Chunk 07 proves the same statements for compact manifolds of every dimension d with 1 ≤ d < D (`lean/ManifoldHypothesis/Compact.lean`, commit `ff1f182`).

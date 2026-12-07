# 07. Compact manifolds of any dimension

*Extends claim 1 of the plan. The plan and chunks 01 to 03 proved the first two rows of the table for graph curves, which have dimension one and are not compact, and said that nothing was proved for compact manifolds or for a higher dimension. This chunk proves the same statements for compact manifolds of every dimension d with 1 ≤ d < D. The theorems are in `lean/ManifoldHypothesis/Compact.lean`, committed in `ff1f182` at 05:15 UTC on 7 December 2026, after chunks 01 to 04 had passed review. None of them was predicted, and the plan does not have this chunk. It replaces four earlier passages that said nothing was proved for a compact manifold or for a dimension above one: the paragraph of chunk 01 on the two limits of the curve, the section of chunk 02 on what its theorems do not say, and in the plan the falsifier of claim 1 and the entry on curves under what could sink it. In the write-up it feeds the finding, beside the results for curves. The plan gave the number 07 to the chunk on attempts to break the claim, which is now chunk 08.*

Chunk 02 put a curve through every finite sample. A reader can object that such a curve is not what the hypothesis means by a manifold. It has dimension one, it runs off to infinity at both ends, and it is infinitely long. Perhaps a sample cannot always be fitted by a manifold that is compact, or by one of dimension five. It can.

## The difficulty, and the way round it

The curve was easy to build because one chart straightens all of it. It is a graph over a line, and the proof had only to adjust one formula. A sphere is described by several charts, and there is no single formula to adjust.

The key insight is to leave the manifold alone and move the space. Take a round sphere, a compact manifold we understand. A change of coordinates of the whole space, smooth with a smooth inverse, carries it to another compact manifold. So it is enough to find a change of coordinates that carries some points of the sphere onto the sample.

**Theorem** (`exists_compactSubmanifold_through_finite`). Let 1 ≤ d < D. Every finite set of points in ℝ^D, with the usual distance, lies on a compact real-analytic submanifold of dimension d.

A submanifold is what chunk 01 defined, following [FMN16]: a closed set that a chart straightens near each of its points. Every point then has a flat neighbourhood, so the manifold has no boundary. The class of all compact real-analytic submanifolds of dimension d is `compactSubmanifolds d` in Lean.

We do not claim the theorem is new, and we did not search for it. Moving finitely many points to chosen places by a change of coordinates of the space is a routine construction in differential topology. We cite no source for it, because we opened none. What is added is the checked statement, for the published definition of a submanifold.

The proof has four steps.

1. **A linear function that separates the sample.** As in chunk 02, choose a linear function ℓ on ℝ^D that takes different values at different sample points (`exists_clm_injOn`).
2. **A sphere on which ℓ reaches every value it has on the sample.** Take a linear subspace V of dimension d + 1 that contains the direction in which ℓ grows, and in it the sphere of radius R about the origin, with R large. For each sample point y the sphere has a point q(y) with ℓ(q(y)) = ℓ(y). To find it, go from the origin along the direction in which ℓ grows until ℓ has the value ℓ(y), which takes a distance of at most R when R is large. Then make up the rest of the radius along a direction of V on which ℓ is zero. Because d ≥ 1, V has such a second direction.
3. **A shear** (`exists_shear`). Move each point x by an amount that depends only on ℓ(x), in a direction along which ℓ does not change. In a formula, Φ(x) = x + h(ℓ(x)), where h is a curve of polynomials with ℓ(h(t)) = 0 for every t. Such a map slides each level set of ℓ along itself, and x ↦ x − h(ℓ(x)) undoes it. So Φ is a change of coordinates of the whole space, and it and its inverse are real-analytic. Choose h by Lagrange interpolation so that h(ℓ(y)) = y − q(y) for each sample point y. The values ℓ(y) are all different, which is what interpolation needs, and ℓ does not change along y − q(y), because ℓ(q(y)) = ℓ(y). Then Φ(q(y)) = q(y) + (y − q(y)) = y.
4. **The image of the sphere.** It is compact, because Φ is continuous. It is a submanifold of dimension d, because the sphere is one (`isSubmanifold_sphere_inter`) and a change of coordinates of the whole space carries the charts along (`IsSubmanifold.image`). It contains every sample point.

**The charts of the sphere.** Near a point p of the sphere, let e be the unit vector that points from the origin to p. On the half-space of points x with ⟨x, e⟩ > 0, the chart replaces the coordinate of x along e by ‖x‖² − R² and leaves the other coordinates alone. In a formula it is x ↦ x + (‖x‖² − R² − ⟨x, e⟩)·e. The new coordinate is zero exactly on the sphere, so the chart carries the part of the sphere in the half-space onto a piece of the flat of points y in V with ⟨y, e⟩ = 0, which has dimension d. The inverse recovers the old coordinate with a square root of a quantity that is positive there. Both maps are real-analytic.

**A worked example.** Take the three points (0, 0), (1, 1), (2, 0) of chunk 02, in the plane, with d = 1. Let ℓ be the first coordinate, with values 0, 1, 2. On the circle of radius 2 about the origin, the points (0, 2), (1, √3) and (2, 0) have those first coordinates. The shear moves each point (x₁, x₂) straight up or down, to (x₁, x₂ + g(x₁)), where g is the quadratic with g(0) = −2, g(1) = 1 − √3 and g(2) = 0, which is g(t) = −(t − 1)(t − 2) − (1 − √3)·t·(t − 2). It carries (0, 2) to (0, 0), (1, √3) to (1, 1) and (2, 0) to itself. The image of the circle is a closed curve with no corner and no crossing that passes through the three points. The Lean proof uses a larger radius than is needed. With this ℓ it would be 1 + 0 + 1 + 2 = 4.

## What follows

Three results of chunks 02 and 03 used one property of the class of graph curves and nothing else: every finite set of points lies on a member. They are now stated for any class of sets with that property.

**Theorem** (`hypothesis_of_forall_finite_subset`, `hypothesis_of_forall_finite_subset_of_compact`). Let 𝓜 be a class of sets in ℝ^D such that every finite set lies on a member. Then every probability distribution satisfies the hypothesis for 𝓜 at every distance ε > 0 and every stray mass δ > 0. If the distribution sits on a compact set, it satisfies it at every ε > 0 with no stray mass.

**Theorem** (`no_refutation_of_forall_finite_subset`). Let 𝓜 be such a class. If a test with a measurable rejection set rejects with probability at most α every distribution that sits on a member of 𝓜, then it rejects every distribution with probability at most α.

The proofs are those of chunks 02 and 03 with a member of 𝓜 in place of the curve. For the compact class they give the following.

**Theorem** (`hypothesis_compactSubmanifolds`, `hypothesis_compactSubmanifolds_of_compact`, `onSet_compactSubmanifold_of_finite`, `no_refutation_exact_compact`). Let 1 ≤ d < D, in ℝ^D with the usual distance.

- Every probability distribution has all but δ of its mass within ε of a compact real-analytic submanifold of dimension d, for every ε > 0 and δ > 0. A distribution that sits on a compact set needs no stray mass.
- A distribution with finitely many values sits on such a manifold.
- A test with a measurable rejection set that rejects with probability at most α every distribution that sits on such a manifold rejects every distribution with probability at most α.

The other half of the first row of the table never depended on the class. A distribution with a density sits on no submanifold of dimension below D whose charts have a continuous derivative (`not_onSet_of_isSubmanifold`, chunk 03). So for the compact class too, the hypothesis at distance zero fails for every distribution with a density, whatever stray mass δ < 1 is allowed (`not_hypothesis_compactSubmanifolds_dist_zero`). The theorem that no test confirms the exact reading (`no_confirmation_exact`, chunk 03) is about sets of volume zero and does not mention a class.

So the first two rows of the table hold as they stand for compact manifolds of each dimension d with 1 ≤ d < D. The reading *near* is true of every sample and every distribution at every distance ε > 0, with any stray mass δ > 0 allowed, and with none when the distribution sits on a compact set. The reading *on* is true of every sample, false for every distribution with a density, true for every distribution with finitely many values, and no test with a measurable rejection set refutes it.

## What the fit costs

The count of chunk 04 says what a manifold through a large sample has to be like. A set covered by N balls of radius r ≥ 0 contains at most N points that are pairwise more than 2r apart (`card_le_of_coveredBy` with ε = 0). So a manifold through N + 1 such points is not covered by N balls of radius r.

For the manifold class of [FMN16] this has a consequence, which rests on the cited corollary and is not in Lean. A manifold of G(d, V, τ) is covered by at most C·V·(1/τ^d + 1/r^d) balls of radius r, for r ≤ τ (chunk 01). So no manifold of that class passes through more points than that, pairwise more than 2r apart. A sample with more such points lies on a compact manifold of dimension d, by the theorem above, and on no manifold of G(d, V, τ).

## What this chunk does not say

Every manifold built here is a round sphere moved by a change of coordinates of the whole space. For a class that leaves those out, such as one that allows only manifolds of some other shape, nothing is proved. A class that contains them inherits the results in which the hypothesis holds (`Hypothesis.mono`). It also inherits the result that no test refutes the exact reading, because every finite set still lies on a member of the larger class (`no_refutation_of_forall_finite_subset`). The two results in the other direction never depended on the class. One holds for every submanifold of dimension below D whose charts have a continuous derivative, the other for every set of volume zero. So the first two rows of the table hold for any class of such submanifolds that contains the moved spheres.

The theorems here are for ℝ^D with the usual distance, the one that comes from an inner product. The curve of chunk 02 needed no such assumption. The restriction comes from the proof and not from the class, since neither compactness nor a chart depends on the norm. Any two norms on ℝ^D are within constant factors of each other, so a manifold within ε of the mass in one norm is within a constant times ε of it in the other, and the statements for every ε > 0 carry over to every norm. That last step is not in Lean.

They do not say which bound gives the hypothesis content. With the volume and the reach both bounded it has content (chunk 04, through the cited corollary). With neither it has none. Whether one of the two alone is enough we do not prove. The one case we have is for curves: a bound on length alone is enough to make some samples fail (chunk 02). The review of this chunk gives a reason to expect the opposite for volume in dimension two and above. A thin tube around a closed curve through the sample is a compact manifold of dimension two or more, and its volume is as small as one likes. We have not proved it, in Lean or on paper.

## Changes after this chunk passed review

The review (`reviews/07-compact-round1.md`) passed this chunk with a score of 93 and asked for one qualification. The chunk as it stood for that review is in commit `212f748`. The qualification is applied above: the summary sentence on the reading *near* now carries its conditions, ε > 0 and δ > 0, or δ = 0 for a distribution on a compact set.

Four smaller points were taken up as well. The header names the earlier passages this chunk replaces. The last section says that a larger class inherits the result on refutation too, and that the two results in the other direction never depended on the class. It says that the restriction to the usual distance comes from the proof, with the step to other norms marked as not in Lean. And it gives the review's reason to expect that a bound on volume alone gives no content in dimension two and above, marked as not proved.

The review named a standard reference for the routine construction. We did not open it, so the text still cites no source.

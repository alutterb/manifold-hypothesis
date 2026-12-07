# 04. A bound gives the hypothesis content

*Covers claims 2 and 5 of the plan. The class is `coveredSets N r` from chunk 01, the sets that N closed balls of radius r cover. The theorems are in `lean/ManifoldHypothesis/Bounded.lean` and `lean/ManifoldHypothesis/Spread.lean`, unless another file is named. The count for samples and the mass bound are predictions A7 and A6 of `records/predictions.md`, written down before any proof was tried. The predictions were committed in `8246ada` at 01:18 UTC on 7 December 2026, and the first Lean file in `6b50087` at 01:57. The worked cases and the example that does not carry over to manifolds were not predicted.*

With nothing bounded, every sample lay on a curve and every distribution was near one. Put a bound on the class and both statements stop being true. Some samples and some distributions now fail the hypothesis, and we can say which.

## For a sample: count the points that are far apart

The key insight is that one ball cannot be near two points that are far from each other.

**Theorem** (`card_le_of_coveredBy`). Let M be covered by N balls of radius r, with r ≥ 0 and ε ≥ 0. Take any finite set of points that are each within ε of M and pairwise more than 2(r + ε) apart. Then the set has at most N points.

The reason is a count. A point within ε of M is within r + ε of the centre of one of the N balls. Two points within r + ε of the same centre are within 2(r + ε) of each other. So points that are pairwise farther apart than that use different centres, and there are only N centres.

A sample that contains N + 1 points pairwise more than 2(r + ε) apart is therefore not within ε of any member of the class. The count also says how many points must be far (`card_sub_le_card_far`). If a sample contains k points pairwise more than 2(r + ε) apart, then for every member M at least k − N of those points are farther than ε from M.

In the other direction, a small sample can never fail.

**Theorem** (`coveredBy_of_card_le`). A set of at most N points is covered by N balls of any radius r ≥ 0.

Put one ball on each point. So a sample of N points or fewer lies on a member of the class, and it cannot contradict the hypothesis however the points are placed. For a sample, the bounded hypothesis is true of some samples and false of others. With more than N points, where the points lie decides which.

## For a distribution: N balls hold N times what one ball holds

**Theorem** (`measure_cthickening_le_of_ball_le`). Let M be covered by N balls of radius r. If no ball of radius r + ε holds more than b of the mass of μ, then the points within ε of M have mass at most N·b.

The points within ε of M are covered by the N balls with the same centres and radius r + ε (chunk 01), and each of those holds at most b.

So what matters about a distribution is how much mass it can put in one ball. A distribution whose density is at most c puts at most c times the ball's volume there. A ball of radius ρ in ℝ^D has volume ω·ρ^D, where ω is the volume of the unit ball.

**Theorem** (`measure_cthickening_le_of_density'`, `not_hypothesis_of_density`). Let the density of μ be at most c, and let M be covered by N balls of radius r. Then the points within ε of M have mass at most N·c·ω·(r + ε)^D. If N·c·ω·(r + ε)^D + δ < 1, the hypothesis for `coveredSets N r` fails for μ at (ε, δ).

The bound has the power D in it. Halving r + ε divides the mass that N balls can hold by 2^D. In high dimension a distribution that is spread out puts almost nothing in a ball smaller than its own scale, and a bounded class cannot gather it.

## Two worked cases

**The uniform distribution on a ball of radius R** (`uniformBall_cthickening_le`). A set covered by N balls of radius r has within ε of it at most N·((r + ε)/R)^D of the mass. Rearranged, a member with half the mass within ε of it needs N ≥ ½·(R/(r + ε))^D balls.

**The standard Gaussian** (`stdGaussian_cthickening_le`, `stdGaussian_cthickening_le_even`). Its density is at most (2π)^(−D/2), the value at the origin (`stdGaussian_le`). With the volume of a ball this gives, for a set covered by N balls of radius r in dimension D = 2k, mass at most

N·(r + ε)^(2k) / (2^k·k!)

within ε of the set. Take D = 16, so k = 8. The denominator is 2^8·8! = 256·40,320 = 10,321,920. With a million balls and r + ε ≤ 1 the bound is 1,000,000/10,321,920, which is below a tenth.

**Theorem** (`stdGaussian_sixteen`, and `stdGaussian_sixteen_not_hypothesis` in `Examples.lean`). In 16 dimensions, a set covered by a million balls of radius r has at most a tenth of the mass of the standard Gaussian within ε of it, whenever r + ε ≤ 1. So the hypothesis for `coveredSets 1000000 r` fails for the standard Gaussian at (ε, 4/5). Even if four fifths of the mass were allowed to stray, no member would be near the rest.

This is the counterpart of chunk 02. There, the same Gaussian was within any ε of a curve, up to any stray mass. The theorem just stated says what the stretch of curve that does this cannot be. If a stretch of such a curve has all but four fifths of the mass within ε, that stretch is not covered by a million balls of any radius r with r + ε ≤ 1.

## From sets covered by balls to manifolds

Sets covered by balls are a stand-in for manifolds of bounded size and bending. Chunk 01 gave the link, which we cite and do not re-prove. [FMN16] studies the class G(d, V, τ) of submanifolds of the unit ball of ℝ^D, without boundary, of dimension d, volume at most V and reach at least τ, with distances measured in the usual Euclidean way. The proof of its Corollary 6 shows that for r ≤ τ every manifold of that class is covered by C·V·(1/τ^d + 1/r^d) balls of radius r, with C depending only on d. So G(d, V, τ) is contained in `coveredSets N r` for any whole number N at least that large.

The containment carries results in one direction only.

What carries over is failure. The hypothesis gets easier when the class grows (`Hypothesis.mono` in `Defs.lean`), so a distribution that fails it for `coveredSets N r` fails it for G(d, V, τ). The count for samples and the mass bound are statements about every member of the larger class, so they hold for every manifold in the smaller one. For instance, the uniform distribution on the unit ball has at most N·(r + ε)^D of its mass within ε of any manifold of G(d, V, τ). The number N does not depend on the surrounding dimension D. So when r + ε < 1 the bound shrinks by the factor r + ε with each dimension added to the surrounding space. Because C has no stated value we cannot give N as a number. What the tests promise for the manifold class, and the lower bounds for it, are in chunks 05 and 06.

What does not carry over is success. A distribution can satisfy the hypothesis for a covered class that contains the manifold class and sit on no manifold of lower dimension.

**Theorem** (`uniformBall_covered_not_submanifold` in `Examples.lean`). The uniform distribution on a ball of radius R > 0 satisfies the hypothesis for `coveredSets 1 R` at (0, 0), since the ball covers itself. It sits on no submanifold of dimension below D whose charts have a continuous derivative.

Take R ≥ 1, so that the one ball of radius R also covers every manifold of G(d, V, τ), which lies in the unit ball. Then `coveredSets 1 R` contains the manifold class. The uniform distribution on that ball satisfies the hypothesis for it and sits on no manifold of the class when d < D.

This example is for the reading *on*. For the reading *near* the same distribution serves once ε is small. Take r = ε ≤ τ in the cited cover. A manifold of G(d, V, τ) then has within ε of it at most N·(2ε/R)^D of the mass of the uniform distribution on the ball of radius R (`uniformBall_cthickening_le`), with N of order V/ε^d. For D > d this goes to zero with ε, while the one ball of radius R still holds all of the mass. So the distribution is near a member of `coveredSets 1 R` and near no manifold of the class.

The covered class in this example is the coarse one, a single ball of radius R. It is not the finer cover by N balls of radius ε. The same bound shows that the distribution fails the hypothesis for that finer class once ε is small. The step for the reading *near* rests on the cited corollary. It is not in Lean as a statement about manifolds, because the class G(d, V, τ) is not defined there.

Three more points about the passage.

- The dimension d of the manifold enters only through N. It enters through the factor 1/r^d, with r ≤ τ < 1, and through the constant C, which depends on d in a way [FMN16] does not state. The factor 1/r^d is the exponential cost in the intrinsic dimension that the published bounds have. [NM10] report a number of samples that depends "exponentially on the intrinsic dimension". Comparing across d at a fixed V is loose, because V is a volume of dimension d.
- A union of two covered sets is covered by the balls of both, and the counts add (`CoveredBy.union` in `Defs.lean`). So a union of manifolds, the form the hypothesis takes in [Brown23], is inside the same class with a larger N once it has finitely many pieces and each piece has a bound.
- [FMN16] measures nearness by the mean squared distance L(M, P). By `nearSet_of_meanSq_le` in `Defs.lean`, a mean squared distance of at most ε²δ gives nearness at (ε, δ), for ε > 0. So a distribution that is not near any member at (ε, δ) has mean squared distance more than ε²δ to every member. The converse direction is not proved here.

## What this chunk does not say

It gives no way to compute N for a class of manifolds, because of the constant C. It does not say that a distribution satisfying the bounded hypothesis is near a manifold. And the worked cases are distributions with a density that is bounded above. A distribution with its mass piled up in a few small regions can satisfy the bounded hypothesis in any dimension, and nothing here says otherwise.

## Changes after this chunk passed review

The review (`reviews/04-bounded-round1.md`) passed this chunk with a score of 92 and asked for three qualifications. The chunk as it stood for that review is in commit `7d545d7`. All three are applied above.

- The comparison with chunk 02 was empty as written. A graph curve is not compact, so no finite number of balls covers a whole one, with or without the theorem. The sentence is now about the stretch of curve that has the mass near it.
- The example of a distribution that satisfies the covered version said it sits on no manifold at all. It sits on no manifold of lower dimension.
- That example needs the covered class to contain the manifold class. The text now takes R ≥ 1 for that, and says that the class in the example is a single large ball and not the finer cover by N small ones.

Three smaller points were taken up as well. The remark on the cost in the dimension d now carries the two cautions of the plan. The union of [Brown23] is said to be in the class once it has finitely many pieces. A sentence points to chunks 05 and 06 for what the tests and the lower bounds give for manifolds.

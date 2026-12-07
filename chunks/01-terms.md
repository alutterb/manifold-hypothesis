# 01. Terms: what the hypothesis leaves open, and how we close it

*Covers the Terms section of the plan. Every definition is in `lean/ManifoldHypothesis/Defs.lean` unless another file is named.*

Here is the manifold hypothesis as four papers state it.

- Real-world data in high-dimensional spaces "are expected to concentrate in the vicinity of a manifold M of much lower dimensionality" [BCV13].
- "the data lies on an unknown manifold of low intrinsic dimension" [Brown23].
- "high-dimensional data lies on or near a low-dimensional manifold" [KWW24].
- "data lies on or close to an unknown manifold of low intrinsic dimension" [vRR23].

None of these can be proved or refuted as it stands, because none yet says of a given dataset something that is true or false. Each leaves three things open: what the data are, what it means to lie on or near, and which manifolds are allowed. We close each of them in two ways.

| What is open | Two ways to close it | In Lean |
| --- | --- | --- |
| The data | The sample in hand, or the distribution it was drawn from | A finite set of points, or a measure `μ` with `iid μ n` for its samples |
| On or near | On the set, or near it at a distance ε with a stray mass δ | `OnSet`, `NearSet` |
| The manifolds | Nothing about them bounded, or a bounded class | `graphCurves`, `coveredSets N r` |

## The data

Data are points of ℝ^D. In Lean the space is a finite-dimensional real normed space `E`, and a theorem that needs more says so. The question is of interest for D ≥ 2. On a line, a curve can be the whole space, and then lying on it says nothing.

The data can be the n points we hold. They can also be the probability distribution those points were drawn from, and a claim about data not yet collected has to be about that. We treat both. A *sample* is a finite set of points, or a list of n points when repeats matter. A *distribution* μ is a probability measure on ℝ^D, the law of one data point. A sample of size n from μ is n independent draws, and its law is the product measure `iid μ n`, defined in `Testing.lean`.

## On and near

A distribution μ *sits on* a set M when the points outside M have mass zero (`OnSet μ M`). A sample is on M when each of its points is in M.

Being near takes two numbers. A distance ε ≥ 0 says how far from M still counts as near. A stray mass δ ≥ 0 says how much of the distribution may lie farther away than that. So μ is *near M at (ε, δ)* when the points farther than ε from M have mass at most δ (`NearSet μ M ε δ`). The distance from a point to a set is the smallest distance to a point of the set, or the greatest lower bound of those distances when no point is closest. Mathlib writes `cthickening ε M` for the points at distance at most ε from M, and the definition bounds the mass of its complement.

The literature draws the same line. [Loaiza24] separates "a literal interpretation", in which the distribution is supported on the manifold, from a reading in which it "simply concentrates most of its mass around a manifold – rather than all of it". The first is our *on*. The second is our *near*, once ε and δ are given values.

## The hypothesis for a class of sets

Let 𝓜 be a class of subsets of ℝ^D, the manifolds that are allowed. The *hypothesis for 𝓜 at (ε, δ)* says that μ is near some member of 𝓜 at (ε, δ) (`Hypothesis 𝓜 μ ε δ`).

Three small facts tie the readings together.

- Mass that sits on M is near M at every (ε, δ) (`OnSet.nearSet`).
- For a closed set M, that is a set that contains all of its limit points, near at (0, 0) says the same as on (`nearSet_zero_zero_iff`).
- The hypothesis gets easier when the class grows, when ε grows and when δ grows (`Hypothesis.mono`).

We use the third fact in both directions. If every distribution satisfies the hypothesis for a small class, every distribution satisfies it for any larger class. If a distribution fails it for a large class, it fails it for any smaller one.

## The class with nothing bounded

We will show that the hypothesis says nothing a sample can check when nothing is bounded, and for that we have to pick a class. A large class makes the hypothesis easy to satisfy, so a result that it holds would be cheap for a large class. We take a small one, the curves of the simplest kind. A result that the hypothesis fails goes the other way and is strongest for a large class. Chunk 03 proves those for every submanifold of lower dimension.

A *graph curve* is a map γ from the real line into ℝ^D with two properties (`IsGraphCurve`). It is real-analytic, which means it has derivatives of every order and equals its Taylor series near each point. And some linear function ℓ on ℝ^D reads the parameter back off the curve, so that ℓ(γ(t)) = t for every t. Think of ℓ as one coordinate of the space. The curve is then the graph of a function of that coordinate, the way y = f(x) is a graph over the x-axis. The class `graphCurves` is the set of images of graph curves.

The function ℓ gives the curve the properties one asks of a manifold.

- It never visits a point twice, because ℓ recovers t from γ(t) (`IsGraphCurve.injective`).
- Its velocity is never zero, because ℓ applied to the velocity is 1 (`IsGraphCurve.deriv_ne_zero`).
- Its image is a closed set, and points of the image that are close together come from parameters that are close together. So it has no loose end and does not come back arbitrarily close to itself (`IsGraphCurve.isClosedEmbedding`).
- A change of coordinates of the whole space, real-analytic with a real-analytic inverse, carries the curve exactly onto a straight line (`IsGraphCurve.exists_straightening`).

The last property makes a graph curve a submanifold in the sense of the paper we build on. [FMN16] calls a closed subset M of the space a submanifold of dimension d when each of its points has a chart φ, defined on an open set U around the point, such that φ has continuous derivatives up to a given order and "φ(M ∩ U) is the intersection of a d-dimensional affine subspace with φ(U)". An affine subspace is a flat: a point, a line, a plane and so on, which need not pass through the origin. We write this definition in Lean as `IsSubmanifold k d M`, where k is the number of derivatives. We read the word chart in the usual way, as a map that has an inverse on φ(U) with the same number of derivatives. The quoted sentence leaves that to the word. A graph curve is a submanifold of dimension 1 with derivatives of every order, and one chart defined on the whole space serves every point (`IsGraphCurve.isSubmanifold`). [FMN16] works with two continuous derivatives.

Every graph curve is infinitely long (`IsGraphCurve.eVariationOn_eq_top` in `Unbounded.lean`). The reason is that ℓ reads the parameter off the curve and stretches no distance by more than a fixed factor, so two points of the curve are at least as far apart as their parameters, up to that factor (`IsGraphCurve.exists_mul_abs_le_dist`). What the class does not limit is how much of the curve lies in a bounded region and how sharply it bends. That is what we mean by *nothing bounded*.

The choice has two limits, and both narrow what we prove. A graph curve has dimension one. It is also not compact, since it runs off to infinity in both directions (`IsGraphCurve.not_isCompact_range`). A version of the hypothesis that asks for a compact manifold, or for a manifold of a prescribed dimension of two or more, with nothing else bounded, is not reached by our theorems. The four statements at the top ask only for low dimension, and one is the lowest dimension a manifold can have without being a set of isolated points. By `Hypothesis.mono`, if the hypothesis holds for every distribution with the class `graphCurves`, it holds for every distribution with any class that contains it, such as all one-dimensional submanifolds, or all finite unions of manifolds of dimension at most d.

## The bounded class

A set M is *covered by N balls of radius r* when there are N closed balls of radius r whose union contains M (`CoveredBy M N r`). The class `coveredSets N r` holds every such set. The two numbers bound how much room a member takes up at the scale r.

Sets covered by balls are not manifolds. We use them for two reasons. The first is what Lean has to offer. A bound on a manifold's size and bending is stated through its volume and a quantity called the reach, defined below. Mathlib has no reach. For volume it has the Hausdorff measure of dimension d, which we did not connect to the classes of [FMN16]. So no theorem here is about a class of manifolds with such bounds. The second reason is that a cover by balls is what the arguments about samples use in the end.

The link to manifolds is a published result, which we cite and do not re-prove. It concerns ℝ^D with the usual Euclidean distance. [FMN16] studies the class G(d, V, τ) of submanifolds of the unit ball that are without boundary and have "dimension d, volume less or equal to V, reach greater or equal to τ". The *reach* is the quantity that bounds the bending. That paper defines it as "the supremum of all r such that any point at a distance less than r has a unique nearest point on the manifold". A sharp bend makes the reach small, and so does a narrow neck where two parts of the manifold come close. In the words of [AKCMRW19], the reach "is affected by two factors: the curvature of the manifold and the width of the narrowest bottleneck-like structure of M".

The proof of Corollary 6 of [FMN16] shows that for r ≤ τ every manifold in G(d, V, τ) contains a set of at most C·V·(1/τ^d + 1/r^d) points such that each point of the manifold is at distance less than r from one of them. The distance is that of the surrounding space, and C depends only on d. The corollary itself is stated for every radius, which it writes as √(τr), with the same count. Balls of radius r centred at those points cover the manifold. More balls still cover (`CoveredBy.mono_right`). So every manifold in G(d, V, τ) is in `coveredSets N r` for any whole number N ≥ C·V·(1/τ^d + 1/r^d).

The constant C has no stated value. [RDC25] remarks that [FMN16] "did not present the values of constants that are critical for practical implementation". So for a class of manifolds, N is known only up to C. For the class `coveredSets N r` itself, N is whatever number is chosen, and every bound in this write-up is explicit in it. Chunk 04 says which results pass from the covered class to the manifold class and which do not.

Five facts about covers are used later.

- A subset of a covered set is covered by the same balls (`CoveredBy.mono`).
- A set covered by N balls of radius r is covered by any larger number of balls of any larger radius (`CoveredBy.mono_right`). So the class grows with N and with r.
- A union of two covered sets is covered by the balls of both, so the counts add (`CoveredBy.union`). This is how a union of manifolds, as in [Brown23], enters the class.
- The points within ε of a set covered by N balls of radius r are covered by the N balls with the same centres and radius r + ε (`CoveredBy.cthickening`).
- Any n points are covered by n balls of any radius, one ball on each point (`coveredBy_finset`).

The fact about nearby points turns the hypothesis for this class into a statement about balls alone (`hypothesis_coveredSets_iff` in `Bounded.lean`). For r ≥ 0 and ε ≥ 0, the hypothesis for `coveredSets N r` at (ε, δ) holds exactly when some N balls of radius r + ε hold all but δ of the mass. The numbers r and ε enter only through their sum.

## Tests and margins

A *test* is a rule that looks at a sample of size n and answers yes or no. In Lean it is the set A of samples on which it answers yes, so `iid μ n A` is the probability that the test accepts when the data come from μ. A rule that also uses random numbers of its own is not a test in this sense, and our theorems are not stated for one. A few theorems need the set A to be measurable, and each says so where it is stated. For any other set, `iid μ n A` is the outer measure.

A test can be wrong in two ways. It can reject a distribution that satisfies the hypothesis, or accept one that does not. A test that rejects every sample never makes the second error, so the two have to be weighed together. Chunk 06 proves that no test keeps both errors small for distributions that miss the hypothesis by arbitrarily little: if the two error probabilities add up to less than one, the number of samples needed grows without limit as the margin goes to zero. So the second error is only asked to be small for distributions that fail by a margin. We say μ *fails by a margin η at distance ε* when every set covered by N balls of radius r leaves at least η of the mass of μ farther than ε away (`FarFromAll μ N r ε η` in `Bounded.lean`).

Failing by a margin and failing the hypothesis differ only at the boundary. If the hypothesis for `coveredSets N r` fails at (ε, η), then μ fails by the margin η at distance ε (`farFromAll_of_not_hypothesis`). If μ fails by a margin η > 0 at distance ε, the hypothesis fails at (ε, η′) for every η′ < η (`FarFromAll.not_hypothesis`).

## Nearness as mean squared distance

[FMN16] measures nearness in another way: "Let L(M, P) denote mean-squared distance of a random point from the probability distribution P to M." One direction links the two. If the mean squared distance from μ to M is at most ε²δ, with ε > 0, then μ is near M at (ε, δ) (`nearSet_of_meanSq_le`). This is Markov's inequality: mass more than δ at distance more than ε would alone contribute more than ε²δ to the mean. The other direction needs a limit on how far away the stray mass can be, and we do not prove one. So a statement of ours about nearness at (ε, δ) is not yet a statement about L(M, P).

## What is not in Lean

The definition of the reach and Corollary 6 of [FMN16] are stated in words in this chunk and are not checked by Lean. No Lean theorem here mentions the reach. The corollary is the cited result that carries our theorems over to a class of manifolds, and it is used only where the text says so.

## Changes after this chunk passed review

The review (`reviews/01-terms-round1.md`) passed this chunk with a score of 91 and asked for six qualifications. The chunk as it stood for that review is in commit `55fbe26`. All six are applied above, with the review's two smaller points.

- The sentence on the two errors of a test now carries its condition, that both errors are kept small.
- `Hypothesis.mono` is said to carry upward only the statement that the hypothesis holds.
- With nothing bounded the hypothesis is said to say nothing *a sample can check*.
- That a graph curve is infinitely long and not compact are now Lean theorems (`IsGraphCurve.eVariationOn_eq_top`, `IsGraphCurve.not_isCompact_range`), proved for this revision.
- Mathlib is said to lack the reach, and to have a measure for volume that we did not use.
- `iid` is placed in `Testing.lean`.
- The net of Corollary 6 is described as a set of points, and the measurability condition on a test is stated.

One passage above has since been overtaken. The paragraph on the two limits of the curve says that a version asking for a compact manifold, or for a prescribed dimension of two or more, is not reached by our theorems. Chunk 07 proves the same statements for compact manifolds of every dimension d with 1 ≤ d < D (`lean/ManifoldHypothesis/Compact.lean`, commit `ff1f182`).

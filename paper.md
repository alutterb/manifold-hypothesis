# The manifold hypothesis says nothing a sample can check until the manifold is bounded

*Written by an AI model and reviewed by a second AI model, on a question set by the author. No person has checked it. [Accountability](#accountability) says who did what.*

This draft carries the first of three candidate titles. The other two are below, and the choice is the author's.

- With no bound on the manifold, the manifold hypothesis is true of every sample and beyond every test, and with a bound a sample can refute it at a cost we can state.
- A manifold hypothesis can be refuted from data only after its manifold is bounded, and it can never be confirmed exactly.

## Abstract

The manifold hypothesis says that real data lie on or near a low-dimensional manifold, and we prove in Lean that with nothing about the manifold bounded it says nothing a sample can check: every finite sample lies on a smooth curve and on a compact manifold of any chosen dimension from one up to one less than that of the space, every probability distribution has all but any chosen positive fraction of its mass within any chosen positive distance of such a curve or manifold, and no test on a sample can confirm that all of the mass is exactly on such a set, nor refute it if its set of rejected samples is measurable, while with a bound a sample can refute the hypothesis when the data fail it by a margin, in a worked case with 20,000 samples for sets covered by 100 balls. Seventeen predictions were committed before any proof was tried or any source on the manifold hypothesis opened; the ten mathematical ones were proved as stated, and the answer we expected was wrong in one part, since with part of the mass allowed to lie away from the manifold, and small error rates, the cost of telling two cases apart grows with the square of their closeness where we had forecast the first power. The strongest attempt to break the claims was a reviewer model reading each sentence against its Lean theorem; it found the results about tests claimed for a reading in which they were unproved, and it found that our lower bounds compared the hypothesis with data far outside any bounded region; we answered the first with new theorems and the second only in part, and no person outside the loop has tested anything here. The claims stop at classes of manifolds with bounded volume and bounded reach (the reach is small when a manifold bends sharply or comes close to itself), to which our tests carry over only through a cited result, in one direction, and with a number of samples known only up to a constant that has no stated value, and to which three of our lower bounds carry over through the definition of the class in the same paper, and we do not prove whether a bound on the volume alone, or on the reach alone, would be enough.

## Claims ledger

A *distribution* is the probability law the data are drawn from, and a *sample* is n independent draws from it. A *test* is a fixed rule that looks at a sample and accepts or rejects. A version of the hypothesis allows a *stray mass* δ when it asks only that all but δ of the mass lie within its distance of some set of the class. A distribution *fails by a margin* η when every set of the class leaves at least η of the mass farther from it than a stated distance, with η larger than the stray mass allowed. The *reach* of a manifold is the largest number r such that every point at distance less than r from the manifold has exactly one nearest point on it. It is small when the manifold bends sharply or comes close to itself.

| # | Claim | Evidence | What would show it false | Status |
| --- | --- | --- | --- | --- |
| 1 | **With nothing about the manifold bounded, the hypothesis says nothing a sample can check.** Every finite sample in ℝ^D lies on a smooth curve that never crosses itself, and on a compact manifold of any dimension d with 1 ≤ d < D. Every distribution has all but δ of its mass within ε of such a curve, and of such a manifold, for every ε > 0 and δ > 0. Read exactly, as all of the mass on the manifold with D ≥ 2, it is false for every distribution with a density and true for every distribution with finitely many values. A sample shows none of this. A test with a measurable set of rejected samples that rarely rejects when the exact reading is true rarely rejects anything, and a test that accepts one distribution accepts, almost as often, another that sits on no set of volume zero. | `exists_graphCurve_through_finite`, `hypothesis_graphCurves`, `exists_compactSubmanifold_through_finite`, `hypothesis_compactSubmanifolds`, `hypothesis_compactSubmanifolds_of_compact`, `not_onSet_of_isSubmanifold`, `onSet_graphCurve_of_finite`, `onSet_compactSubmanifold_of_finite`, `no_refutation_exact`, `no_refutation_exact_compact`, `no_confirmation_exact` | A Lean statement that does not say what the prose says. A version of the hypothesis in use that has no bound and whose class contains neither the graph curves nor, for some dimension from 1 to D − 1, the round spheres moved by a change of coordinates that our proof builds. The Lean statements are for a class that contains the graph curves, or all compact real-analytic submanifolds of some dimension. A class that contains the moved spheres and not all of those submanifolds is covered by the proof and not by a Lean statement. | Supported. Proved in Lean for two classes: the graph curves, and all compact real-analytic submanifolds of each dimension from 1 to D − 1. |
| 2 | **A bound gives it content.** Take the sets that N balls of radius r cover. N + 1 sample points that are pairwise more than 2(r + ε) apart are not all within ε of any such set, and N points always lie on one. A distribution whose density is at most c has at most c·N·ω·(r + ε)^D of its mass within ε of such a set, where ω is the volume of the unit ball. In 16 dimensions, a million balls with r + ε ≤ 1 have at most a tenth of the mass of the standard Gaussian within ε of them. | `card_le_of_coveredBy`, `coveredBy_of_card_le`, `measure_cthickening_le_of_density'`, `stdGaussian_sixteen` | A Lean statement that does not say what the prose says. | Supported. |
| 3 | **A sample can tell a distribution that satisfies a bounded version from one that fails it by a margin.** With 100 balls and both errors at most 1/20, 20,000 samples are enough when no mass may stray and the margin is 1/20. When 1/20 of the mass may stray and the margin is 1/4, 70,000 are enough. The two cases also differ in the distance, ε for the first and r + 2ε for the second. The dimension D does not enter. | `covering_test_accepts`, `covering_test_rejects_of_sample_size`, `covering_test_example`, `tolerant_test_accepts_of_sample_size`, `tolerant_test_rejects_of_sample_size`, `tolerant_test_example` | A Lean statement that does not say what the prose says. | Supported. |
| 4 | **No test does this without a margin, and none does it with few samples.** For the two jobs of claim 3 every test needs at least 27 and 5 samples. With stray mass allowed and β < (1 − α)², the floor grows with the square of the closeness of the two cases. It is 1,632 samples for telling a stray mass of 1/20 from 11/200. These three floors hold for every class whose members are covered by the balls, with a non-empty member for the last two. For the class of all sets covered by the balls they rise to 56, 14 and 6,015. With 100 balls, the floors of 27 and 1,632 hold as well for a test that is promised only data in the unit ball of a space of 16 or more dimensions, when r + ε ≤ 1/2 for the first and r + ε₁ ≤ 1/2 for the second, where ε and ε₁ are the distances beyond which those two theorems count mass as far. With 100 balls, the floor of 6,015 holds for a test that is promised only data in the unit ball of a space of 100 or more dimensions with the usual distance, when r + ε₁ ≤ 1/2. For the covered class the floor also grows like the square root of N, for a test with a measurable set of rejected samples. That floor asks two things of a test, that it rarely reject a distribution on a set of the class and that it reject some one distribution. For those two the square root is the right order, since a test that looks only for two nearby sample points meets them with 25 samples for 100 balls and with 246 for 10,000, where the floor gives 10 and 95. | `no_confirmation`, `no_confirmation_stray`, `no_confirmation_stray_sq`, `no_confirmation_stray_whole_space`, `no_confirmation_ball`, `no_confirmation_stray_sq_ball`, `no_confirmation_stray_separated`, `no_confirmation_stray_orthonormal`, `sq_ge_of_covered`, `collision_test_of_sample_size`, and their worked numbers in `Examples.lean` | A test that meets the conditions of one of these theorems with fewer samples. | Supported. The floors are far below what our tests use. For data in a bounded region, with a stray mass below one half allowed, a floor that grows without limit as the margin shrinks is proved for the covered class only. For a class inside it the floor is proved down to a fixed margin and no further. Whether the jobs of claim 3 need more samples than the square root of N, as N grows, is not settled here. Standing prediction 2 is about that. |
| 5 | **Claims 2 to 4 are about sets covered by balls, and they carry over to manifolds of bounded volume and reach in one direction only.** A manifold of the class of [FMN16] is covered by a number of balls fixed by its dimension, volume, reach and the radius. So failing the covered version means failing the manifold version. The floors 27, 5 and 1,632 of claim 4 apply to a test of the manifold version that is promised nothing about the data, in a space of finite dimension. That step does not need the cited corollary. The manifolds of that class lie in the unit ball by its definition, so one ball of radius 1 covers each, and the three theorems hold for any class whose sets are all covered by the same number of balls of one radius, whatever the number and the radius, with a non-empty set in the class for the last two. The floors 56, 14 and 6,015 do not apply, since they are proved for the covered class only. Satisfying the covered version says nothing about manifolds. | Corollary 6 of [FMN16], cited and not re-proved, and the definition of its class as quoted in the ledger. `Hypothesis.mono`, `no_confirmation_of_subset`, `no_confirmation_stray`, `no_confirmation_stray_sq`, `uniformBall_covered_not_submanifold` | An error in the cited corollary, or in our reading of it or of the definition. | Partial. That failing the covered version means failing the manifold version rests on a published result that Lean did not check. Lean has no class of manifolds of bounded volume and reach, so the step for the three floors rests on the quoted definition. |

## The finding

### The question

The author's question was: "Can we set an auto research loop to try to prove or disprove the manifold hypothesis?"

The manifold hypothesis says that real data lie on or near a low-dimensional manifold. Here it is as four papers state it.

- Real-world data in high-dimensional spaces "are expected to concentrate in the vicinity of a manifold M of much lower dimensionality" [BCV13].
- "the data lies on an unknown manifold of low intrinsic dimension" [Brown23].
- "high-dimensional data lies on or near a low-dimensional manifold" [KWW24].
- "data lies on or close to an unknown manifold of low intrinsic dimension" [vRR23].

This is a claim about data, so no proof can settle it for all data. The author was told this and chose a loop with theory only, in these words: "Formalise a precise version and prove or disprove it under stated assumptions about the data (for example, how many samples a test needs), Lean-verified. No experiments."

The difficulty is that the sentence leaves three things open. It does not say what the data are: the finite sample in hand, or the probability distribution the sample was drawn from. It does not say what lying on or near a manifold means. And it does not say which manifolds are allowed. Each way of closing the three gives a different statement, and the statements do not have the same answer.

### The one idea

The key insight is that one of the three choices decides almost everything: whether anything about the manifold is bounded. By a bound we mean a limit on how large the manifold is and how sharply it bends, such as a largest volume and a smallest radius of curvature.

With no bound, a manifold may be a curve long and winding enough to visit any finite set of points, or a sphere bent until it does. Then the hypothesis holds for every sample, so it tells us nothing about the sample. For the distribution behind the sample there are two cases. Read as *near*, the hypothesis again holds for every distribution. Read as *on*, it is false for every distribution that has a density and true for some others, and no test can tell which, however many samples it is given.

With a bound, the hypothesis is a property that some distributions have and others lack. A test on a sample can then tell a distribution that has it from one that misses it by a margin, and we can say how many samples that takes. No test can do this without a margin.

Table 1 is the display this paper is built around. Behind each cell is a theorem checked in Lean, named in the cell. The notes under the table say where a cell rests on more than Lean.

**Table 1.** What each reading of the hypothesis says. *On* means all of the mass is on the manifold. *Near* means all but a stray fraction δ of the mass is within a distance ε of it.

| Reading of the hypothesis | For the sample in hand | For the distribution the sample came from |
| --- | --- | --- |
| On a manifold, nothing bounded | True of every sample (`exists_graphCurve_through_finite`, `exists_compactSubmanifold_through_finite`) | False when there is a density (`not_onSet_of_isSubmanifold`), true when the values are finitely many (`onSet_graphCurve_of_finite`). No test with a measurable set of rejected samples refutes it, and no test confirms it, at any sample size (`no_refutation_exact`, `no_confirmation_exact`) |
| Near a manifold, nothing bounded | True of every sample (the same two theorems) | True of every distribution (`hypothesis_graphCurves`, `hypothesis_compactSubmanifolds`) |
| On a manifold from a bounded class | True of some samples and false of others (`card_le_of_coveredBy`, `coveredBy_of_card_le`) | False when there is a density (`not_onSet_of_isSubmanifold`). Otherwise as in the row below |
| Near a manifold from a bounded class | True of some samples and false of others (the same two theorems) | True of some distributions and false of others (`not_hypothesis_of_density`). A test tells the two kinds apart when the second kind fails by a margin, from a stated number of samples (`covering_test_rejects_of_sample_size`, `tolerant_test_rejects_of_sample_size`). No test does so without a margin (`no_confirmation`, `no_confirmation_stray`) |

Five notes say exactly what the cells claim.

- **The space.** The data are in ℝ^D with D ≥ 2, so that a curve has lower dimension than the space. The entries that say *true of every sample* and *true of every distribution* hold for curves when D = 1 as well, where the curve is the whole line and they say nothing.
- **Rows 1 and 2.** The manifold is from one of two classes with nothing bounded, both defined below: smooth curves that are graphs over a line, and compact manifolds of any chosen dimension d with 1 ≤ d < D. Row 2 holds for every ε > 0 and δ > 0, and with δ = 0 when the mass sits on a closed and bounded set.
- **The entry about densities.** It is about submanifolds of dimension below D, and for them it needs no bound. It is false for the stand-in class of rows 3 and 4: one ball covers a ball, and the uniform distribution on a ball has a density.
- **Rows 3 and 4.** The Lean statements are about sets covered by a fixed number N of balls of radius r. They carry over to manifolds of bounded volume and bending through a published result that is not checked in Lean, and in one direction. One entry needs less than that result. That no test works without a margin is proved for any class whose sets are all covered by one fixed number of balls of one radius, and by the definition of the class of [FMN16] one ball of radius 1 covers each of its manifolds. So for manifolds these two rows are not machine-checked from end to end. For manifolds the margin of the tests is also measured against the covered class, so a distribution that is far from every manifold of the class and near some set covered by the balls is not caught. The section *From sets covered by balls to manifolds* says what carries over.
- **The tests in row 4.** A test is asked to accept a distribution that has all but δ of its mass within ε of a member, and to reject one for which every member leaves at least η of the mass farther than r + 2ε away, with η > δ. The two cases leave a gap in the distance, ε against r + 2ε, and in the stray mass, δ against η. No test works without the gap in the stray mass: if its two error probabilities add up to less than one, the number of samples it needs grows without limit as η − δ goes to zero. That is proved for a test whose guarantees cover every distribution on ℝ^D. For a test that is promised only data in a ball it is proved in two cases. With no stray mass allowed, it holds when the class is small beside the ball (`no_confirmation_ball`). With a stray mass δ < 1/2 allowed, it holds for the class of all sets covered by N balls, when the ball has room for 2N points that are far enough apart (`no_confirmation_stray_wide_ball`, `no_confirmation_stray_orthonormal`). For a class inside the covered class, with stray mass allowed and data in a ball, it is not proved.

Several facts in this table are already in print in some form, and we say so where each appears. What we add is the table as a whole with a Lean theorem behind every cell, the statement that every distribution is near a curve, the two statements that no test decides the exact reading, and sample sizes with every constant written out. We did not find those statements in the sources we opened. We did not search exhaustively.

### Terms

Every definition below is in `lean/ManifoldHypothesis/Defs.lean` unless another file is named.

**The data.** Data are points of ℝ^D. In Lean the space is a finite-dimensional real normed space `E`, and a theorem that needs more says so. A *sample* is a finite set of points, or a list of n points when repeats matter. A *distribution* μ is a probability measure on ℝ^D, the law of one data point. A sample of size n from μ is n independent draws, and its law is the product measure `iid μ n`, defined in `Testing.lean`. A claim about data not yet collected has to be about the distribution, so we treat both.

**On and near.** A distribution μ *sits on* a set M when the points outside M have mass zero (`OnSet μ M`). A sample is on M when each of its points is in M. Being near takes two numbers. A distance ε ≥ 0 says how far from M still counts as near. A stray mass δ ≥ 0 says how much of the distribution may lie farther away than that. So μ is *near M at (ε, δ)* when the points farther than ε from M have mass at most δ (`NearSet μ M ε δ`). The distance from a point to a set is the smallest distance to a point of the set, or the greatest lower bound of those distances when no point is closest.

The literature draws the same line. [Loaiza24] separates "a literal interpretation", in which the distribution is supported on the manifold, from a reading in which it "simply concentrates most of its mass around a manifold – rather than all of it". The first is our *on*. The second is our *near*, once ε and δ are given values.

**The hypothesis for a class of sets.** Let 𝓜 be a class of subsets of ℝ^D, the manifolds that are allowed. The *hypothesis for 𝓜 at (ε, δ)* says that μ is near some member of 𝓜 at (ε, δ) (`Hypothesis 𝓜 μ ε δ`). Three small facts tie the readings together.

- Mass that sits on M is near M at every (ε, δ) (`OnSet.nearSet`).
- For a closed set M, that is a set that contains all of its limit points, near at (0, 0) says the same as on (`nearSet_zero_zero_iff`).
- The hypothesis gets easier when the class grows, when ε grows and when δ grows (`Hypothesis.mono`).

We use the third fact in both directions. If every distribution satisfies the hypothesis for a small class, every distribution satisfies it for any larger class. If a distribution fails it for a large class, it fails it for any smaller one.

**Submanifolds.** We take the definition of the paper we build on. [FMN16] calls a closed subset M of the space a submanifold of dimension d when each of its points has a chart φ, defined on an open set U around the point, such that φ has continuous derivatives up to a given order and "φ(M ∩ U) is the intersection of a d-dimensional affine subspace with φ(U)". An affine subspace is a flat: a point, a line, a plane and so on, which need not pass through the origin. We write this definition in Lean as `IsSubmanifold k d M`, where k is the number of derivatives. We read the word chart in the usual way, as a map that has an inverse on φ(U) with the same number of derivatives. The quoted sentence leaves that to the word. [FMN16] works with two continuous derivatives.

**Two classes with nothing bounded.** We will show that the hypothesis says nothing a sample can check when nothing is bounded, and for that we have to pick a class. A large class makes the hypothesis easy to satisfy, so a result that it holds would be cheap for a large class. We take two small ones.

The first is curves of the simplest kind. A *graph curve* is a map γ from the real line into ℝ^D with two properties (`IsGraphCurve`). It is real-analytic, which means it has derivatives of every order and equals its Taylor series near each point. And some linear function ℓ on ℝ^D reads the parameter back off the curve, so that ℓ(γ(t)) = t for every t. Think of ℓ as one coordinate of the space. The curve is then the graph of a function of that coordinate, the way y = f(x) is a graph over the x-axis. The class `graphCurves` is the set of images of graph curves. The function ℓ gives the curve the properties one asks of a manifold.

- It never visits a point twice, because ℓ recovers t from γ(t) (`IsGraphCurve.injective`).
- Its velocity is never zero, because ℓ applied to the velocity is 1 (`IsGraphCurve.deriv_ne_zero`).
- Its image is a closed set, and points of the image that are close together come from parameters that are close together. So it has no loose end and does not come back arbitrarily close to itself (`IsGraphCurve.isClosedEmbedding`).
- A change of coordinates of the whole space, real-analytic with a real-analytic inverse, carries the curve exactly onto a straight line (`IsGraphCurve.exists_straightening`). So a graph curve is a submanifold of dimension 1 with derivatives of every order, and one chart defined on the whole space serves every point (`IsGraphCurve.isSubmanifold`).

A graph curve has dimension one, it is not compact, since it runs off to infinity in both directions (`IsGraphCurve.not_isCompact_range`), and it is infinitely long (`IsGraphCurve.eVariationOn_eq_top` in `Unbounded.lean`). A reader may hold that the hypothesis means a compact manifold, or one of a given dimension. The second class answers that. For 1 ≤ d < D, `compactSubmanifolds d` is the class of all compact real-analytic submanifolds of dimension d (`Compact.lean`). Every point of such a set has a flat neighbourhood, so it has no boundary. The theorems about this class are for ℝ^D with the usual distance, the one that comes from an inner product.

What neither class limits is how much of the manifold lies in a bounded region and how sharply it bends. That is what we mean by *nothing bounded*.

**The bounded class.** A set M is *covered by N balls of radius r* when there are N closed balls of radius r whose union contains M (`CoveredBy M N r`). The class `coveredSets N r` holds every such set. The two numbers bound how much room a member takes up at the scale r.

Sets covered by balls are not manifolds. We use them for two reasons. The first is what Lean has to offer. A bound on a manifold's size and bending is stated through its volume and a quantity called the reach, defined below. Mathlib has no reach. For volume it has the Hausdorff measure of dimension d, which we did not connect to the classes of [FMN16]. So no theorem here is about a class of manifolds with such bounds. The second reason is that a cover by balls is what the arguments about samples use in the end.

The link to manifolds is a published result, which we cite and do not re-prove. It concerns ℝ^D with the usual Euclidean distance. [FMN16] studies the class G(d, V, τ) of submanifolds of the unit ball that are without boundary and have "dimension d, volume less or equal to V, reach greater or equal to τ". The *reach* is the quantity that bounds the bending. That paper defines it as "the supremum of all r such that any point at a distance less than r has a unique nearest point on the manifold". A sharp bend makes the reach small, and so does a narrow neck where two parts of the manifold come close. In the words of [AKCMRW19], the reach "is affected by two factors: the curvature of the manifold and the width of the narrowest bottleneck-like structure of M".

The proof of Corollary 6 of [FMN16] shows that for r ≤ τ every manifold in G(d, V, τ) contains a set of at most C·V·(1/τ^d + 1/r^d) points such that each point of the manifold is at distance less than r from one of them. The distance is that of the surrounding space, and C depends only on d. Balls of radius r centred at those points cover the manifold, and more balls still cover (`CoveredBy.mono_right`). So every manifold in G(d, V, τ) is in `coveredSets N r` for any whole number N ≥ C·V·(1/τ^d + 1/r^d).

The constant C has no stated value. [RDC25] remarks that [FMN16] "did not present the values of constants that are critical for practical implementation". So for a class of manifolds, N is known only up to C. For the class `coveredSets N r` itself, N is whatever number is chosen, and every bound in this paper is explicit in it.

One fact about covers is used throughout. The points within ε of a set covered by N balls of radius r are covered by the N balls with the same centres and radius r + ε (`CoveredBy.cthickening`). It turns the hypothesis for this class into a statement about balls alone (`hypothesis_coveredSets_iff` in `Bounded.lean`): for r ≥ 0 and ε ≥ 0, the hypothesis for `coveredSets N r` at (ε, δ) holds exactly when some N balls of radius r + ε hold all but δ of the mass.

**Tests and margins.** A *test* is a rule that looks at a sample of size n and answers yes or no. In Lean it is the set A of samples on which it answers yes, so `iid μ n A` is the probability that the test accepts when the data come from μ. A rule that also uses random numbers of its own is not a test in this sense, and our theorems are not stated for one. A few theorems need the set A to be measurable, and each says so where it is stated. For any other set, `iid μ n A` is the outer measure, the smallest probability of a measurable set that contains A.

A test can be wrong in two ways. It can reject a distribution that satisfies the hypothesis, or accept one that does not. A test that rejects every sample never makes the second error, so the two have to be weighed together. We will prove that no test keeps both errors small for distributions that miss the hypothesis by arbitrarily little. So the second error is only asked to be small for distributions that fail by a margin. We say μ *fails by a margin η at distance ε* when every set covered by N balls of radius r leaves at least η of the mass of μ farther than ε away (`FarFromAll μ N r ε η` in `Bounded.lean`). Failing by a margin and failing the hypothesis differ only at the boundary (`farFromAll_of_not_hypothesis`, `FarFromAll.not_hypothesis`).

**Nearness as mean squared distance.** [FMN16] measures nearness in another way: "Let L(M, P) denote mean-squared distance of a random point from the probability distribution P to M." One direction links the two. If the mean squared distance from μ to M is at most ε²δ, with ε > 0, then μ is near M at (ε, δ) (`nearSet_of_meanSq_le`). This is Markov's inequality. The other direction needs a limit on how far away the stray mass can be, and we do not prove one. So a statement of ours about nearness at (ε, δ) is not yet a statement about L(M, P).

### With nothing bounded, every sample lies on a manifold

Suppose no bound is put on the manifold. What does the hypothesis then say about the n points in hand? The key insight is that a curve can visit any finite list of points one after another, and nothing in the hypothesis stops it from being as long and as winding as that takes.

**Theorem** (`exists_graphCurve_through_finite`). In ℝ^D with D ≥ 1, every finite set of points lies on the image of a graph curve.

So the reading *the sample lies on a low-dimensional manifold*, with nothing bounded, is true of every sample. It is true of pure noise, and of points placed by an adversary. Because it holds for every sample, it tells us nothing about the one we have.

The proof builds the curve in three steps.

1. Pick a linear function ℓ on ℝ^D that takes a different value at each sample point. One exists because the differences between distinct sample points are finitely many nonzero vectors, and some linear function vanishes on none of them (`exists_dual_forall_ne_zero`). In the plane, this is choosing a direction along which no two sample points are level. The Lean proof adds one more nonzero vector to the list, so that ℓ is not the zero function even when the sample is a single point.
2. Let the curve visit the sample point x at the time t = ℓ(x). The times are all different, so a polynomial curve c passes through each point at its time. This is Lagrange interpolation, and each coordinate of c is a polynomial of degree at most the number of points minus one.
3. Fix a vector u with ℓ(u) = 1 and set γ(t) = c(t) + (t − ℓ(c(t)))·u. Then ℓ(γ(t)) = t for every t. Each coordinate of γ is still a polynomial in t, so γ is real-analytic, and the two properties together make it a graph curve. At the time of a sample point the correction is zero, since ℓ(c(ℓ(x))) = ℓ(x), so γ still passes through every sample point.

A small case shows the steps. Take the three points (0, 0), (1, 1) and (2, 0) in the plane, and let ℓ read the first coordinate. The times are 0, 1 and 2. The interpolating curve is c(t) = (t, 2t − t²), a parabola, and it already satisfies ℓ(c(t)) = t, so no correction is needed. A thousand points make a curve of degree up to 999.

The fact itself is in print. [RDC25] writes: "Classical Lagrange interpolation asserts that any finite sample of points can be fit exactly by a manifold. The resulting manifold may have extremely high curvature". What the Lean theorem adds is that the fitted set is a manifold in a checked sense, in every dimension D ≥ 1.

A reader can object that such a curve is not what the hypothesis means by a manifold. It has dimension one, it runs off to infinity at both ends, and it is infinitely long. Perhaps a sample cannot always be fitted by a manifold that is compact, or by one of dimension five. It can.

**Theorem** (`exists_compactSubmanifold_through_finite`). Let 1 ≤ d < D. Every finite set of points in ℝ^D, with the usual distance, lies on a compact real-analytic submanifold of dimension d.

The curve was easy to build because one chart straightens all of it, and the proof had only to adjust one formula. A sphere is described by several charts, and there is no single formula to adjust. The key insight is to leave the manifold alone and move the space. Take a round sphere, a compact manifold we understand. A change of coordinates of the whole space, smooth with a smooth inverse, carries it to another compact manifold. So it is enough to find a change of coordinates that carries some points of the sphere onto the sample.

1. **A linear function that separates the sample.** As before, choose a linear function ℓ that takes different values at different sample points (`exists_clm_injOn`).
2. **A sphere on which ℓ reaches every value it has on the sample.** Take a linear subspace V of dimension d + 1 that contains the direction in which ℓ grows, and in it the sphere of radius R about the origin, with R large. For each sample point y the sphere has a point q(y) with ℓ(q(y)) = ℓ(y). To find it, go from the origin along the direction in which ℓ grows until ℓ has the value ℓ(y). Then make up the rest of the radius along a direction of V on which ℓ is zero. Because d ≥ 1, V has such a second direction.
3. **A shear** (`exists_shear`). Move each point x by an amount that depends only on ℓ(x), in a direction along which ℓ does not change. In a formula, Φ(x) = x + h(ℓ(x)), where h is a curve of polynomials with ℓ(h(t)) = 0 for every t. Such a map slides each level set of ℓ along itself, and x ↦ x − h(ℓ(x)) undoes it. Choose h by Lagrange interpolation so that h(ℓ(y)) = y − q(y) for each sample point y. Then Φ(q(y)) = q(y) + (y − q(y)) = y.
4. **The image of the sphere.** It is compact, because Φ is continuous. It is a submanifold of dimension d, because the sphere is one (`isSubmanifold_sphere_inter`) and a change of coordinates of the whole space carries the charts along (`IsSubmanifold.image`). It contains every sample point.

For the three points above with d = 1, let ℓ again be the first coordinate. On the circle of radius 2 about the origin, the points (0, 2), (1, √3) and (2, 0) have first coordinates 0, 1, 2. The shear moves each point (x₁, x₂) straight up or down, to (x₁, x₂ + g(x₁)), where g is the quadratic with g(0) = −2, g(1) = 1 − √3 and g(2) = 0. It carries the three points of the circle to (0, 0), (1, 1) and (2, 0). The image of the circle is a closed curve with no corner and no crossing that passes through the three points.

We do not claim this theorem is new, and we did not search for it. Moving finitely many points to chosen places by a change of coordinates of the space is a routine construction in differential topology. We cite no source for it, because we opened none. What is added is the checked statement, for the published definition of a submanifold.

Every manifold built this way is a round sphere moved by a change of coordinates of the whole space. A class that contains those inherits the results in which the hypothesis holds (`Hypothesis.mono`). It also inherits the result, given below, that no test refutes the exact reading, because every finite set still lies on a member (`no_refutation_of_forall_finite_subset`). Both steps start from the fact that every finite set lies on one of the moved spheres. That fact is read off the proof and is not stated in Lean. The theorem is for the usual distance, the one that comes from an inner product. That restriction comes from the proof and not from the class. Any two norms on ℝ^D are within constant factors of each other, so the statements for every ε > 0 carry over to every norm, by a step that is not in Lean.

A sample that is on a set is within any distance of it. So the reading *near a manifold* is also true of every sample when nothing is bounded.

The hypothesis can also hold for free without any bending. Any n + 1 points lie in a flat of dimension at most n (`exists_affineSubspace_through`). So if the class allows flats of dimension up to n, a sample of n + 1 points lies on a member. A claim that data lie on a manifold of dimension at most 40 cannot be contradicted by 41 points on the grounds of bending, because the flat through them does not bend. A flat extends without end, so a class that also bounds the volume of its members excludes it, and we prove nothing for that case.

### With nothing bounded, every distribution is near a manifold

A sample is finite, and a curve can thread it. A distribution can spread its mass over all of ℝ^D, and when D ≥ 2 no graph curve passes through every point of the space. Being near asks for less: all but δ of the mass within ε.

**Theorem** (`hypothesis_graphCurves`, `hypothesis_compactSubmanifolds`). Let μ be any probability distribution on ℝ^D, D ≥ 1. For every ε > 0 and every δ > 0, some graph curve has all but δ of the mass of μ within ε of it. For D ≥ 2 with the usual distance, and each d with 1 ≤ d < D, so does some compact real-analytic submanifold of dimension d.

Nothing is assumed about μ. It may have a density, heavy tails, or mass spread over the whole space. The proof has three steps.

1. Some closed and bounded region holds all but δ of the mass. This is true of every probability distribution on ℝ^D, because the mass outside a ball of radius R goes to zero as R grows.
2. Finitely many balls of radius ε cover that region.
3. The theorems above give a member of the class through the centres of those balls. Every point of the region is within ε of a centre, and the centre is on the member.

The proof uses one property of the class: every finite set of points lies on a member. The Lean statement `hypothesis_of_forall_finite_subset` is the general form, for any class with that property.

So the reading *the distribution concentrates near a low-dimensional manifold*, with nothing bounded, is true of every distribution. It is true of the standard Gaussian in a thousand dimensions with ε = 0.01 and δ = 0.01.

The stray mass δ is there only for the tails. If all of the mass of μ sits on a closed and bounded set, the hypothesis holds at (ε, 0) for every ε > 0 (`hypothesis_graphCurves_of_compact`, `hypothesis_compactSubmanifolds_of_compact`). Pixel intensities are bounded, and so are vectors scaled to unit length. For such data the *near* reading with nothing bounded holds with no stray mass at all.

The distance ε cannot be taken to zero in these theorems. A distribution with a density in ℝ^D, D ≥ 2, gives mass zero to every graph curve and every compact manifold of lower dimension. So at distance zero all of its mass is stray, and the hypothesis fails at (0, δ) for every δ < 1 (`not_hypothesis_graphCurves_dist_zero`, `not_hypothesis_compactSubmanifolds_dist_zero`). With δ = 0 as well the reading is *on*, treated below.

The statistics literature knows the phenomenon and assumes it away. [KRW19] impose regularity conditions on their class "to avoid pathological cases, such as space-filling manifolds". [EED22] explain why some control of the geometry is needed: "otherwise we could have a 1-dimesional submanifold so interwoven that it looks as a d-dimensional manifold for some d ⩾ 2" (the spelling is the source's). The theorems above say this in the terms of the hypothesis. With no control, an interwoven curve comes within ε of nearly all of any distribution.

We did not find this statement about distributions in the sources we opened, and we did not search exhaustively. The closest result we found is [AIE26], which is dated two weeks before this work. It concerns a different kind of data, the distances between points measured inside the manifold, and concludes that "For the manifold hypothesis to constrain finite intrinsic distance data, the candidate manifolds must therefore satisfy further conditions."

### What the fit costs

The manifold that threads a sample pays for it in size and bending, and for a curve the price can be computed.

**Theorem** (`length_ge_of_near_separated`). Take any curve and a set T of times. Suppose that at times in T the curve comes within ε of each of m + 1 points, any two of which are at least s apart. Then the part of the curve traced at the times in T has length at least m·(s − 2ε).

The reason is short. To get from within ε of one point to within ε of another, the curve has to travel at least s − 2ε. It has to do this m times, in whatever order it visits the points. The theorem needs no smoothness and holds for any map from the line into the space. In Lean the length is `eVariationOn γ T`, the supremum over finite increasing lists of times in T of the summed distances between consecutive points of the curve.

So the stretch of a curve that passes through 1,000 points pairwise at least 1 apart has length at least 999. Read the other way (`card_sub_one_mul_le_of_length_le`), a stretch of curve of length at most L comes within ε of at most 1 + L/(s − 2ε) points that are pairwise at least s apart, when s > 2ε. A sample with more such points is not within ε of any stretch of curve of length at most L.

This is the first place where a bound gives the hypothesis content. With no limit on the length of the stretch, every sample fits. With one, a sample can fail to fit, and counting well-separated sample points shows it. The section *A bound gives the hypothesis content* does the same for a bound that also covers manifolds of higher dimension, the compact ones above among them.

### Read as *on*, it is false for every distribution with a density

The last two sections showed that with nothing bounded every distribution is near a manifold. Now take the other reading for a distribution: all of its mass sits on a manifold of dimension below D. Under this reading some distributions satisfy the hypothesis and some do not. The difficulty is that the line between them is drawn by how the numbers were measured and stored, and that no sample can find it.

A distribution has a density when its mass is given by integrating a function against volume. What we use is one consequence: such a distribution gives mass zero to every set of volume zero. The Lean statements assume exactly that (`μ ≪ vol`), and *a distribution with a density* means a distribution with this property. The theorems of this section and the next two are in `Exact.lean` and `Untestable.lean`.

The key insight is that a surface has no volume. A sheet of paper in a room, however crumpled, takes up none of the room's volume.

**Theorem** (`addHaar_image_eq_zero_of_finrank_lt`, `measure_iUnion_image_eq_zero`). Let d < D, and let g be a map from ℝ^d into ℝ^D that is differentiable on a set s. Then the image g(s) has volume zero. So a distribution with a density gives mass zero to g(s), and to any countable union of such images, whose dimensions may differ.

The map g needs only to be differentiable. The proof extends g to a map of ℝ^D into itself whose derivative is never invertible, and applies the form of Sard's theorem that Mathlib has for such maps. A submanifold of dimension d < D is a set of this kind near each of its points. A chart carries the part of it near a point into a d-dimensional flat, so the inverse of the chart carries a piece of the flat back onto that part (`IsSubmanifold.locallyLowerDim`). Countably many such neighbourhoods cover the submanifold, and each part has volume zero.

**Theorem** (`not_onSet_of_isSubmanifold`). A probability distribution on ℝ^D with a density does not sit on any submanifold of dimension d < D whose charts have a continuous derivative.

So the reading *the data lie on a low-dimensional manifold* is false for every distribution with a density. No bound is involved. It is false for a manifold of any size and bending, compact or not. It is also false for a countable union of manifolds of different dimensions, all below D, which is the form the hypothesis takes in [Brown23] (`not_onSet_iUnion_isSubmanifold`). Two wider statements are also in Lean. A distribution with a density does not sit on any set that is, near each of its points, contained in a differentiable image of a piece of a lower-dimensional space (`not_onSet_of_locallyLowerDim`), or on any countable union of differentiable images of lower-dimensional spaces (`not_onSet_iUnion_image`).

The fact is known. [Loaiza24] notes that "being manifold-supported implies that it is not a full-dimensional density (i.e. with respect to the D-dimensional Lebesgue measure)". What is added here is the checked statement, for the published definition of a submanifold, with countable unions included.

### Noise decides it, and so does rounding

Measured data carry noise. If the noise is independent of the clean data and has a density, the measured data have a density too, whatever the clean data were.

**Theorem** (`conv_absolutelyContinuous_vol`). Draw a point from any distribution μ and add an independent noise vector drawn from a distribution with a density. The law of the sum gives mass zero to every set of volume zero.

So the noisy data sit on no submanifold of lower dimension whose charts have a continuous derivative (`not_onSet_isSubmanifold_of_noise`), and on no countable union of differentiable images of lower-dimensional spaces (`not_onSet_of_noise`). The size of the noise does not matter. Take clean data on a circle in the plane and add independent noise drawn uniformly from a disc of radius one billionth. The uniform distribution on a ball has a density (`uniformBall_le` in `Spread.lean`), so the noisy data sit on no one-dimensional submanifold whose charts have a continuous derivative.

Data as a point on a manifold plus noise is a standard model. In [GPVW12] the data are "unobserved variables drawn from a distribution supported on a manifold" plus noise. Their noise is of another kind than ours. They write that "the noise is perpendicular to the manifold", so it depends on the clean point, and our theorem does not cover it.

Rounding goes the other way. Data stored with finite precision take finitely many values, and a distribution on finitely many points always sits on a member of either class with nothing bounded (`onSet_graphCurve_of_finite`, `onSet_compactSubmanifold_of_finite`). An 8-bit image with a million pixels takes at most 256 to the power one million values, which is finite.

Put the two side by side. The same underlying data are on no manifold when measured with continuous noise, and on a smooth curve once the measurement is rounded. Under the exact reading with nothing bounded, whether the hypothesis holds is decided in these two cases by how the numbers were stored, and by nothing else about the data.

### No test can refute the exact reading, and none can confirm it

Can a sample tell whether the exact reading holds? Let a test reject the hypothesis on a set W of samples of size n. Its false alarm rate is the largest probability with which it rejects a distribution that satisfies the hypothesis. One would like a test with a small false alarm rate that still rejects some distribution often.

**Theorem** (`no_refutation_exact`, `no_refutation_exact_compact`). Let W be a measurable set of samples of size n in ℝ^D, D ≥ 1. Suppose that for every probability distribution μ that sits on a graph curve, n independent draws from μ land in W with probability at most α. Then for every probability distribution ν at all, n independent draws from ν land in W with probability at most α. The same holds, for D ≥ 2 with the usual distance and 1 ≤ d < D, with compact real-analytic submanifolds of dimension d in place of graph curves.

So a test that rarely rejects when the hypothesis is true rarely rejects anything. It rejects a Gaussian, or the uniform distribution on a cube, no more often than its false alarm rate. This holds at every sample size n.

The key insight is that sampling from a long list is the same as sampling from the distribution the list came from, until an entry is picked twice.

1. Take any distribution ν. Draw m points from it and write them down. The list is a finite set, so it lies on a member of the class.
2. Now draw n times from the list, uniformly and with replacement. This is sampling from a distribution that sits on the list, and so on a member of the class. The test must reject it with probability at most α.
3. If the n picks are n different entries, they are n independent draws from ν. The picks are all different with probability at least ((m + 1 − n)/m)^n, which for m ≥ n is at least 1 − n²/m.
4. So there is a list such that picks from it land in W with at least ((m + 1 − n)/m)^n times the probability that draws from ν do (`exists_empirical_iid_ge`). Picks from a list land in W with probability at most α, so draws from ν land in W with probability at most α divided by that factor. The list can be as long as we like, so the factor is as close to 1 as we like (`reject_le_of_empirical`).

Step 4 uses an average. Averaged over lists drawn from ν, the probability that picks from the list land in W is at least the factor times the probability under ν, by step 3. Some list does at least as well as the average.

The argument uses only that every finite set lies on a member of the class (`no_refutation_of_forall_finite_subset`). For a class without that property, such as a bounded class, it does not apply, and a bounded version can be refuted, as shown below.

This says something about practice. Take a procedure that reads a sample and reports that the data do not lie on a manifold, because a dimension estimate comes out too high or a fit fails. It is a test of this kind, if it uses no random numbers of its own and the set of samples on which it reports is measurable. Suppose it makes that report with probability p for some distribution. Then for any number below p there is a distribution on a smooth curve for which it makes the report with a probability above that number. So its reports can be trusted only on the assumption that the data are not of that winding kind, and the usual such assumption is a bound. The published tests state one: [RDC25] build "hypothesis tests for manifolds and fiber bundles with a specified embedded reach".

The other direction fails too, for a simpler reason.

**Theorem** (`no_confirmation_exact`). Let A be any set of samples of size n in ℝ^D, D ≥ 1, and suppose n independent draws from some distribution μ land in A with probability at least 1 − α. Then for every α′ > α there is a distribution ν that sits on no set of volume zero, such that n independent draws from ν land in A with probability at least 1 − α′.

Read A as the samples on which a test answers that the data lie on a manifold. If the test says so with probability 1 − α for some distribution that does lie on one, it says so with nearly the same probability for a distribution that sits on no set of volume zero, and so on no submanifold of lower dimension whose charts have a continuous derivative.

The construction mixes in a little of something spread out. Let ν draw from μ with probability 1 − η and from the uniform distribution on a ball with probability η. The uniform part gives no mass to a set of volume zero, so at least η of the mass of ν lies outside any such set. But n draws from ν contain no draw from the uniform part with probability (1 − η)^n, and then they are n draws from μ (`iid_real_ge`). Taking η small against 1/n makes (1 − η)^n as close to 1 as we like.

That completes the first two rows of Table 1. For a distribution in ℝ^D with D ≥ 2, the reading *on a manifold, nothing bounded* is false whenever there is a density and true whenever the values are finitely many. A sample shows none of this. A test with a measurable rejection set that rarely rejects when the reading is true rarely rejects any distribution. That includes a Gaussian, for which the reading is false, so a sample cannot tell a Gaussian from data on a winding curve. And no test confirms the reading, at any sample size.

### A bound gives the hypothesis content

Put a bound on the class and the statements of the first two rows stop being true. Some samples and some distributions now fail the hypothesis, and we can say which. The class is `coveredSets N r`, the sets that N closed balls of radius r cover, and the theorems are in `Bounded.lean` and `Spread.lean`.

For a sample, the key insight is that one ball cannot be near two points that are far from each other.

**Theorem** (`card_le_of_coveredBy`). Let M be covered by N balls of radius r, with r ≥ 0 and ε ≥ 0. Take any finite set of points that are each within ε of M and pairwise more than 2(r + ε) apart. Then the set has at most N points.

The reason is a count. A point within ε of M is within r + ε of the centre of one of the N balls. Two points within r + ε of the same centre are within 2(r + ε) of each other. So points that are pairwise farther apart than that use different centres, and there are only N centres.

A sample that contains N + 1 points pairwise more than 2(r + ε) apart is therefore not within ε of any member of the class. In the other direction, a set of at most N points is covered by N balls of any radius r ≥ 0, one ball on each point (`coveredBy_of_card_le`). So a sample of N points or fewer lies on a member of the class, however the points are placed. For a sample, the bounded hypothesis is true of some samples and false of others. With more than N points, where the points lie decides which.

The same count says what the manifolds of the first two rows have to be like. A manifold through N + 1 points that are pairwise more than 2r apart is not covered by N balls of radius r. So a sample with that many such points lies on a compact manifold of each dimension below D, and on none that N balls of radius r cover.

For a distribution, N balls hold N times what one ball holds.

**Theorem** (`measure_cthickening_le_of_ball_le`). Let M be covered by N balls of radius r. If no ball of radius r + ε holds more than b of the mass of μ, then the points within ε of M have mass at most N·b.

So what matters about a distribution is how much mass it can put in one ball. A distribution whose density is at most c puts at most c times the ball's volume there. A ball of radius ρ in ℝ^D has volume ω·ρ^D, where ω is the volume of the unit ball.

**Theorem** (`measure_cthickening_le_of_density'`, `not_hypothesis_of_density`). Let the density of μ be at most c, and let M be covered by N balls of radius r. Then the points within ε of M have mass at most N·c·ω·(r + ε)^D. If N·c·ω·(r + ε)^D + δ < 1, the hypothesis for `coveredSets N r` fails for μ at (ε, δ).

The bound has the power D in it. Halving r + ε divides the mass that N balls can hold by 2^D. In high dimension a distribution that is spread out puts almost nothing in a ball smaller than its own scale, and a bounded class cannot gather it.

Two worked cases show the size of the effect. For the uniform distribution on a ball of radius R, a set covered by N balls of radius r has within ε of it at most N·((r + ε)/R)^D of the mass (`uniformBall_cthickening_le`). So a member with half the mass within ε of it needs N ≥ ½·(R/(r + ε))^D balls. For the standard Gaussian in dimension D = 2k, a set covered by N balls of radius r has within ε of it mass at most N·(r + ε)^(2k)/(2^k·k!) (`stdGaussian_cthickening_le_even`). Take D = 16, so k = 8. The denominator is 2^8·8! = 10,321,920.

**Theorem** (`stdGaussian_sixteen`, and `stdGaussian_sixteen_not_hypothesis` in `Examples.lean`). In 16 dimensions, a set covered by a million balls of radius r has at most a tenth of the mass of the standard Gaussian within ε of it, whenever r + ε ≤ 1. So the hypothesis for `coveredSets 1000000 r` fails for the standard Gaussian at (ε, 4/5). Even if four fifths of the mass were allowed to stray, no member would be near the rest.

This is the counterpart of the theorem that every distribution is near a curve. There, the same Gaussian was within any ε of a curve, up to any stray mass. The theorem just stated says what the stretch of curve that does this cannot be. If a stretch of such a curve has all but four fifths of the mass within ε, that stretch is not covered by a million balls of any radius r with r + ε ≤ 1.

### A test on a sample, and how many samples it needs

A bounded version of the hypothesis is false for some distributions. Can a sample show it? The difficulty is that the class is infinite. With K candidate sets one could check them one at a time, but there are uncountably many ways to place N balls. The key insight is that the sample itself names the candidates. If any N balls cover the sample, then N balls centred at sample points and twice as wide cover it too, and there are only finitely many of those. The theorems of this section are in `Testing.lean` and `Tolerant.lean`, and the worked numbers in `Examples.lean`.

A test is asked to separate two cases.

- **The hypothesis holds.** Some member of `coveredSets N r` has all but δ of the mass of μ within ε of it.
- **The hypothesis fails by a margin.** Every member leaves at least η of the mass of μ farther than r + 2ε away, with η > δ.

Between the two cases there is a gap, in the distance and in the stray mass. A test is asked for nothing in the gap. Both cases can be put in terms of balls alone. Write ρ = r + ε. The first says that some N balls of radius ρ hold all but δ of the mass (`hypothesis_coveredSets_iff`). The second implies that no N balls of radius 2ρ hold more than 1 − η of it (`FarFromAll.measureReal_iUnion_closedBall_le`), and that is the form the tests use.

**With no stray mass: the covering test.** Take δ = 0 first, so that the hypothesis asks for all of the mass. The test accepts the sample when N closed balls of radius r + ε cover it (`coverAccept N (r + ε) n`).

It never rejects a distribution for which the hypothesis holds. If the hypothesis for `coveredSets N r` holds for μ at (ε, 0), the covering test accepts a sample of any size with probability 1 (`covering_test_accepts`). So when this test rejects, the hypothesis at (ε, 0) is refuted, outside an event of probability zero.

It rejects, with high probability, a distribution that fails by a margin.

**Theorem** (`covering_test_rejects`). Let n ≥ 1, and let μ fail by a margin η at distance r + 2ε. Then the covering test accepts n independent draws from μ with probability at most n^N·(1 − η)^(n − N).

The proof has four steps.

1. If N balls of radius ρ cover the sample, then N balls of radius 2ρ centred at sample points cover it (`exists_sample_centres`). Move the centre of each ball to a sample point inside that ball. Every point the ball covered is within 2ρ of the new centre.
2. So when the test accepts, there is a choice of N of the n sample points such that all the other points are within 2ρ of the chosen ones. There are at most n^N ways to choose.
3. Fix one way. The other n − N points are independent of the N chosen ones. Once the chosen points are known, the region within 2ρ of them is a fixed set. It is the region within r + 2ε of the N balls of radius r around the chosen points, and those balls form a member of the class. Since μ fails by the margin η at distance r + 2ε, the region has mass at most 1 − η. All n − N other points land in it with probability at most (1 − η)^(n − N) (`iid_near_selected_le`).
4. Add up over the n^N ways (`iid_coverAccept_le`).

Step 1 is where the distance r + 2ε comes from. This is a sample compression argument. [FW95] showed that "the existence of a sample compression scheme of fixed-size for a class C is sufficient to ensure that the class C is pac-learnable". When a few sample points determine the candidate, the rest of the sample tests it. Our bound is proved directly in Lean and uses no theorem from that paper.

**Theorem** (`covering_test_rejects_of_sample_size`). Let 0 < η ≤ 1 and β > 0, and let μ fail by a margin η at distance r + 2ε. If n ≥ 1, n ≥ N and

n − N ≥ (N·ln n + ln(1/β)) / η,

then the covering test accepts n independent draws from μ with probability at most β.

The dimension D of the space does not appear. The cost is set by the number of balls N, the margin η and the error β, and it grows like N·ln n/η.

**Worked numbers** (`covering_test_example`). Take N = 100 balls and η = β = 1/20. Then n = 20,000 is enough. The left side is 19,900, and the right side is (100·ln 20,000 + ln 20)·20, about 19,867. So with 20,000 samples the covering test accepts with probability at most 1/20 any distribution that leaves a twentieth of its mass farther than r + 2ε from every set covered by 100 balls of radius r.

**With stray mass: the tolerant test.** Now let the hypothesis allow a stray mass δ > 0, the reading in which most of the mass is near a manifold. The covering test is then the wrong test. A distribution can spread its stray mass so thinly that no N balls catch much of it. A large sample then holds about δ·n such points, more than the balls can absorb, and the covering test rejects. For N ≥ 1 and 0 ≤ δ ≤ 1 there is a distribution that satisfies the hypothesis at (ε, δ) and that the covering test accepts with probability at most n^N·(1 − δ/2)^(n − N), for every n ≥ 1 (`exists_hypothesis_coverAccept_le`). So the test has to let some of the sample stray.

The tolerant test accepts the sample when N closed balls of radius r + ε cover all of it but at most k points (`tolerantAccept N (r + ε) k n`). This test can err in both directions. It may reject a distribution that satisfies the hypothesis, when more than k points happen to stray. It may accept one that fails, when fewer than k points happen to fall outside. Both come down to how far a count of sample points can be from what is expected, and Hoeffding's inequality bounds that: the number of n independent draws that land in a measurable set of mass p is n·p + t or more with probability at most exp(−2t²/n) (`pi_count_ge_le`).

**Theorem** (`tolerant_test_accepts`, `tolerant_test_rejects`). If the hypothesis for `coveredSets N r` holds for μ at (ε, δ) and k ≥ n·δ, the tolerant test rejects n independent draws from μ with probability at most exp(−2(k − n·δ)²/n). If N < n, μ fails by a margin η at distance r + 2ε and k ≤ (n − N)·η, it accepts them with probability at most n^N·exp(−2((n − N)·η − k)² / (n − N)).

The second part follows the four steps above, with the points outside the balls left outside (`exists_sample_centres_tolerant`, `iid_tolerant_selected_le`).

To get a number of samples, choose k between the two expected counts, and let a ≥ 0 be the room on each side, as a fraction of the sample: n·(δ + a) ≤ k and k + n·a ≤ (n − N)·η.

**Theorem** (`tolerant_test_accepts_of_sample_size`, `tolerant_test_rejects_of_sample_size`). Let n ≥ 1, δ ≥ 0, η ≥ 0 and β > 0, and let k and a be as above. If 2a²n ≥ ln(1/β), the tolerant test rejects with probability at most β every distribution for which the hypothesis holds at (ε, δ). If N < n and 2a²n ≥ N·ln n + ln(1/β), it accepts with probability at most β every distribution that fails by the margin η at distance r + 2ε.

Adding the two conditions on k gives 2a ≤ η − δ − N·η/n, so a is at most half of η − δ. So the number of samples grows like N·ln n divided by the square of η − δ. With no stray mass the cost was of order N·ln n/η. The square is the price of counting. To tell a stray fraction η from a stray fraction δ, the test has to estimate a fraction to within their difference, where the covering test only had to see one stray point.

**Worked numbers** (`tolerant_test_example`). Take N = 100 balls, a stray mass δ = 1/20 allowed, a margin η = 1/4 and β = 1/20. Then n = 70,000 samples with k = 10,500, which is 15% of the sample, are enough for both errors. Here a = 9/100, and 2a²n = 1,134 is at least 100·ln 70,000 + ln 20, which is about 1,119.

Three things the tests do not give. They are not algorithms. Deciding whether N balls of radius ρ cover a sample, or all of it but k points, is a search over where to put the balls, and we say nothing about its cost. An acceptance says little. What is proved is that had the distribution failed by the margin η at distance r + 2ε, the test would have accepted with probability at most β. The distribution may still fail the hypothesis by less than the margin, or at a distance between ε and r + 2ε. The gap in distance includes the ball radius r. To shrink it one has to shrink r, and for a class of manifolds a smaller r means more balls and so more samples.

### What no test can do

Can the margin be removed, so that a test rejects every distribution that fails the hypothesis at all? It cannot. The key insight is the one behind the theorem that no test confirms the exact reading: a small fraction of stray mass is invisible in a sample that happens to contain none of it. In this section the space is ℝ^D with D ≥ 1, and r ≥ 0 and ε ≥ 0. The theorems are in `Testing.lean`, `Tolerant.lean`, `SecondMoment.lean`, `ClassSize.lean`, `Collision.lean` and `Confined.lean`.

**With no stray mass allowed.** For any probability distribution μ and 0 ≤ η ≤ 1 there is a distribution ν that gives every set at least 1 − η times the mass μ gives it, and that fails by a margin η/2 at distance ε (`exists_alternative`). It draws from μ with probability 1 − η and otherwise from the uniform distribution on a ball so large that N balls of radius r + ε hold at most half of its mass. A sample of size n from ν contains only draws from μ with probability (1 − η)^n (`iid_real_ge`).

**Theorem** (`no_confirmation`). Let 0 < η < 1, α < 1 and β > 0. Suppose a test on samples of size n accepts some distribution μ with probability at least 1 − α, and accepts with probability at most β every distribution that fails by a margin η/2 at distance ε. Then n ≥ ((1 − η)/η)·ln((1 − α)/β).

The test accepts ν with probability at least (1 − α)(1 − η)^n, and it must accept ν with probability at most β. Solving for n gives the bound. The theorem holds for every test: the set of samples on which it accepts is any set. It also holds for every μ, so a test cannot buy a smaller sample by being right about one favourable distribution only. With α = β = 1/20 and a margin of a twentieth, which is η = 1/10, the bound is 9·ln 19, so n ≥ 27, for any number of balls (`no_confirmation_example`).

**With stray mass allowed.** Now the test is asked to accept every distribution with stray mass at most δ, and to reject those whose stray mass is at least δ + g for every member. The number g is the margin beyond what is allowed.

**Theorem** (`no_confirmation_stray`, `no_confirmation_stray_covered`). Let N ≥ 1, δ ≥ 0, g > 0 and δ + 2g < 1, and let α < 1 and β > 0. Let ε₀ be any distance and ε₁ ≥ 0. Suppose a test on samples of size n accepts with probability at least 1 − α every distribution for which the hypothesis for `coveredSets N r` holds at (ε₀, δ), and accepts with probability at most β every distribution that fails by the margin δ + g at distance ε₁. Then n ≥ ((1 − δ − 2g)/(2g))·ln((1 − α)/β).

The two distances are not tied to each other, so a wide gap in the distance does not help. The proof builds two distributions. The first puts mass 1 − δ on one point and spreads δ uniformly over a ball so large that N balls hold little of it. The second moves a further fraction of order g of the mass into the large ball. When α + β < 1, the bound grows without limit as g goes to zero. So no test confirms a bounded version of the hypothesis exactly, whatever stray mass it allows.

**With stray mass allowed, the cost is the square of the closeness.** The bound just given grows like 1/g, and the tolerant test uses a number of samples that grows like 1/g². When stray mass is allowed the square is the right order. The argument above lets the test off too lightly: it counts only the samples in which no draw at all comes from the moved mass. The key insight is that the two distributions differ only in how often a draw is stray, a fraction δ of the time or a fraction δ + 2g, so a sample can tell them apart only by counting its stray draws. That count varies from one sample to the next by about the square root of n·δ. The two cases differ in it by 2g·n. The difference shows through the variation only when n is of order δ/g².

**Theorem** (`no_confirmation_stray_sq`, `no_confirmation_stray_sq_covered`). In the setting of the last theorem,

n ≥ ((δ + 2g)(1 − δ − 2g) / (4g²))·ln((1 − α)²/β).

The bound says something only when β < (1 − α)², so that the logarithm is positive.

The proof has three steps.

1. Write μ₀ for the first distribution of the last proof and ν for the second. Take any measurable function f of one draw with values between 0 and 1. The square of its mean under μ₀ is at most c times the mean of f² under ν, with c = 1 + 4g²/((δ + 2g)(1 − δ − 2g)) (`sqDominated_mix`). This is the Cauchy–Schwarz inequality applied to the two weights.
2. The same holds for a function of n draws, with c^n in place of c (`SqDominated.iid`). The proof takes the draws one at a time.
3. Let f be 1 on the samples the test accepts and 0 on the others. Step 2 gives (1 − α)² ≤ c^n·β (`sample_size_ge_of_sqDominated`). Taking logarithms and using ln c ≤ c − 1 gives the bound. Step 2 needs f to be measurable. When the set of accepted samples is not, it lies in a measurable set that has the same probability under μ₀ and under ν, and the argument is run for that set.

**Worked numbers.** Take α = β = 1/20 and δ = 1/20. To tell a stray mass of 1/20 from one of 11/200, which is g = 1/200, the first bound gives n ≥ 277 for any test (`no_confirmation_stray_example`) and the second gives n ≥ 1,632 (`no_confirmation_stray_sq_example`). We call this the close job. For the job of the tolerant test above, a stray mass of 1/20 against a margin of 1/4, the first bound is n ≥ 5 (`no_confirmation_stray_example_wide`).

**For data confined to a ball.** One condition is hidden in the words *every distribution*. The distributions these proofs build spread part of their mass over a very large ball, of radius (2N + 1)(r + ε) + 1 in the first theorem and N(r + ε₁)/g + 1 in the other two. A test that is promised data in a bounded region never meets them, and the three theorems say nothing about it. Two further sets of theorems fill part of that gap. First, the same three bounds hold for a test that is promised only data in a ball of radius R, when the class is small beside the ball: N·((r + ε)/R)^D is at most 1/2 for the first bound, and at most g for the other two with ε₁ in place of ε (`no_confirmation_ball`, `no_confirmation_stray_ball`, `no_confirmation_stray_sq_ball`). In the unit ball of a space of 16 or more dimensions, with a hundred balls and r + ε ≤ 1/2, the floors of 27 and of 1,632 samples hold (`no_confirmation_ball_example`, `no_confirmation_stray_sq_ball_example`). The condition of the last two ties the class to the margin. For a fixed class and ball they are proved only for margins down to a fixed number, so they do not show that the cost grows without limit as the margin shrinks. Second, for the class of all sets covered by N balls, a construction with finitely many points does show it. When the ball holds 2N points that are pairwise more than 2(r + ε₁) apart, and δ + g ≤ 1/2, every such test needs n ≥ ((1 − δ − g)/g)·ln((1 − α)/β) and n ≥ ((δ + g)(1 − δ − g)/g²)·ln((1 − α)²/β) (`no_confirmation_stray_separated`). In the unit ball of a space of 100 or more dimensions whose distance comes from an inner product, with a hundred balls and r + ε₁ ≤ 1/2, that is 6,015 samples for telling a stray mass of 1/20 from one of 11/200 (`no_confirmation_stray_orthonormal_example`). A test that is promised nothing is right in particular about the distributions on a wide ball. So for the class of all sets covered by N balls these two floors hold for it as well, in a space of dimension at least one (`no_confirmation_stray_whole_space`). When N balls of radius r cover the region, no bound can hold for the covered class, because every distribution there satisfies the hypothesis (`hypothesis_coveredSets_of_onSet`). Between these cases we prove nothing. These theorems were proved in answer to reviews, and *Attempts to break it* states them in full.

**The size of the class.** None of the bounds above involves the number of balls N. One more does, and its proof is the argument that no test refutes the exact reading, with a list of N points in place of a long list.

**Theorem** (`reject_le_of_covered`, `sq_ge_of_covered`). Let N ≥ 1, and let W be a measurable set of samples of size n, the samples on which a test rejects. Suppose the test rejects with probability at most α every distribution that sits on a set covered by N balls of radius r. If n ≤ N, then for every distribution ν the probability p that it rejects n draws from ν satisfies (1 − n²/N)·p ≤ α. And if the test rejects some distribution with probability at least 1 − β, then n² ≥ (1 − α − β)·N.

Draw N points from ν and write them down. One ball on each point covers the list, so picks from the list are data for which the hypothesis holds. But n picks from a list of N entries are all different with probability at least 1 − n²/N, and then they are n draws from ν. With α = β = 1/20 the bound is n² ≥ 0.9·N, which is at least 10 samples for N = 100 and at least 95 for N = 10,000 (`sq_ge_of_covered_example`). This bound is for the covered class itself. The proof uses that any N points lie on a member, and that is false for a class of manifolds of bounded volume and reach.

The theorem asks two things of a test, that it rarely reject a distribution on a set of the class and that it reject some one distribution. For those two the square root of N is the right order, because a test that looks only for two nearby sample points does both with about that many samples.

**Theorem** (`collision_test_of_sample_size`, in `Collision.lean`). Let the space have dimension at least one. Let N ≥ 1, r ≥ 0, α > 0 and β > 0. Take the test that rejects a sample of size n when no two of its points are within 2r of each other. If n(n − 1) ≥ 2N·ln(1/α), then the test rejects with probability at most α every distribution that has all of its mass on a set covered by N balls of radius r, and it rejects some distribution with probability at least 1 − β.

Two points of the same ball are within 2r of each other, so a sample on which the test rejects has its n points in n different balls. Give each point to the first ball that holds it. This cuts the balls into N cells whose masses add up to at most 1. The chance that n draws land in n different cells is n! times the sum, over the sets of n cells, of the product of their masses. That sum is largest when the masses are equal (`esymm_le_choose_mul_pow`), and then the chance is N(N − 1)⋯(N − n + 1)/Nⁿ, which is at most exp(−n(n − 1)/(2N)) (`iid_collisionReject_le`, `descFactorial_div_pow_le_exp`). The inequality between such a sum and the mean is classical and goes by the name of Maclaurin. We did not find it in Mathlib, so the file proves it, by induction on the number of terms. We opened no source for it and cite none. For the distribution that the test rejects, take K points on a line that are more than 2r from one another. A sample of n picks from them is rejected unless the same point is picked twice, so it is rejected with probability at least 1 − n²/K (`iid_empirical_collisionReject_ge`), and K can be as large as we like.

The set of samples on which this test rejects is measurable when the space has finite dimension (`measurableSet_collisionReject_of_finiteDimensional`), so the theorem on the size of the class applies to it. With both errors at 1/20 the test meets the two conditions with 25 samples for 100 balls and with 246 for 10,000 (`collision_test_example`, `collision_test_example_large`), where the floors are 10 and 95.

The two conditions ask less than the jobs of Table 2 below. In those a test must reject every distribution that fails by a margin, and this test looks only for two nearby points. We prove nothing about it for those jobs. So the result does not close the gap between the floors and what our tests use. It says that an argument that uses only those two conditions cannot raise the floor from the size of the class by more than a constant factor, which depends on the error rates.

**Table 2.** What our tests use and what any test needs, with N = 100 and both errors 1/20.

| The job | Our test uses | Floor from the margin, for any class inside the covered class | Floor from the margin, for the covered class itself | Floor from the size of the class |
| --- | --- | --- | --- | --- |
| No stray mass, margin 1/20 | 20,000 samples | 27 | 56 | 10 |
| Stray mass 1/20, margin 1/4 | 70,000 samples | 5 | 14 | 10 |
| Stray mass 1/20, margin 11/200 (the close job) | 200,000,000 samples | 1,632 | 6,015 | 10 |

The third row's test is the tolerant test on 200,000,000 samples, of which 10,500,000 may stray (`tolerant_test_example_close`). The third column holds for every class whose members are covered by the hundred balls, a manifold class included. The fourth is proved for the class of all sets covered by the balls, in a space of dimension at least one, and does not pass to a class inside it (`no_confirmation_whole_space_example`, `no_confirmation_stray_whole_space_example_wide`, `no_confirmation_stray_whole_space_example`). The last column is `sq_ge_of_covered`. It applies to the rows with stray mass too, because a test that accepts the distributions satisfying the hypothesis at (ε, δ) accepts every distribution that sits on a member (`Hypothesis.mono`). It asks for a measurable set of rejected samples.

The two sides are far apart, and we do not know where the truth lies. Three things can be said.

The floors grow like the square root of N at most, and what our tests use grows like N·ln n. Part of that gap is real for our tests. With N points or fewer the covering test accepts every sample (`coverAccept_eq_univ_of_le`), because one ball can be put on each point. So it needs more than N samples to reject anything. And the floor from the size of the class cannot be raised by its own argument, as the test that looks for two nearby points shows. Whether some test does the jobs of Table 2 with a number of samples between the square root of N and N, our theorems do not say. The second standing prediction is a forecast about that.

With no stray mass, the two sides agree in how they depend on the margin. About 1/η samples are needed, and about N·ln n/η are enough.

With stray mass, they agree in that too, since the floor and the tolerant test both grow like one over the square of η − δ. What separates them is a factor of order N·ln n/δ. In the third row that factor is the distance from a few thousand to 200 million. We expect, and have not proved, that much of the 1/δ comes from our use of Hoeffding's inequality, which ignores that the count of stray points varies by only about the square root of n·δ. A bound that uses that variance should bring the cost of the tolerant test to about η·N·ln n/g², and the gap to a factor of order N·ln n.

For a neighbouring problem the published answer is that the size of the class must enter, at a constant error. [NM10] study "the question of fitting a manifold with a nearly optimal least squared error", given bounds on its dimension, volume and curvature. They report: "For constant error, we prove a matching minimax lower bound on the sample complexity that shows that this dependence on intrinsic dimension, volume ... and curvature is unavoidable." That result is about fitting, where ours are about testing. We do not re-prove it or carry it over to our setting.

### From sets covered by balls to manifolds

Sets covered by balls are a stand-in for manifolds of bounded size and bending. By the corollary of [FMN16], which we cite and do not re-prove in Lean, G(d, V, τ) is contained in `coveredSets N r` for r ≤ τ and any whole number N ≥ C·V·(1/τ^d + 1/r^d). The statements of this section rest on it, with one exception that is named where it comes. The containment carries results in one direction only.

**What carries over is failure.** The hypothesis gets easier when the class grows, so a distribution that fails it for `coveredSets N r` fails it for G(d, V, τ). The count for samples and the mass bound are statements about every member of the larger class, so they hold for every manifold in the smaller one. For instance, the uniform distribution on the unit ball has at most N·(r + ε)^D of its mass within ε of any manifold of G(d, V, τ). The number N does not depend on the surrounding dimension D. A rejection by either test counts against the manifold version too. And the lower bounds from the margin apply to any test of a class of manifolds contained in `coveredSets N r`, since such a test has to reject the distributions that our proofs construct (`no_confirmation_of_subset`, `no_confirmation_stray`, `no_confirmation_stray_sq`, the last two for a class with a non-empty member). Those are bounds for a test whose guarantees cover distributions on all of ℝ^D. For the class G(d, V, τ) this step is the exception, and it does not need the corollary. The manifolds of that class lie in the unit ball by its definition, so one ball of radius 1 covers each of them, and the three bounds hold whatever the number of balls and the radius. So the floors of 27, 5 and 1,632 samples in Table 2 hold for a test of that class that is promised nothing about the data. A test of that class that is promised data in the unit ball is another matter, and there the corollary is needed. For such a test the bounds hold when C·V·(1/τ^d + 1/r^d)·(r + ε)^D is at most 1/2 for the first, and at most g for the other two with ε₁ in place of ε (`no_confirmation_ball`, `no_confirmation_stray_ball`, `no_confirmation_stray_sq_ball`). Taking r equal to ε, with ε ≤ τ, the left side is at most 2^(D + 1)·C·V·ε^(D − d), an elementary estimate that is not in Lean. So for manifolds of dimension below D the first bound holds once the distance ε is small enough, and the other two hold for margins down to that same quantity. How small depends on C, which has no stated value. The construction with finitely many points does not apply to a manifold class, because it needs a member of the class that holds N of the points.

**What does not carry over is success.** A distribution can satisfy the hypothesis for a covered class that contains the manifold class and sit on no manifold of lower dimension. The uniform distribution on a ball of radius R > 0 satisfies the hypothesis for `coveredSets 1 R` at (0, 0), since the ball covers itself, and it sits on no submanifold of dimension below D whose charts have a continuous derivative (`uniformBall_covered_not_submanifold` in `Examples.lean`). With R ≥ 1 the one ball also covers every manifold of G(d, V, τ), which lies in the unit ball.

So for manifolds the tests have a third gap, between the class and its cover. Their power is against distributions that fail by a margin for the covered class. A distribution that is far from every manifold of the class and near some set covered by N balls is not caught. The test of [FMN16] has a gap of the same kind, between the bounds on volume and reach in its two cases.

Three more points.

- The dimension d of the manifold enters only through N: through the factor 1/r^d, with r ≤ τ < 1, and through the constant C, which depends on d in a way [FMN16] does not state. The factor 1/r^d is the exponential cost in the intrinsic dimension that the published bounds have. [NM10] report a number of samples that depends "exponentially on the intrinsic dimension".
- A union of two covered sets is covered by the balls of both, and the counts add (`CoveredBy.union`). So a union of manifolds, the form the hypothesis takes in [Brown23], is inside the same class with a larger N once it has finitely many pieces and each piece has a bound.
- The class-size floor does not carry over, as said above.

**Beside the published tests.** [FMN16] treats the manifold class G(d, V, τ) itself, with nearness measured by the mean squared distance L(M, P). Its algorithm "determines which of the following two is true (at least one must be)". In the first case some manifold in the class with volume CV and reach τ/C has L at most Cε. In the second, no manifold in the class with volume V/C and reach Cτ has L at most ε/C. Here C is a constant that depends on d. The two cases leave a gap, in the bounds on the class and in the error, and both can hold at once. The number of samples is (N_p·ln⁴(N_p/ε) + ln(1/δ))/ε², with N_p = V·(1/τ^d + 1/(ε^(d/2)·τ^(d/2))). In this formula ε and δ are that paper's symbols and not ours: ε bounds a mean squared distance, and δ is the allowed probability of a wrong answer. These formulas were read from the page of the paper, as the source ledger records. The outline is that of our tests: a count of covering pieces times logarithms, plus the logarithm of one over the error, divided by a power of the accuracy. The surrounding dimension is absent there too. The paper's stated aim is a sample complexity that depends on the intrinsic dimension, volume and reach "but not the “ambient” dimension".

[TACI26] does the same for a class of algebraic manifolds "of prescribed dimension, bounded degree, and bounded condition number", and its procedure "either certifies the nonexistence of such a manifold, up to a controlled relaxation of the approximation threshold, or returns a candidate". [RDC25] build a test that is run on real data, the token embeddings of language models. It assumes a reach, and its authors read it one way only: "Failing to reject the null is uninformative".

Each of these tests bounds its class. The first two leave a gap between the cases they separate, and the third is read in one direction only. Our theorems suggest a reason for each. They do not prove one, since the gap of [FMN16] is in a mean squared distance and in the bounds on its class, and our theorems treat neither. Without a bound, a test that rarely rejects when the hypothesis is true rarely rejects anything. Without a gap in the stray mass, no finite sample is enough for a class of the kind we treat, when the two error probabilities add up to less than one.

Compared with [FMN16], our tests are weaker in two respects and simpler in two. Their class is sets covered by balls, so when one accepts, a manifold need not be near. And they are not algorithms, where [FMN16] gives one. They are simpler because every constant is written out and because the guarantees are checked in Lean.

## Predictions registered in advance

`records/predictions.md` holds an expected answer in three parts and seventeen predictions. It was committed in `8246ada` at 01:18 UTC on 7 December 2026, when the repository held a README and nothing else. The first Lean file was committed in `6b50087` at 01:57, and the ledger of sources in `9a7d369` at 03:08. So the commits show each forecast before the proof or the ledger entry it concerns. They do not show when a source was first opened. The predictions file says that no paper on the manifold hypothesis had been opened in the session before it was written, and that is the researcher model's own statement. The file gives its own time of writing as 01:20, two minutes after its commit. That time was an estimate typed by the researcher model, and the commit is the record.

The forecasts about mathematics were made by the same model that then wrote the proofs. They show that no statement was weakened after its proof was tried. They are weaker evidence than a forecast about data.

| Forecast | Threshold | Outcome |
| --- | --- | --- |
| A1 to A10: ten mathematical statements, each said to be provable in Lean as stated | Proved with no change of statement | All ten held. A1 came out stronger, since the curve is real-analytic. A4 is proved for any stretch of a curve, which includes the statement forecast. A9 was flagged as the most likely to need a change and needed none. |
| B1: the main result of [FMN16] is "a choice between two cases that do not meet" | The source's own words | Held on one reading and missed on another. The two cases leave a gap between them. They can also both hold, since the source says "at least one must be" true. |
| B2: its class is bounded and its sample size is free of the surrounding dimension | The source's own words | Held. |
| B3: its sample size grows at least exponentially in the manifold's dimension d | A term such as volume over reach to the power d | Held, with two cautions given in the plan: comparing across d at a fixed volume is loose, and the paper's constants depend on d in a way it does not state. |
| B4: [Brown23] estimates dimension and gives no test with a guarantee | The source's own words | Held. |
| B5: no published test with a finite-sample guarantee for a class with nothing bounded | One such test would be a miss | Held in the sources we opened, after a few searches. This is not an exhaustive search. |
| C1: the reviewer will mark as wrong a sentence that claims more than its theorem | At least one round | Held in the first review of the plan. |
| C2: every chunk passes within three review rounds | Every chunk | Held for the plan, all nine chunks and the assembled write-up. The plan and chunks 08 and 09 passed in their second round and the other chunks in their first. The assembled write-up passed in its first round. |

The expected answer fared as follows.

1. *With nothing bounded the hypothesis holds for every finite sample and for every probability distribution.* Held, for the reading *near* with ε > 0 and δ > 0.
2. *Read exactly, it is false for every distribution that has a density.* Held.
3. *With a bound and a tolerance, a sample can refute it and can support it only up to* "a leftover fraction of the mass that shrinks about like one over the sample size". Held when no mass may stray, up to a factor N·ln n. Missed when mass may stray: the leftover fraction then shrinks no faster than about one over the square root of the sample size (`no_confirmation_stray_sq`, when β < (1 − α)²).

Not foreseen at all: that the exact reading cannot be tested (claim 1), that noise and rounding decide it, that the first two rows hold for compact manifolds of any dimension from 1 to D − 1, the test that lets part of the sample stray, the example that does not carry over to manifolds, the floor that grows with the number of balls, the test that shows that floor is of the right order for its two conditions, and the bounds for data confined to a ball.

## Attempts to break it

No person outside the loop has tested any claim in this write-up. Every attempt below was made inside it. Lean checked the proofs. A reviewer model, started fresh each round, read the prose against the theorems. A researcher model wrote both the proofs and the prose. A reader should weigh what follows with that in mind.

The attempts are grouped by the way the main claim could be wrong.

### A proof could be wrong

Every theorem named in this write-up is stated and proved in Lean 4 with Mathlib [Mathlib20], under `lean/`. The build fails if a proof is unfinished. A separate file, `lean/Audit.lean`, fails the build if any declaration of the project depends on an axiom beyond the three that Lean's standard library uses. At the time of writing it checks 333 declarations. The build was run and logged for every review round, and each log is saved beside its review under `reviews/`. Most reviews report that the reviewer also ran the build itself.

This rules out a gap in a proof. It does not rule out a theorem that says something other than the sentence citing it.

### A sentence could say more than its theorem

Lean cannot check this, and it is where the write-up did go wrong. The reviewer was asked to open each cited theorem and compare it with the sentence that cites it. The write-up was drafted as a plan and nine chunks, kept under `chunks/`, and each was reviewed on its own. The points that changed a claim are these, each with the chunk and the round that raised it.

- The plan claimed the two results about tests for the reading with stray mass. They were proved only with no stray mass, and the covering test fails when stray mass is allowed (plan, round 1). We answered with a second test and a second lower bound, both proved, in place of a narrower sentence (commit `9815a6f`).
- The plan said one step could not be stated in Lean. It could (plan, round 1). The step is now a theorem: a submanifold given by charts is, near each point, a differentiable image of a piece of a lower-dimensional space (`IsSubmanifold.locallyLowerDim`).
- For manifolds, the margin of the tests is measured against the stand-in class and not against the manifold class (plan, round 2). A distribution that is far from every manifold of the class and near some set covered by the balls is not caught. This is the third gap, between the manifold class and its cover.
- The plan said the covering test rejects distributions that satisfy the hypothesis with stray mass. It rejects some of them (plan, round 2). That is now a theorem (`exists_hypothesis_coverAccept_le`).
- Chunk 01 said that whatever holds for the class of curves holds for any larger class. Only the statement that the hypothesis holds passes upward (chunk 01, round 1).
- Chunk 01 described the second error of a test without the condition on the first. A test that rejects everything never accepts wrongly (chunk 01, round 1).
- Chunk 02 said that no curve passes through every point of the space. That holds for the curves of our class when D ≥ 2, and a continuous curve with no such condition can fill the space (chunk 02, round 1).
- Chunk 03 said its noise was the model of [GPVW12]. That paper's noise is perpendicular to the manifold and depends on the clean point, which our theorem does not cover (chunk 03, round 1).
- Chunk 03 left out, in three sentences, a condition its theorems need: that the charts of a submanifold have a continuous derivative, and that the noise is independent of the data (chunk 03, round 1).
- Chunk 03 said that the assumption a procedure needs in order to reject is a bound. What is proved is that some assumption is needed (chunk 03, round 1).
- Chunk 04 set its Gaussian theorem beside a whole curve of chunk 02, which no finite number of balls covers in any case. The comparison is now with the stretch of curve that has the mass near it (chunk 04, round 1).
- Chunk 04 said that a distribution sits on no manifold at all, where the theorem says none of lower dimension, and its example needed the covered class to contain the manifold class (chunk 04, round 1).
- Chunk 05 said that the first test rejects as soon as it sees one stray point. It does not, since a spare ball can sit on a stray point. It rejects when a sample holds more stray points than the balls can absorb (chunk 05, round 1).
- Chunk 05 said that no test avoids the square when stray mass is allowed. The theorem behind that asks for a measurable set of accepted samples, and it matches the square of the margin and not the factor in front (chunk 05, round 1).
- Chunk 06 did not say that its bounds from the margin compare the hypothesis with distributions that put mass very far from the origin, so that they say nothing about a test that is promised data in a bounded region (chunk 06, round 1). This was the most serious point of any review. The text was first narrowed. Then new theorems removed part of the restriction. They are presented below, under *The bounds from the margin could lean on data far away*.
- Chunk 06 said that our forecast of the rate is wrong when stray mass is allowed. The theorem behind that asked for a measurable set of accepted samples, and the sentence did not (chunk 06, round 1). The condition has since been removed from the theorem. That is presented below, under *The square could hold only for well-behaved tests*.
- Chunk 06 said that [NM10] measure error by a mean squared distance, which the ledger did not show (chunk 06, round 1). The text now quotes the paper's abstract.
- Chunk 07 summed up its theorem on the reading *near* without the conditions ε > 0 and δ > 0 (chunk 07, round 1).
- The first version of chunk 08 said that for a test promised data in a ball the number of samples grows without limit as the margin in the stray mass goes to zero. The theorems behind that sentence hold only for margins at least as large as the share of the ball that the class takes up (chunk 08, round 1). A new theorem now proves the sentence for the class of all sets covered by N balls, when the ball has room for it. For a class inside that one the sentence is withdrawn.
- The same version said that we had opened no source for the method of comparing two distributions. The ledger's entry for [GPVW12] is about that method (chunk 08, round 1).
- Its summaries dropped conditions that earlier rounds had restored: ε > 0 and δ > 0 for the reading *near*, the independence of the noise, and the words *a sample can check* (chunk 08, round 1).
- The first version of chunk 09 forecast that a test which meets the two conditions of the floor from the size of the class needs nearly N samples. A test that looks only for two nearby sample points meets them with about the square root of N (chunk 09, round 1). That is now a theorem (`collision_test_of_sample_size`), and the forecast was restated for a harder job.
- Chunk 09 said that a script had checked each quotation against the saved text of its source. The script had checked each against the saved texts of all the sources together (chunk 09, round 2). It now checks each passage of the ledger against the source it is listed under.

Before any proof was tried we forecast that this would happen: in at least one round the reviewer would mark as wrong a sentence that claims more than its theorem (C1 in `records/predictions.md`). It happened in the first round.

### The class with nothing bounded could be too generous

If the class allowed wild sets, the claim that every sample lies on a member would be cheap. We prove it for two classes, and the sets that do the work are tame. The first class is the graph curves. They are real-analytic, never cross themselves, have a closed image, and are submanifolds in the sense of [FMN16] with a single chart. Such a curve has dimension one and is not compact, and a reader may hold that the hypothesis means a compact manifold, or one of a given dimension. The second class answers that. It holds every compact real-analytic submanifold of a chosen dimension d with 1 ≤ d < D (`compactSubmanifolds` in `Compact.lean`), and the theorem says that some member of it passes through any given finite set of points (`exists_compactSubmanifold_through_finite`). The members that the proof builds are each a round sphere moved by a change of coordinates of the whole space. The Lean statement does not say so. It is read off the proof.

The hypothesis gets easier as the class grows (`Hypothesis.mono`). So the two results in which it holds, for every sample and for every distribution, pass to any class that contains one of these two. A result in which it fails does not pass upward. The one we have, for a distribution with a density, is proved separately for a much larger class: every countable union of differentiable images of lower-dimensional spaces (`not_onSet_iUnion_image`).

The objection that remains is about shape. A reader may hold that the hypothesis means manifolds of some other kind only, such as tori. The Lean theorems are for the class of graph curves, for the class of all compact real-analytic submanifolds of dimension d, and through `Hypothesis.mono` for any class that contains one of the two. A class of tori contains neither. For it, none of the results in which the hypothesis holds applies, and neither does the result on refutation. Two results do apply, because they do not depend on the class. A distribution with a density sits on no submanifold of lower dimension whose charts have a continuous derivative, a torus included (`not_onSet_of_isSubmanifold`). And the result on confirmation names no class (`no_confirmation_exact`). The proof for compact manifolds shows a little more than its statement, since a class that contains the moved spheres would do. That is not stated in Lean.

### Nobody may hold the version with nothing bounded

Claims about it would then answer a position no one takes. What can be checked is how the hypothesis is stated. The four statements quoted at the start of the write-up, from [BCV13], [Brown23], [KWW24] and [vRR23], carry no bound. Against that, [RDC25] describes the hypothesis that papers assume as one about "a low curvature manifold without boundary", and low curvature is a bound. So some users have one in mind. The write-up shows that the statements are made without a bound, and what follows when they are read as made. It cannot show what their authors meant.

### The stand-in class could be doing the work

Sets covered by balls are not manifolds. The results in which the hypothesis fails pass to any class of manifolds inside the covered class (`Hypothesis.mono`). The results in which it holds do not pass, and the uniform distribution on a ball shows it (`uniformBall_covered_not_submanifold`). The step from the covered class to the manifold class of [FMN16] rests on a corollary of that paper, which we cite and do not re-prove, and its constant has no stated value.

### The bounds from the margin could lean on data far away

They did. Each of the three bounds from the margin compares two distributions, one that the test must accept and one that it must reject. In all three proofs the second has part of its mass on a ball so large that the members of the class catch almost none of it. In the two proofs with stray mass the first has δ of its mass on that ball as well. The radius of the ball is (2N + 1)(r + ε) + 1 in the first proof and N(r + ε₁)/g + 1 in the other two. A test that is promised data in a bounded region never meets such a distribution, so the theorems said nothing about such a test. And the manifolds of G(d, V, τ) lie in the unit ball.

We answered in two steps. The first keeps the proofs and shrinks the ball. The second replaces the ball by finitely many points, and it works for the covered class only.

**A ball of any size, when the class is small beside it.** The proofs never used that the ball is large. They used a distribution that the whole class misses, and a large ball is one way to get one. A ball of any size will do when the class is small beside it. In a space of dimension D, the points within ε of a set covered by N balls of radius r make up at most the share N·((r + ε)/R)^D of the volume of a ball of radius R (`uniformBall_cthickening_le` in `Spread.lean`). When that share is at most g, the uniform distribution on the ball leaves at least 1 − g of its mass farther than ε from every such set (`uniformBall_far`). It also sits on the ball (`onSet_uniformBall`).

**Theorem** (`no_confirmation_ball`, `no_confirmation_stray_ball`, `no_confirmation_stray_sq_ball`, in `Confined.lean`). Let the space have dimension D. Let R > 0 and r ≥ 0, let every member of 𝓜 be covered by N balls of radius r, and write B for the closed ball of radius R about the origin. Let α < 1 and β > 0.

1. Let ε ≥ 0, 0 < η < 1 and N·((r + ε)/R)^D ≤ 1/2. Suppose a test on samples of size n accepts some distribution on B with probability at least 1 − α, and accepts with probability at most β every distribution on B that leaves at least η/2 of its mass farther than ε from every member of 𝓜. Then n ≥ ((1 − η)/η)·ln((1 − α)/β).
2. Let ε₁ ≥ 0, δ ≥ 0, g > 0, δ + 2g < 1 and N·((r + ε₁)/R)^D ≤ g, and let some member of 𝓜 have a point in B. Suppose a test on samples of size n accepts with probability at least 1 − α every distribution on B that satisfies the hypothesis for 𝓜 at distance ε₀ with stray mass δ, and accepts with probability at most β every distribution on B that leaves at least δ + g of its mass farther than ε₁ from every member of 𝓜. Then n ≥ ((1 − δ − 2g)/(2g))·ln((1 − α)/β), and n ≥ ((δ + 2g)(1 − δ − 2g)/(4g²))·ln((1 − α)²/β).

The right-hand sides are those of `no_confirmation`, `no_confirmation_stray` and `no_confirmation_stray_sq`. Two things have changed. The tests are asked to be right about distributions on B and about no others. And the class has to be small beside the ball, by a condition that in the second part involves the margin.

The two bounds with stray mass are now proved once, for any measurable region K, any point of K that lies on a member of 𝓜, and any distribution on K that leaves at least 1 − g of its mass farther than ε₁ from every member (`no_confirmation_stray_on`, `no_confirmation_stray_sq_on`). The point and the distribution are mixed as under *What no test can do*, and a mixture of two distributions on K sits on K (`OnSet.mix`, `onSet_dirac`). Taking the whole space for K, with a large ball, gives back the two theorems stated under *What no test can do*. Taking B for K, with the uniform distribution on B, gives the second part above. The first part is proved directly in the same way.

In numbers, take the unit ball of a space of 16 or more dimensions, a hundred balls, and r + ε ≤ 1/2. The share is at most 100/2^16, which is below 1/200. So two floors of Table 2 hold for a test that is promised data in the unit ball, with both errors at 1/20 as there: 27 samples with no stray mass and a margin of a twentieth (`no_confirmation_ball_example`), and 1,632 samples for telling a stray mass of 1/20 from one of 11/200 (`no_confirmation_stray_sq_ball_example`).

**The second part stops at a fixed margin.** Write s for the share N·((r + ε₁)/R)^D. For a fixed class, ball and distance ε₁, with r + ε₁ > 0, it is a fixed positive number, and the second part is proved only for margins g ≥ s. A test that does the job for a smaller margin also does it for the margin s, so the second part gives it the floor at g = s and no more. With stray mass allowed, the second part therefore does not show that a test promised data in a ball needs more and more samples as the margin goes to zero. The first version of chunk 08 said that it did, and the review corrected that. The share is N times the D-th power of (r + ε₁)/R. For r + ε₁ < R it is small in a space of many dimensions, and it is still a positive number.

**For the covered class, points in place of the ball.** The review also sketched a way to remove the limit for the class of all sets covered by N balls, and we proved a version of it. Take two lists of points in the region, N points a and m points b, with any two of the N + m points more than 2(r + ε₁) apart. A closed ball of radius r + ε₁ then holds at most one of them. Mix a point picked uniformly from a with a point picked uniformly from b, with weight q on the second. The N points of a are a member of the class, since N balls of radius r centred at them cover them. So the mixture satisfies the hypothesis with stray mass q, at every distance. When q·N ≤ (1 − q)·m, each ball of radius r + ε₁ holds at most (1 − q)/N of the mass (`mix_empirical_closedBall_le`). Then N such balls hold at most 1 − q, and the mixture leaves at least q of its mass farther than ε₁ from every member (through `measure_cthickening_le_of_ball_le` in `Bounded.lean`). So the mixtures with weights δ and δ + g fall one on each side, and they differ in a share g of their mass. A test that tells two such mixtures apart needs the samples stated below (`sample_size_ge_of_mix`).

**Theorem** (`no_confirmation_stray_separated`, in `Confined.lean`). Let N ≥ 1, m ≥ 1, r ≥ 0 and ε₁ ≥ 0, and let the region K hold N + m points, any two of them more than 2(r + ε₁) apart. Let δ ≥ 0 and g > 0 with (δ + g)(N + m) ≤ m, and let α < 1 and β > 0. Suppose a test on samples of size n, with any set of accepted samples, accepts with probability at least 1 − α every distribution on K that satisfies the hypothesis for the class of all sets covered by N balls of radius r, at distance ε₀ with stray mass δ, and accepts with probability at most β every distribution on K that leaves at least δ + g of its mass farther than ε₁ from every set of that class. Then n ≥ ((1 − δ − g)/g)·ln((1 − α)/β), and n ≥ ((δ + g)(1 − δ − g)/g²)·ln((1 − α)²/β).

The condition on the margin is (δ + g)(N + m) ≤ m. With m = N it reads δ + g ≤ 1/2, and it does not tie the class to the margin. So for δ < 1/2 the first floor grows without limit as g goes to zero when α + β < 1, and the second when β < (1 − α)². When the logarithms are positive, both floors are also larger than those of the second part above, because the two distributions here differ in a share g of their mass where those differ in 2g. In the worked case below the gain is from 1,632 samples to 6,015.

The region has to have room for the points. Two cases are proved in which a ball has it, each with m = N.

- A line. In a space of dimension at least one, a ball of radius R > (2N − 1)(r + ε₁) holds 2N such points on a line through its centre (`no_confirmation_stray_wide_ball`).
- Many dimensions. Let the distance come from an inner product, as the usual distance of ℝ^D does, and let the space hold N orthonormal vectors. A ball with R² > 2(r + ε₁)² then holds 2N such points, namely the N vectors scaled by R and their negatives (`no_confirmation_stray_orthonormal`).

In both cases the theorem holds for a test that is promised data in that ball, whenever δ + g ≤ 1/2. It holds as well for a test that is promised nothing. Such a test is right about every distribution, so it is right about those on a wide ball. So for the class of all sets covered by N balls, in a space of dimension at least one, the two floors hold for every test whenever δ + g ≤ 1/2 (`no_confirmation_stray_whole_space`).

In numbers, take the unit ball of a space of 100 or more dimensions whose distance comes from an inner product, a hundred balls, and r + ε₁ ≤ 1/2, the radius of the worked case above. Such a space holds a hundred orthonormal vectors. Every test that is promised data in that ball and tells a stray mass of 1/20 from one of 11/200, with both errors at 1/20, needs at least 6,015 samples (`no_confirmation_stray_orthonormal_example`). The same number holds in a space of any dimension from one up when r + ε₁ ≤ 1/200 (`no_confirmation_stray_wide_ball_example`). For a test that is promised nothing it holds for any number of balls from one up, any r ≥ 0 and ε₁ ≥ 0, and any dimension from one up (`no_confirmation_stray_whole_space_example`).

**What is left.** The second construction needs a member of the class that holds the N points of the first list. The class of all sets covered by N balls has one. A class inside it need not, and a class of manifolds of bounded volume and reach is a class inside it. So for a manifold class, with stray mass allowed and data in a ball, we have only the second part of the first theorem, which stops at the margin s.

Some condition on the region is needed in any case. If N balls of radius r cover the region, every distribution on it satisfies the hypothesis for the covered class, and none fails by a margin (`hypothesis_coveredSets_of_onSet`, `not_farFromAll_of_onSet`). The test that accepts every sample is then never wrong, with any number of samples. Between that case and the ones proved above, we prove nothing.

For manifolds this removes part of the objection and leaves a number we cannot give. The class G(d, V, τ) lies in the unit ball, and for r ≤ τ it is contained in the covered class with N = C·V·(1/τ^d + 1/r^d) balls (the corollary of [FMN16], cited and not re-proved in Lean). So the first theorem holds for a test of that class that is promised data in the unit ball, when C·V·(1/τ^d + 1/r^d)·(r + ε)^D is at most 1/2 for its first part, and at most g for its second part with ε₁ in place of ε. Taking r equal to ε, with ε ≤ τ, the left side is at most 2^(D + 1)·C·V·ε^(D − d), an elementary estimate that is not in Lean. So for manifolds of dimension below D the first part holds once the distance ε is small enough, and the second part holds for margins down to that same quantity. How small depends on C, which has no stated value.

### The square could hold only for well-behaved tests

Chunk 06 proved the bound with the square of the margin for a test whose set of accepted samples is measurable. The verdict on our own forecast rested on that theorem and did not carry the condition. The review asked for the condition to be added. We removed it from the theorem.

The condition was there because the proof takes the mean of the function that is one on the accepted samples and zero elsewhere, and a mean needs a measurable function. The way round is that only two distributions enter the proof. Any set A of samples lies in a measurable set T that has the same probability as A under both of them (Mathlib's `exists_measurable_superset₂`). For a set that is not measurable, probability here means the outer measure, as *Terms* said. The test that accepts on T has the same two acceptance probabilities as the one that accepts on A, so the bound proved for T is a bound for A.

**Theorem** (`sample_size_ge_of_sqDominated`, `no_confirmation_stray_sq`, `no_confirmation_stray_sq_covered`). Let the space have dimension at least one, let r ≥ 0 and ε₁ ≥ 0, and let every member of 𝓜 be covered by N balls of radius r, with one member non-empty. Let δ ≥ 0, g > 0, δ + 2g < 1, α < 1 and β > 0. Suppose a test on samples of size n, with any set of accepted samples, accepts with probability at least 1 − α every distribution that satisfies the hypothesis for 𝓜 at distance ε₀ with stray mass δ, and accepts with probability at most β every distribution that leaves at least δ + g of its mass farther than ε₁ from every member of 𝓜. Then n ≥ ((δ + 2g)(1 − δ − 2g)/(4g²))·ln((1 − α)²/β).

The worked case follows: every test that tells a stray mass of 1/20 from one of 11/200, with both errors at 1/20, needs at least 1,632 samples (`no_confirmation_stray_sq_example`). The bound has content only when β < (1 − α)², as before.

Five of the main theorems still ask for a measurable set: `no_refutation_exact`, `no_refutation_exact_compact`, `no_refutation_of_forall_finite_subset`, `reject_le_of_covered` and `sq_ge_of_covered`. So do the lemmas behind them. The step above handles two distributions at a time, and those proofs use one distribution for each list of points. We did not find a way round that.

### The tests could owe their power to a generous margin

They do need a margin, and so does every test (`no_confirmation`, `no_confirmation_stray`). When the two error probabilities add up to less than one, the number of samples grows without limit as the margin in the stray mass goes to zero. For a test that is promised data in a ball, that is proved in two cases. With no stray mass, it holds when the class is small beside the ball (`no_confirmation_ball`). With a stray mass δ < 1/2, it holds for the class of all sets covered by N balls, when the ball has room for the separated points (`no_confirmation_stray_wide_ball`, `no_confirmation_stray_orthonormal`). With stray mass and a class inside the covered class, it is not proved for data in a ball. Nor is it shown that our tests are close to the best possible. What they use is far above the floors we prove for every test, and Table 2 gives the numbers.

### It could all be known

Parts of it are. [RDC25] says in words that a finite sample can be fitted exactly by a manifold of high curvature. Moving finitely many points to chosen places by a change of coordinates, the step behind the theorem for compact manifolds, is a routine construction, and we claim nothing new in it. [Loaiza24] notes that a distribution on a manifold of lower dimension has no density. [KRW19] and [EED22] warn of manifolds that fill space or interweave. [AIE26] reaches the conclusion of our first claim for a different kind of data. The bounds from the margin compare two distributions that differ in a small share of their mass. Exhibiting two distributions that few samples cannot tell apart is the standard way to show that no procedure succeeds with few samples, and [GPVW12] do it through a lemma: "We will make use of the following result due to LeCam (1973)." Our bounds are of that kind. They are proved directly in Lean and do not use that lemma. In the sources we opened we did not find the statement that every distribution is near a curve, the two theorems about what a test can do when nothing is bounded, or the table as a whole. We did not search exhaustively. Every source is listed in `sources/ledger.md` with the words relied on.

### What was not tried

Two checks would threaten the claims and have not been made.

- No one outside has read the Lean statements against the prose. The reviewer model did, and it comes from the same maker as the researcher model.
- The definitions were not checked against a second, independent formalization.

## Where it fails

**Which bound is needed.** With nothing bounded the hypothesis has no content a sample can check, for curves and for compact manifolds of every dimension from 1 to D − 1. With the volume and the reach both bounded a sample can contradict it, through the cited corollary. We do not prove what happens when only one of the two is bounded. The one case we have is the length of a curve. A bound on it alone makes some samples fail (`card_sub_one_mul_le_of_length_le`).

**Other shapes.** The compact manifolds we build are all round spheres moved by a change of coordinates of the whole space, and the theorems about them are for the usual distance in ℝ^D. The Lean theorems apply to a class that contains the class of graph curves, or the class of all compact real-analytic submanifolds of some dimension from 1 to D − 1. For any other class, such as tori alone, none of the results in which the hypothesis holds applies, and neither does the result on refutation. The proof would also serve a class that contains the moved spheres, and that is not stated in Lean.

**For manifolds, the bounded rows are not checked from end to end.** Lean has no class of manifolds with bounded volume and reach. The rows for a bounded class are proved for sets covered by N balls. They carry over to the manifold class G(d, V, τ) of [FMN16] through a cited corollary, in three steps that each lose something.

- The number of balls N is known only up to a constant C that depends on d and has no stated value. So for a manifold class we cannot give the number of samples as a number.
- When a test accepts, a set covered by balls is near the data. A manifold need not be.
- The tests reject a distribution that is far from every set covered by the balls. A distribution that is far from every manifold of the class and near some covered set is not rejected.

Three of the floors do not go through the corollary. The floors of 27, 5 and 1,632 samples carry over to that class through its definition, as claim 5 says, and they are for a test that is promised nothing about the data.

**Nearness in the sense of [FMN16].** That paper measures nearness by the mean squared distance. A small mean squared distance gives nearness in our sense (`nearSet_of_meanSq_le`). The other direction is not proved, so our statements about nearness are not yet statements about that quantity.

**Data in a bounded region.** For a test that is promised data in a ball, three things are proved.

- With no stray mass, the bound from the margin holds when N balls of radius r + ε hold at most half of the ball's volume.
- With stray mass, the two bounds hold for any class inside the covered class when N balls of radius r + ε₁ hold at most the share g of the ball's volume. For a fixed class and ball that share is a fixed number s, so the two bounds are proved only for margins down to s, and the floor they give stops growing there.
- With stray mass, for the class of all sets covered by N balls, two larger bounds hold at every margin with δ + g ≤ 1/2, when the ball has room for 2N points that are pairwise more than 2(r + ε₁) apart.

The case that matters most for manifolds is missing. It is a class inside the covered class, with stray mass allowed and a margin below s. There we do not show that a test promised data in a ball needs more samples as the margin shrinks. When N balls of radius r cover the ball, no bound can hold for the covered class. Between the cases we prove nothing. For a manifold class the conditions involve the constant C of the cited corollary, so we cannot say for which classes they hold. The bound in the size of the class is not proved for a bounded region.

**What a test needs and what our tests use do not meet.** Table 2 has the numbers, for 100 balls and both errors at 1/20, and each is a theorem in `Examples.lean`. For its three jobs our tests use 20,000, 70,000 and 200,000,000 samples. The floors from the margin are 27, 5 and 1,632 for any class inside the covered class, and 56, 14 and 6,015 for the covered class itself. The floor from the size of the class is 10.

The first set of floors holds for every class whose members are covered by the hundred balls, a manifold class included, and so for the covered class as well. The second is proved for the class of all sets covered by the balls, in a space of dimension at least one, and it does not pass to a class inside that one (`no_confirmation_whole_space_example`, `no_confirmation_stray_whole_space_example_wide`, `no_confirmation_stray_whole_space_example`). The floor from the size of the class is for the covered class too. For all of these floors the test is promised nothing about the data.

The floors of 27 and 1,632 also hold for a test that is promised data in the unit ball of a space of 16 or more dimensions, when r + ε ≤ 1/2. The floor of 6,015 also holds for a test that is promised data in the unit ball of a space of 100 or more dimensions whose distance comes from an inner product, when r + ε₁ ≤ 1/2 (`no_confirmation_stray_orthonormal_example`).

What our tests use grows like N·ln n. The floors grow at most like the square root of N, and the floor that grows with N is proved for the covered class only, for a test whose set of rejected samples is measurable. Its argument cannot give more, since a test meets the two conditions it uses with about the square root of N samples (`collision_test_of_sample_size`). With stray mass allowed, the floor and our test agree in how they grow as the margin shrinks, and differ by a factor of order N·ln n/δ.

**The gap in distance.** The tests accept at distance ε and reject only at distance r + 2ε. The gap includes the radius of the balls. For a manifold class a smaller radius means more balls and more samples.

**The tests are rules, not algorithms.** Deciding whether N balls cover a sample is a search, and we say nothing about its cost. A test here is a fixed rule with no random numbers of its own. Five of the main theorems also ask that the set of samples on which the test rejects be measurable (`no_refutation_exact`, `no_refutation_exact_compact`, `no_refutation_of_forall_finite_subset`, `reject_le_of_covered`, `sq_ge_of_covered`).

**Two forecasts missed.** The answer we expected before any proof said that a sample could support the bounded hypothesis up to a leftover fraction that shrinks about like one over the sample size. With stray mass allowed that is wrong, and the leftover shrinks no faster than about one over the square root of the sample size (`no_confirmation_stray_sq`, when β < (1 − α)²). The forecast about the main result of [FMN16], B1 in `records/predictions.md`, used words that fit the source on one reading and miss it on another. A forecast drafted later, for the standing prediction, was false when it was written, and the decision log says how that was found.

**No dataset.** The write-up is theory. It does not say whether images, or the embeddings of a model, satisfy a bounded version of the hypothesis for any given number of balls, radius, distance and stray mass.

## What this explains and retires

### What it explains

**Why every test with a guarantee bounds its class.** [FMN16] bounds volume and reach. [TACI26] bounds degree and condition number. [RDC25] assumes a reach. The guarantee of [LON23] holds "when n is large enough", with constants that depend on the manifold. With nothing bounded, the reading *near* is true of every distribution, at every distance ε > 0 and with any stray mass δ > 0 allowed (`hypothesis_graphCurves`, `hypothesis_compactSubmanifolds`). For the reading *on*, a test with a measurable set of rejected samples that rarely rejects when the hypothesis is true rarely rejects anything (`no_refutation_exact`). So a test that keeps its false alarms rare and still rejects something has to assume more than the hypothesis with nothing bounded. In each of these papers what is assumed is a bound.

**Why those tests leave a gap or are read one way.** [FMN16] chooses between two cases that leave a gap. [TACI26] certifies that no manifold fits "up to a controlled relaxation of the approximation threshold". The authors of [RDC25] write that "Failing to reject the null is uninformative". Our theorems suggest a reason by analogy and do not prove one. No test separates the two cases without a gap in the stray mass, for a class of the kind we treat and error probabilities that add up to less than one (`no_confirmation_stray`). But the gap of [FMN16] is in a mean squared distance and in the bounds on its class, and our theorems treat neither. And `no_confirmation_stray` is about a test that must be right about every distribution on the whole space. For data in a bounded region the matching statement is proved only in the cases listed under *Data in a bounded region*.

**Why the statistics literature assumes a reach.** [KRW19] impose conditions "to avoid pathological cases, such as space-filling manifolds". Our theorems say what happens without such conditions. A curve, or a compact manifold of any dimension from 1 to D − 1, comes within any distance of all but any fraction of any distribution (`hypothesis_graphCurves`, `hypothesis_compactSubmanifolds`).

**What an estimate of intrinsic dimension can show.** [Pope21] find that image datasets "have very low intrinsic dimension relative to the high number of pixels", and they add a caution: "we cannot be sure if the dataset actually resembles a sampling of points on or near a manifold". [Loaiza24] report that such works "provide explicit evidence supporting the manifold hypothesis". Our first claim sharpens the caution. With nothing bounded, every sample lies on a curve and on a compact manifold of each dimension from 1 to D − 1, so no measurement on a sample can count for or against that version. A low estimate can be evidence for a version with a bound, and the bound has to be stated for the evidence to mean something.

**A result of the same kind for learning.** [KWW24] study learning under the hypothesis and find that it "is hard under input manifolds of bounded curvature", while "additional assumptions on the volume of the data manifold alleviate these fundamental limitations". There, as here, what is bounded decides the answer.

### What it retires

- The hypothesis with nothing bounded, as a claim that a sample could contradict. Read as *the sample lies on or near a manifold*, it is true of every sample. Read as *the distribution is near a manifold*, at a distance ε > 0 and with stray mass δ > 0 allowed, it is true of every distribution. Both hold for any class that contains the class of graph curves, or the class of all compact real-analytic submanifolds of some dimension from 1 to D − 1.
- The reading *on a manifold* for measured data. Noise that is independent of the data and has a density, however small, gives the data a density, and then they sit on no submanifold of lower dimension whose charts have a continuous derivative (`not_onSet_isSubmanifold_of_noise`).
- The hope of confirming a manifold hypothesis exactly from a sample. A test can reject a bounded version, and it rarely accepts a distribution that fails by a margin.

It does not retire the bounded versions or the tests built for them. Those are the versions with content, and [FMN16] is a test of one.

## Decision log

The dated record is the commit history and the review files. Times are UTC on 7 December 2026.

- **Proofs before prose.** The predictions went in first (`8246ada`, 01:18). Following [Carlini26], who advises to "de-risk the project as quickly as possible", the first proofs were committed before any chunk (`6b50087`, 01:57), and the ledger of sources on the manifold hypothesis after that (`9a7d369`, 03:08). That essay is itself in the ledger, and the predictions file says that an essay on how to write a paper had been read before the predictions were written. The first paragraph of the ledger said that every source was opened after the predictions were committed. That was wrong for this essay, and the ledger now says so.
- **A stand-in for manifolds.** A bound on a manifold is stated through its volume and its reach, and Mathlib has no reach. We chose not to build one. The bounded rows are proved for sets covered by balls, and a cited corollary of [FMN16] carries them to manifolds in one direction. Claim 5 is marked partial for this reason.
- **The first review found the main table wrong in one cell** (`reviews/00-plan-round1.md`, score 80). The results about tests were claimed for the reading with stray mass and proved only without it. We proved a second test and a second lower bound in place of a narrower sentence (`9815a6f`, 03:56). The same review found that a step said to be impossible in Lean could be stated, and it is now proved. The plan and its first two reviews were committed only after the second round (`6c659d1` and `45dd920`, both at 04:15), so the commits do not show that this review came before the commit that answers it.
- **The second review passed the plan** (`reviews/00-plan-round2.md`, score 91) and pointed to a third gap for manifolds, which the text now carries. It also suggested that with stray mass the true cost might be the square of the closeness, and named a way to settle it.
- **Three results after the plan passed** (`b9e621d`, 04:18): the exact reading fails for a countable union of submanifolds, the first test does reject some distributions that satisfy the hypothesis with stray mass, and for the covered class the floor grows with the square root of the number of balls.
- **The square.** We then proved the square for a test with a measurable set of accepted samples (`a4b1a39`), by bounding a second moment one draw at a time. This turned a guess recorded in the plan into a theorem, and one part of the expected answer into a miss.
- **Curves are infinitely long.** The review of chunk 01 (`reviews/01-terms-round1.md`, score 91) asked for the reason. It is now a theorem, and the bound on length is stated for a stretch of a curve.
- **Compact manifolds.** The plan accepted a limit. Its class with nothing bounded was made of curves, which have dimension one and are not compact, and chunks 01 to 03 said that nothing was proved for compact manifolds. After chunk 04 passed we went back to that limit and proved the same statements for compact manifolds of every dimension from 1 to D − 1 (`ff1f182`, 05:15), by moving a round sphere with a change of coordinates of the whole space. A chunk was added for it, so nine chunks follow the plan where the plan had eight.
- **The lower bounds leaned on far-away data.** The review of chunk 06 (`reviews/06-limits-round1.md`, score 92) pointed out that every bound from the margin compared the hypothesis with a distribution that puts mass far outside any bounded region. We first narrowed the text (`065a526`). We then proved the same bounds for a test that is promised only data in a ball, under a condition on the size of the class, and removed the condition of measurability from the bound with the square (`062788e`, 14:06). Both were sent to review in chunk 08. That commit changed five theorems that chunk 06 had presented. `sample_size_ge_of_sqDominated`, `no_confirmation_stray_sq`, `no_confirmation_stray_sq_covered` and `no_confirmation_stray_sq_example` lost the condition of measurability, and `no_confirmation_stray` kept its statement and is now derived from a more general theorem.
- **The first answer was claimed too widely.** The first review of chunk 08 (`reviews/08-breaks-round1.md`, score 86) found that with stray mass the bounds for data in a ball hold only for margins at least as large as the share of the ball that the class takes up, where the chunk had said that the cost grows without limit as the margin shrinks. The review also sketched a way to remove the limit for the covered class. We proved a version of it (`f46f42b`, 14:35, and `c363a56`, 14:39) and withdrew the sentence for classes inside the covered class. The second review passed the chunk (`reviews/08-breaks-round2.md`, score 91). It pointed out that for the covered class the new floors hold for a test that is promised nothing as well, which is now a theorem (`ef82ae4`, 14:57). Chunk 09 presented it for review.
- **A standing prediction was already false.** The first review of chunk 09 (`reviews/09-frame-round1.md`, score 85) described a simple test that refutes the second standing prediction as first written, and found the list of declined suggestions below incomplete. We proved what the review said about the test (`collision_test_of_sample_size`, `0684074`, 15:40), which the second round of that chunk reviewed, and restated the prediction for a harder job. The list now has every suggestion we found on reading the reviews again. The second review passed the chunk (`reviews/09-frame-round2.md`, score 92). It found that the check of quotations was described as stricter than it was, and the check was then made stricter, as the part on accountability says.
- **The write-up as a whole.** The review of the assembled write-up (`reviews/paper-round1.md`, score 91) found nothing wrong and no claim that a passed chunk had not made. It found conditions that the assembly had dropped from Table 1 and its notes, a pointer to a sentence that was no longer there, and two statements under *Accountability* that said more than was done. These were corrected after the review, with its three smaller points. The write-up as it stood for the review is in commit `5577748`.
- **Scores.** The plan scored 80 and then 91. Chunks 01 to 07 scored 91, 93, 92, 92, 92, 92 and 93, each in its first round. Chunk 08 scored 86 and then 91. Chunk 09 scored 85 and then 92. The assembled write-up scored 91. The pass mark was 90.

One thing was planned and dropped: a separate Methods part, removed after the first review because the format has none and the definitions were needed earlier. Three suggestions of reviews were declined, and a fourth was taken up only in part.

- Chunk 02: to give, as a number, the length of the curve that comes near the Gaussian in a thousand dimensions. The step from a length to a number of balls is not in Lean.
- Chunk 03: one example each of a distribution without a density for which the exact reading holds and fails. They are not in Lean.
- Chunk 07: a standard reference for moving finitely many points to chosen places by a change of coordinates. We did not open it, so the text cites none.
- Chunk 07, in part: the review gave a reason to expect that a bound on the volume alone gives no content in dimension two and above, and said that a Lean proof would settle half of a question the chunk leaves open. The chunk records the reason as an expectation. It is not proved, and it is the first candidate below.

## Standing prediction

*Draft, awaiting the author's commitment.* `[AUTHOR NEEDED]`: the author's decision on which of these to stand behind, a check date, and a public place for counterexamples. The issue tracker of this repository would serve as the place.

Three candidates, each with what would count against it.

1. **Which single bound gives content.** A bound on the volume alone does not, above dimension one, and a bound on the reach alone does. In full, the first half says: for every d ≥ 2, every D > d and every V > 0, every finite sample in ℝ^D lies on a compact smooth manifold of dimension d whose volume is at most V. The second half says: for every d < D and every τ > 0, some finite sample in ℝ^D lies on no manifold of dimension d whose reach is at least τ. A counterexample to the first half is a finite set of points and a V for which it fails, and to the second a τ for which every finite sample lies on such a manifold. A Lean proof would settle either half. The reasons to expect them are that a thin tube around a curve has little area, and that a manifold with a large reach is nearly flat at small scales, so the d + 2 corners of a small regular simplex cannot all lie on it. Neither argument is written out here, and neither is in Lean.
2. **The size of the class.** Take the first job of claim 3, with its two distances, for the class of all sets covered by N balls in ℝ^D. A test is to accept, with probability at least 19/20, every distribution that has all of its mass within ε of a set of the class, and to accept, with probability at most 1/20, every distribution that leaves at least 1/20 of its mass farther than r + 2ε from every set of the class. The number of samples any test needs for that job grows nearly in proportion to N, well beyond the square root we proved. A counterexample is a test that does the job with N to the power 0.9 samples or fewer, for all large N. This forecast rests on the researcher model's recollection of published results about estimating how many values a distribution takes. Those results were not opened or checked, and they are not cited. The second review of chunk 09 recalled a result of the same kind and named a paper, also without checking it (`reviews/09-frame-round2.md`). If such results carry over to this job, the forecast is already settled in print, and what is left is for a person to check that they do. The first version of this forecast was about the two conditions of `sq_ge_of_covered`, which ask less, and it was false when it was written. The review of that version described the test of `collision_test_of_sample_size`, which meets those two conditions with about the square root of 2N·ln(1/α) samples.
3. **Published tests.** Every published test that reports a rejection of the manifold hypothesis with a stated error rate assumes a bound on the manifold, such as a reach, a curvature, a volume or a degree. A counterexample is one such test with no bound. By `no_refutation_exact`, if its class contains the graph curves and its set of rejected samples is measurable, a guarantee on its false alarm rate would make it reject every distribution at most that often.

## Accountability

**The author** chose the question, in these words: "Can we set an auto research loop to try to prove or disprove the manifold hypothesis?" The author chose theory over experiments: "Formalise a precise version and prove or disprove it under stated assumptions about the data (for example, how many samples a test needs), Lean-verified. No experiments." The author set the rules of the loop, among them "Any math should be lean verifiable" and "All results should be digestible to a human and maximize human understanding", the pass mark of 90, and the choice of models.

**The researcher model**, Claude Fable 5.2 at maximum effort, made every other decision. It chose how to make the hypothesis precise, the two classes, and which theorems to prove. It wrote every Lean file and every sentence here, chose and opened the sources, and wrote the predictions. It followed a writing procedure from [Kassis26].

**The reviewer model**, Claude Opus 5.5 at max effort, read each chunk in a fresh session with read-only access, ran the Lean build, and gave a score. Its reviews are under `reviews/` and were never edited. Its reviews also suggested several results that the researcher model then proved. The decision log and the list under *Attempts to break it* name them.

**What verified each claim.** Lean verified every theorem named in the ledger, and the audit file checks that no axiom was added. The reviewer model compared each sentence with its theorem. A script, `loop/check_quotes.py`, checked the quotations in the ledger against the saved text of the source each is listed under, up to spacing and typography. It cuts a quotation at each omission mark and at quotation marks inside it, which makes 68 passages, and it was run with a shortest length of 8 characters, so that all 68 were checked. Two of them are shorter than 25 characters, and a match of so few words says little. For the quotations in this write-up the script checks less, namely that each of the 52 passages appears in the saved text of some source. It does not check that the write-up gives a passage to the right source. One step has no check of this kind: Corollary 6 of [FMN16], which we cite.

**No person has verified any claim here.** `[AUTHOR NEEDED]`: the author's own reading of the Lean statements against the prose, or a reader the author trusts.

## Reproduction

One command checks every theorem:

```
cd lean && lake exe cache get && lake build
```

The first part downloads Mathlib's compiled files. The second compiles the project and runs the audit. The build prints a line that contains `axiom audit: 333 declarations checked`, and its last line begins `Build completed successfully`. It fails if any proof is unfinished or any axiom is added beyond the three that Lean's standard library uses. On a laptop with a 20-thread processor and 62 GB of memory, compiling the project's own files from scratch took 68 seconds, and the largest process used about 7 GB of memory, with Mathlib's compiled files already downloaded.

There is no figure to regenerate and no dataset. The numbers in the text are theorems in `lean/ManifoldHypothesis/Examples.lean`.

## Sources

Each entry is in `sources/ledger.md` with its link, what was opened, and the exact words relied on.

- **[AIE26]** Sirui Liu, Zongpeng Li, Baochun Li. *Almost-Isometric Embeddings of Graphs into Riemannian Manifolds.* arXiv:2611.29469v1, 22 November 2026. https://arxiv.org/abs/2611.29469
- **[AKCMRW19]** Eddie Aamari, Jisu Kim, Frédéric Chazal, Bertrand Michel, Alessandro Rinaldo, Larry Wasserman. *Estimating the Reach of a Manifold.* arXiv:1705.04565v3, 8 April 2019. https://arxiv.org/abs/1705.04565
- **[BCV13]** Yoshua Bengio, Aaron Courville, Pascal Vincent. *Representation Learning: A Review and New Perspectives.* arXiv:1206.5538v3, 23 April 2014. https://arxiv.org/abs/1206.5538
- **[Brown23]** Bradley C. A. Brown, Anthony L. Caterini, Brendan Leigh Ross, Jesse C. Cresswell, Gabriel Loaiza-Ganem. *Verifying the Union of Manifolds Hypothesis for Image Data.* ICLR 2023. arXiv:2207.02862v3, 2 March 2023. https://arxiv.org/abs/2207.02862
- **[Carlini26]** Nicholas Carlini. *How to win a best paper award (or, an opinionated take on how to do important research).* 9 March 2026. https://nicholas.carlini.com/writing/2026/how-to-win-a-best-paper-award.html
- **[EED22]** Lucien Grillet, Juan Souto. *Effective Estimation of the Dimensions of a Manifold from Random Samples.* The title is as in the arXiv record; the PDF has the singular, Dimension. arXiv:2209.01839v2, 7 September 2022. https://arxiv.org/abs/2209.01839
- **[FMN16]** Charles Fefferman, Sanjoy Mitter, Hariharan Narayanan. *Testing the manifold hypothesis.* Journal of the American Mathematical Society 29(4), 983–1049, 2016 (journal details from the Crossref record for DOI 10.1090/jams/852). Opened as arXiv:1310.0425v2, 19 December 2013. https://arxiv.org/abs/1310.0425
- **[FW95]** Sally Floyd, Manfred Warmuth. *Sample Compression, Learnability, and the Vapnik-Chervonenkis Dimension.* Machine Learning 21, 269–304, 1995. https://link.springer.com/content/pdf/10.1007/BF00993593.pdf
- **[GPVW12]** Christopher R. Genovese, Marco Perone-Pacifico, Isabella Verdinelli, Larry Wasserman. *Minimax Manifold Estimation.* arXiv:1007.0549v3, 28 September 2011. https://arxiv.org/abs/1007.0549
- **[Kassis26]** Timothy Kassis, Vinayak Agarwal, Yuhuan He, Darshil Patel, Aubrey M. Brueckner. *Scientific Agent Skills: A Library of Procedural Knowledge for Research Agents.* arXiv:2609.00065, 2026. https://arxiv.org/abs/2609.00065
- **[KRW19]** Jisu Kim, Alessandro Rinaldo, Larry Wasserman. *Minimax Rates for Estimating the Dimension of a Manifold.* Journal of Computational Geometry 10(1), 2019 (venue from the arXiv record and the paper's header). arXiv:1605.01011v3, 31 December 2019. https://arxiv.org/abs/1605.01011
- **[KWW24]** Bobak T. Kiani, Jason Wang, Melanie Weber. *Hardness of Learning Neural Networks under the Manifold Hypothesis.* arXiv:2406.01461v1, 3 June 2024. https://arxiv.org/abs/2406.01461
- **[Loaiza24]** Gabriel Loaiza-Ganem, Brendan Leigh Ross, Rasa Hosseinzadeh, Anthony L. Caterini, Jesse C. Cresswell. *Deep Generative Models through the Lens of the Manifold Hypothesis: A Survey and New Connections.* Transactions on Machine Learning Research, September 2024. arXiv:2404.02954v2. https://arxiv.org/abs/2404.02954
- **[LON23]** Uzu Lim, Harald Oberhauser, Vidit Nanda. *HADES: Fast Singularity Detection with Local Measure Comparison.* arXiv:2311.04171v1, 7 November 2023. https://arxiv.org/abs/2311.04171
- **[Mathlib20]** The mathlib Community. *The Lean mathematical library.* arXiv:1910.09336v2, 16 December 2019. https://arxiv.org/abs/1910.09336
- **[NM10]** Hariharan Narayanan, Sanjoy Mitter. *Sample complexity of testing the manifold hypothesis.* Advances in Neural Information Processing Systems 23 (NIPS 2010). https://papers.nips.cc/paper_files/paper/2010/hash/8a1e808b55fde9455cb3d8857ed88389-Abstract.html
- **[Pope21]** Phillip Pope, Chen Zhu, Ahmed Abdelkader, Micah Goldblum, Tom Goldstein. *The Intrinsic Dimension of Images and Its Impact on Learning.* ICLR 2021, as stated in the arXiv record. arXiv:2104.08894v1, 18 April 2021. https://arxiv.org/abs/2104.08894
- **[RDC25]** Michael Robinson, Sourya Dey, Tony Chiang. *Token embeddings violate the manifold hypothesis.* 39th Conference on Neural Information Processing Systems (NeurIPS 2025), as stated on the paper. arXiv:2504.01002v3, 22 October 2025. https://arxiv.org/abs/2504.01002
- **[TACI26]** Alessandro Tamai. *Testing Algebraic Complete Intersections.* arXiv:2610.12288v1, 8 October 2026. https://arxiv.org/abs/2610.12288
- **[vRR23]** Julius von Rohrscheidt, Bastian Rieck. *Topological Singularity Detection at Multiple Scales.* ICML 2023, as stated in the arXiv record. arXiv:2210.00069v4, 14 June 2023. https://arxiv.org/abs/2210.00069

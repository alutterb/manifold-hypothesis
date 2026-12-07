# 05. A test on a sample, and how many samples it needs

*Covers claim 3 of the plan. The class is `coveredSets N r`, the sets that N closed balls of radius r cover. The theorems are in `lean/ManifoldHypothesis/Testing.lean` and `lean/ManifoldHypothesis/Tolerant.lean`, and the worked numbers in `lean/ManifoldHypothesis/Examples.lean`. Three facts come from other files: `FarFromAll` is defined in `Bounded.lean`, `hypothesis_coveredSets_iff` is proved there, and `Hypothesis.mono` is in `Defs.lean`. Prediction A8 of `records/predictions.md` covered a finite list of candidate sets, and it is proved as stated (`iid_exists_forall_mem_le`). The predictions were committed in `8246ada` at 01:18 UTC on 7 December 2026, and the first Lean file in `6b50087` at 01:57. The test over the whole class, the tolerant test and the worked numbers were not predicted. The tolerant test was proved in `9815a6f`, after the first review of the plan. The theorem that the covering test fails under stray mass (`exists_hypothesis_coverAccept_le`) was proved in `b9e621d`, after the plan passed, and was not predicted either.*

Chunk 04 showed that a bounded version of the hypothesis is false for some distributions. Can a sample show it? The difficulty is that the class is infinite. With K candidate sets one could check them one at a time, but there are uncountably many ways to place N balls. The key insight is that the sample itself names the candidates. If any N balls cover the sample, then N balls centred at sample points and twice as wide cover it too, and there are only finitely many of those.

## The two cases a test is asked to separate

- **The hypothesis holds.** Some member of the class has all but δ of the mass of μ within ε of it. This is the hypothesis for `coveredSets N r` at (ε, δ).
- **The hypothesis fails by a margin.** Every member of the class leaves at least η of the mass of μ farther than r + 2ε away (`FarFromAll μ N r (r + 2ε) η`, from chunk 01), with η > δ.

Between the two cases there is a gap, in the distance and in the stray mass. A test is asked for nothing in the gap. Chunk 06 shows that no test can do without the gap in the stray mass, if its two error probabilities add up to less than one.

Both cases can be put in terms of balls alone. Write ρ = r + ε. The first says that some N balls of radius ρ hold all but δ of the mass (`hypothesis_coveredSets_iff`). The second implies that no N balls of radius 2ρ hold more than 1 − η of it (`FarFromAll.measureReal_iUnion_closedBall_le`), and that is the form the tests use.

## With no stray mass: the covering test

Take δ = 0 first, so that the hypothesis asks for all of the mass.

**The test.** Accept the sample when N closed balls of radius r + ε cover it (`coverAccept N (r + ε) n`).

It never rejects a distribution for which the hypothesis holds.

**Theorem** (`covering_test_accepts`). If the hypothesis for `coveredSets N r` holds for μ at (ε, 0), the covering test accepts a sample of any size with probability 1.

If all of the mass is within ε of a set covered by N balls of radius r, then every sample point lies, with probability 1, in the N balls with the same centres and radius r + ε. So when this test rejects, the hypothesis at (ε, 0) is refuted, outside an event of probability zero.

It rejects, with high probability, a distribution that fails by a margin.

**Theorem** (`covering_test_rejects`). Let n ≥ 1, and let μ fail by a margin η at distance r + 2ε. Then the covering test accepts n independent draws from μ with probability at most n^N·(1 − η)^(n − N).

The proof has four steps.

1. If N balls of radius ρ cover the sample, then N balls of radius 2ρ centred at sample points cover it (`exists_sample_centres`). Move the centre of each ball to a sample point inside that ball. Every point the ball covered is within 2ρ of the new centre.
2. So when the test accepts, there is a choice of N of the n sample points such that all the other points are within 2ρ of the chosen ones. There are at most n^N ways to choose.
3. Fix one way. The other n − N points are independent of the N chosen ones. Once the chosen points are known, the region within 2ρ of them is a fixed set. It is the region within r + 2ε of the N balls of radius r around the chosen points, and those balls form a member of the class. Since μ fails by the margin η at distance r + 2ε, the region has mass at most 1 − η. All n − N other points land in it with probability at most (1 − η)^(n − N) (`iid_near_selected_le`).
4. Add up over the n^N ways (`iid_coverAccept_le`).

Step 1 is where the distance r + 2ε comes from. Moving the centres to sample points doubles the radius from r + ε to 2(r + ε), and a ball of that radius around a centre is the set of points within r + 2ε of the ball of radius r around the same centre.

This is a sample compression argument. [FW95] showed that "the existence of a sample compression scheme of fixed-size for a class C is sufficient to ensure that the class C is pac-learnable". When a few sample points determine the candidate, the rest of the sample tests it. Our bound is proved directly in Lean and uses no theorem from that paper.

**Theorem** (`covering_test_rejects_of_sample_size`). Let 0 < η ≤ 1 and β > 0, and let μ fail by a margin η at distance r + 2ε. If n ≥ 1, n ≥ N and

n − N ≥ (N·ln n + ln(1/β)) / η,

then the covering test accepts n independent draws from μ with probability at most β.

The dimension D of the space does not appear. The cost is set by the number of balls N, the margin η and the error β, and it grows like N·ln n/η.

**Worked numbers** (`covering_test_example`). Take N = 100 balls and η = β = 1/20. Then n = 20,000 is enough. The left side is 19,900, and the right side is (100·ln 20,000 + ln 20)·20, about 19,867. So with 20,000 samples the covering test accepts with probability at most 1/20 any distribution that leaves a twentieth of its mass farther than r + 2ε from every set covered by 100 balls of radius r. Lean checks this arithmetic.

## With stray mass: the tolerant test

Now let the hypothesis allow a stray mass δ > 0, the reading in which most of the mass is near a manifold. The covering test is then the wrong test. A distribution can spread its stray mass so thinly that no N balls catch much of it. A large sample then holds about δ·n such points, more than the balls can absorb, and the covering test rejects.

**Theorem** (`exists_hypothesis_coverAccept_le`). Let N ≥ 1 and 0 ≤ δ ≤ 1, in ℝ^D with D ≥ 1. There is a distribution that satisfies the hypothesis for `coveredSets N r` at (ε, δ) and that the covering test accepts with probability at most n^N·(1 − δ/2)^(n − N), for every n ≥ 1.

When δ > 0 that probability goes to zero as n grows. So the test has to let some of the sample stray.

**The test.** Accept the sample when N closed balls of radius r + ε cover all of it but at most k points (`tolerantAccept N (r + ε) k n`). With k = 0 this is the covering test (`tolerantAccept_zero`).

The new difficulty is that this test can err in both directions. It may reject a distribution that satisfies the hypothesis, when more than k points happen to stray. It may accept one that fails, when fewer than k points happen to fall outside. Both come down to how far a count of sample points can be from what is expected.

**Theorem** (`pi_count_ge_le`). Let B be a measurable set of mass p, and let t ≥ 0. The number of n independent draws that land in B is n·p + t or more with probability at most exp(−2t²/n).

This is Hoeffding's inequality for a count. Mathlib has the inequality for sums of independent bounded variables, and we apply it to the indicators of B.

**Theorem** (`tolerant_test_accepts`). Let the hypothesis for `coveredSets N r` hold for μ at (ε, δ), and let k ≥ n·δ. Then the tolerant test rejects n independent draws from μ with probability at most exp(−2(k − n·δ)²/n).

Fix N balls of radius r + ε that hold all but δ of the mass. The number of sample points outside them is a count with p ≤ δ, and the test rejects only if that count exceeds k.

**Theorem** (`tolerant_test_rejects`). Let N < n, let μ fail by a margin η at distance r + 2ε, and let k ≤ (n − N)·η. Then the tolerant test accepts n independent draws from μ with probability at most

n^N·exp(−2((n − N)·η − k)² / (n − N)).

The proof follows the four steps above. In step 1 the centres move to sample points as before, and the points that were outside the balls may stay outside (`exists_sample_centres_tolerant`). In step 3, each of the other n − N points falls outside the balls around the chosen points with probability at least η. The test accepts only if at most k of them do, when (n − N)·η are expected, and Hoeffding's inequality bounds that (`iid_tolerant_selected_le`).

**How many samples.** Choose k between the two expected counts, and let a ≥ 0 be the room on each side, as a fraction of the sample:

n·(δ + a) ≤ k and k + n·a ≤ (n − N)·η.

**Theorem** (`tolerant_test_accepts_of_sample_size`, `tolerant_test_rejects_of_sample_size`). Let n ≥ 1, δ ≥ 0, η ≥ 0 and β > 0, and let k and a be as above. If 2a²n ≥ ln(1/β), the tolerant test rejects with probability at most β every distribution for which the hypothesis holds at (ε, δ). If N < n and 2a²n ≥ N·ln n + ln(1/β), it accepts with probability at most β every distribution that fails by the margin η at distance r + 2ε.

Adding the two conditions on k gives 2a ≤ η − δ − N·η/n, so a is at most half of η − δ. So the number of samples grows like (N·ln n)/(2a²), which is of order N·ln n divided by the square of η − δ. With no stray mass the cost was of order N·ln n/η. The square is the price of counting. To tell a stray fraction η from a stray fraction δ, the test has to estimate a fraction to within their difference, where the covering test only had to see more stray points than its balls can absorb. Chunk 06 proves a floor with the same square, for a test whose set of accepted samples is measurable (`no_confirmation_stray_sq` in `SecondMoment.lean`). That theorem was proved after the plan passed review and was not predicted. It matches the square of η − δ. It does not match the factor N·ln n in front.

**Worked numbers** (`tolerant_test_example`). Take N = 100 balls, a stray mass δ = 1/20 allowed, a margin η = 1/4 and β = 1/20. Then n = 70,000 samples with k = 10,500, which is 15% of the sample, are enough for both errors. Here a = 9/100. The conditions read 70,000·(1/20 + 9/100) = 9,800 ≤ 10,500, and 10,500 + 6,300 = 16,800 ≤ 69,900/4 = 17,475, and 2a²n = 1,134 ≥ 100·ln 70,000 + ln 20, which is about 1,119. Lean checks this arithmetic.

## What the tests do not give

They are not algorithms. Deciding whether N balls of radius ρ cover a sample, or all of it but k points, is a search over where to put the balls. We give the number of samples and say nothing about the cost of that search.

An acceptance says little. What is proved is this: had the distribution failed by the margin η at distance r + 2ε, the test would have accepted with probability at most β. The distribution may still fail the hypothesis by less than the margin, or at a distance between ε and r + 2ε.

The gap in distance includes the ball radius r. To shrink it one has to shrink r, and for a class of manifolds a smaller r means more balls and so more samples.

## For manifolds of bounded volume and reach

Let G(d, V, τ) be the manifold class of [FMN16], and let it be contained in `coveredSets N r`, as the corollary of that paper gives for r ≤ τ and N at least C·V·(1/τ^d + 1/r^d) (cited, not re-proved in Lean; chunk 04). Every statement in this section rests on it.

- A distribution that satisfies the hypothesis for G(d, V, τ) at (ε, δ) satisfies it for the larger class (`Hypothesis.mono`). So the covering test with these N and r accepts with probability 1 a distribution whose mass is all within ε of a manifold of the class, and the tolerant test rejects one with stray mass δ with probability at most β under the conditions above. A rejection counts against the manifold version too.
- The power of both tests is against distributions that fail by a margin for the covered class. So for manifolds there is a third gap, between the class and its cover. A distribution that is far from every manifold of the class and near some set covered by N balls is not caught. The uniform distribution on a ball of radius r, the radius of the cover, is an example for the reading *on*. One ball of that radius holds it, so the covering test accepts it with probability 1, and it sits on no submanifold of lower dimension whose charts have a continuous derivative (`uniformBall_covered_not_submanifold` in `Examples.lean`, chunk 04). The test of [FMN16] has a gap of the same kind, between the bounds on volume and reach in its two cases.

## Changes after this chunk passed review

The review (`reviews/05-testing-round1.md`) passed this chunk with a score of 92 and asked for four qualifications. The chunk as it stood for that review is in commit `7a1c5db`. All four are applied above.

- The chunk said that the covering test rejects as soon as it sees one stray point. It does not, since a spare ball can be put on a stray point. The test rejects when a sample holds more stray points than the balls can absorb, and the text now says so. It also no longer reads as a statement about every distribution with stray mass.
- The chunk said that chunk 06 shows no test avoids the square. The sentence now names the theorem and its condition, a measurable set of accepted samples, says that the theorem came after the plan and was not predicted, and says what it does not match. The earlier pointer to chunk 06 now carries the condition that the two error probabilities add up to less than one.
- The room a is now bounded by an inequality that is written out.
- The last section now says that the corollary it rests on is cited and not re-proved in Lean.

Three smaller points were also taken up. The second case is now said to imply the statement about balls, which is the direction that is proved and used. The header names the commits of the two results that were not predicted and the third fact from another file. And the sentence on what an acceptance means now states what is proved.

One statement above has since been overtaken. `no_confirmation_stray_sq` no longer asks for a measurable set of accepted samples (commit `062788e`, presented for review in chunk 08).

- The section on the tolerant test still said that the covering test only had to see one stray point, which the first point above withdrew. It now says that the covering test only had to see more stray points than its balls can absorb. This correction was made in the check before the pull request, after the loop's reviews.

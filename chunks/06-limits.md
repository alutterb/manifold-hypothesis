# 06. What no test can do

*Covers claim 4 of the plan. The theorems are in `lean/ManifoldHypothesis/Testing.lean`, `Tolerant.lean`, `SecondMoment.lean` and `ClassSize.lean`, and the worked numbers in `Examples.lean`. The first theorem is prediction A9 of `records/predictions.md`, and the second is an instance of prediction A10, which is proved as stated in `mix_far_of_density`. Both were written down before any proof was tried. The predictions were committed in `8246ada` at 01:18 UTC on 7 December 2026, and the first Lean file in `6b50087` at 01:57. The bounds with stray mass were not predicted. Two of the results were proved after the plan passed review: the bound with the square of the margin in `a4b1a39`, and the bound in the size of the class in `b9e621d`.*

The tests of chunk 05 separate a distribution that satisfies a bounded version of the hypothesis from one that fails it by a margin. Can the margin be removed, so that a test rejects every distribution that fails the hypothesis at all? It cannot. The key insight is the one behind chunk 03's theorem on confirmation: a small fraction of stray mass is invisible in a sample that happens to contain none of it.

## A little extra stray mass rarely shows

**Theorem** (`iid_real_ge`). Let η ≤ 1, and let ν give every set at least 1 − η times the mass μ gives it. Then every set of samples of size n has, under n draws from ν, at least (1 − η)^n times the probability it has under n draws from μ.

Think of ν as drawing from μ with probability 1 − η and from somewhere else otherwise. All n draws come from μ with probability (1 − η)^n, and then the sample is a sample from μ.

## With no stray mass allowed

In the rest of this chunk the space is ℝ^D with D ≥ 1, and r ≥ 0 and ε ≥ 0.

**Theorem** (`exists_alternative`). Let μ be any probability distribution on ℝ^D, D ≥ 1, and 0 ≤ η ≤ 1. There is a distribution ν that gives every set at least 1 − η times the mass μ gives it, and that fails by a margin η/2 at distance ε: every set covered by N balls of radius r leaves at least η/2 of the mass of ν farther than ε away.

The distribution ν draws from μ with probability 1 − η and, with probability η, from the uniform distribution on a ball of radius (2N + 1)(r + ε) + 1. That ball is large enough that N balls of radius r + ε hold at most half of its uniform mass (chunk 04), so at least η/2 of the mass of ν is far from any member.

**Theorem** (`no_confirmation`). Let 0 < η < 1, α < 1 and β > 0. Suppose a test on samples of size n

- accepts some distribution μ with probability at least 1 − α, and
- accepts with probability at most β every distribution that fails by a margin η/2 at distance ε.

Then n ≥ ((1 − η)/η)·ln((1 − α)/β).

The proof puts the two theorems above together. The test accepts μ with probability at least 1 − α, so it accepts ν with probability at least (1 − α)(1 − η)^n. It must accept ν with probability at most β. So (1 − η)^n ≤ β/(1 − α), and solving for n gives the bound.

The theorem holds for every test. The set A of samples on which the test accepts is any set, with no assumption on how the test works. It also holds for every μ, so a test cannot buy a smaller sample by being right about one favourable distribution only. When α + β ≥ 1 the logarithm is zero or negative and the bound says nothing. That is as it should be, since the test that accepts every sample has α = 0 and β = 1.

**Worked numbers** (`no_confirmation_example`). Take α = β = 1/20 and a margin of a twentieth, which is η = 1/10 in the theorem. The bound is 9·ln 19, about 26.5, so n ≥ 27, for any number of balls N. Lean checks this.

## With stray mass allowed

The same holds when the hypothesis allows a stray mass δ. Now the test is asked to accept every distribution with stray mass at most δ, and to reject those whose stray mass is at least δ + g for every member. The number g is the margin beyond what is allowed.

**Theorem** (`no_confirmation_stray`, `no_confirmation_stray_covered`). Let N ≥ 1, δ ≥ 0, g > 0 and δ + 2g < 1, and let α < 1 and β > 0. Let ε₀ be any distance and ε₁ ≥ 0. Suppose a test on samples of size n

- accepts with probability at least 1 − α every distribution for which the hypothesis for `coveredSets N r` holds at (ε₀, δ), and
- accepts with probability at most β every distribution that fails by the margin δ + g at distance ε₁.

Then n ≥ ((1 − δ − 2g)/(2g))·ln((1 − α)/β).

The two distances ε₀ and ε₁ are not tied to each other, so a wide gap in the distance does not help. The proof builds two distributions. The first puts mass 1 − δ on one point and spreads δ uniformly over a ball so large that N balls hold little of it. It satisfies the hypothesis with stray mass δ. The second moves a further fraction of order g of the mass into the large ball, which makes it fail by the margin δ + g. The second gives every set at least 1 − 2g/(1 − δ) times the mass the first gives it, and `iid_real_ge` does the rest.

When α + β < 1, the bound grows without limit as g goes to zero. So no test confirms a bounded version of the hypothesis exactly, whatever stray mass it allows. A test with n samples cannot tell a distribution that satisfies the hypothesis from one that exceeds the allowed stray mass by an amount of order 1/n.

One condition is hidden in the words *every distribution*. The distributions these proofs build spread part of their mass over a very large ball, of radius (2N + 1)(r + ε) + 1 in the first theorem and N(r + ε₁)/g + 1 in this one. So the bounds are for a test whose guarantees cover distributions on all of ℝ^D. For a test that is promised only data in a bounded region they can fail. If one ball of the class covers the whole region, every distribution there satisfies the hypothesis, and the test that accepts every sample does the job with no samples at all. We prove no bound for data confined to a bounded region.

**Worked numbers** (`no_confirmation_stray_example`, `no_confirmation_stray_example_wide`). Take α = β = 1/20 and δ = 1/20. To tell a stray mass of 1/20 from one of 11/200, which is g = 1/200, a test needs n ≥ 277. We call this the close job. For the job of chunk 05's tolerant test, a stray mass of 1/20 against a margin of 1/4, which is g = 1/5, the bound is n ≥ 5.

## With stray mass allowed, the cost is the square of the closeness

The bound just given grows like 1/g. The tolerant test of chunk 05 uses a number of samples that grows like 1/g². When stray mass is allowed the square is the right order, at least for a test whose set of accepted samples is measurable.

The difficulty is that the argument above lets the test off too lightly. It counts only the samples in which no draw at all comes from the moved mass. The key insight is that the two distributions differ only in how often a draw is stray, a fraction δ of the time or a fraction δ + 2g, so a sample can tell them apart only by counting its stray draws. That count varies from one sample to the next by about the square root of n·δ. The two cases differ in it by 2g·n. The difference shows through the variation only when n is of order δ/g².

**Theorem** (`no_confirmation_stray_sq`, `no_confirmation_stray_sq_covered`). In the setting of the last theorem, let the set of samples on which the test accepts be measurable. Then

n ≥ ((δ + 2g)(1 − δ − 2g) / (4g²))·ln((1 − α)²/β).

The proof has three steps.

1. Write μ₀ for the first distribution of the last proof and ν for the second. Both mix the same two parts, a point and a spread-out distribution, with weight δ on the spread part for μ₀ and δ + 2g for ν. Take any measurable function f of one draw with values between 0 and 1. The square of its mean under μ₀ is at most c times the mean of f² under ν, with c = 1 + 4g²/((δ + 2g)(1 − δ − 2g)) (`sqDominated_mix`). This is the Cauchy–Schwarz inequality applied to the two weights.
2. The same holds for a function of n draws, with c^n in place of c (`SqDominated.iid`). The proof takes the draws one at a time. Averaging over all draws but the first leaves a function of the first draw, and step 1 applies to it.
3. Let f be 1 on the samples the test accepts and 0 on the others. Step 2 gives (1 − α)² ≤ c^n·β (`sample_size_ge_of_sqDominated`). Taking logarithms and using ln c ≤ c − 1 gives the bound.

The bound says something only when β < (1 − α)², so that the logarithm is positive. For δ = 0 it is ((1 − 2g)/(2g))·ln((1 − α)²/β), of the same order as the one before. For a fixed δ > 0 the factor in front grows like δ(1 − δ)/(4g²) as g goes to zero. So when stray mass is allowed and the margin beyond the allowance is small, halving that margin multiplies the floor by about four. When none is allowed it multiplies it by about two.

**Worked numbers** (`no_confirmation_stray_sq_example`). For the close job the factor in front is 0.06·0.94·10,000 = 564 and the logarithm is ln(361/20), about 2.893. So n ≥ 1,632, where the earlier bound gave 277. Lean checks this.

This theorem was proved after the plan passed review, and the plan had left the question open. It also decides a forecast. Before any proof was tried, `records/predictions.md` expected that a sample could support the bounded hypothesis only up to "a leftover fraction of the mass that shrinks about like one over the sample size". With no stray mass allowed that is the right order. The floor allows a leftover of order 1/n, and the covering test reaches one of order N·ln n/n. With stray mass allowed the forecast is wrong for a test with a measurable set of accepted samples, when β < (1 − α)². The leftover g that such a test with n samples can handle is then at least of order the square root of δ/n. For a test with no such condition, the floor we prove is still of order 1/n, which agrees with the forecast. The second review of the plan had suggested the order δ/g² and a way to prove it (`reviews/00-plan-round2.md`).

## The size of the class

None of the bounds above involves the number of balls N. One more does. Its proof is the argument of chunk 03, with a list of N points in place of a long list. It was proved after the plan passed review.

**Theorem** (`reject_le_of_covered`). Let N ≥ 1, and let R be a measurable set of samples of size n ≤ N, the samples on which a test rejects. Suppose the test rejects with probability at most α every distribution that sits on a set covered by N balls of radius r. Then for every distribution ν at all, the probability p that it rejects n draws from ν satisfies (1 − n²/N)·p ≤ α.

Draw N points from ν and write them down. One ball on each point covers the list, so picks from the list are data for which the hypothesis holds, and the test must reject them with probability at most α. But n picks from a list of N entries are all different with probability at least 1 − n²/N, and then they are n draws from ν.

So a test with n² much smaller than N rejects nothing much more often than its false alarm rate. Even a distribution that lies as far from the class as one likes is safe from it.

**Theorem** (`sq_ge_of_covered`). If such a test, on samples of any size n, rejects some distribution with probability at least 1 − β, then n² ≥ (1 − α − β)·N.

**Worked numbers** (`sq_ge_of_covered_example`). With α = β = 1/20 the bound is n² ≥ 0.9·N. That is at least 10 samples for N = 100 and at least 95 for N = 10,000.

This bound is for the covered class itself. The proof uses that any N points lie on a member, and that is false for a class of manifolds of bounded volume and reach. So unlike the bounds above it does not carry over to manifolds. It also asks that the rejection set be measurable.

## The gap between what a test needs and what our tests use

| The job, with N = 100 and both errors 1/20 | Our test uses | Floor from the margin | Floor from the size of the class |
| --- | --- | --- | --- |
| No stray mass, margin 1/20 | 20,000 samples | 27 | 10 |
| Stray mass 1/20, margin 1/4 | 70,000 samples | 5 | 10 |
| Stray mass 1/20, margin 11/200 (the close job) | 200,000,000 samples | 1,632 | 10 |

The third row's test is the tolerant test on 200,000,000 samples, of which 10,500,000 may stray (`tolerant_test_example_close`). Its floor of 1,632 is for a test whose set of accepted samples is measurable. For any test at all the floor is 277.

The last column is `sq_ge_of_covered`. It applies to the rows with stray mass too, because a test that accepts the distributions satisfying the hypothesis at (ε, δ) accepts every distribution that sits on a member (`Hypothesis.mono`). Like the floor of 1,632, it asks for a measurable set.

The two sides are far apart, and we do not know where the truth lies. Three things can be said.

The floors grow like the square root of N at most, and what our tests use grows like N·ln n. Part of that gap is real for our tests. With N points or fewer the covering test accepts every sample (`coverAccept_eq_univ_of_le`), because one ball can be put on each point. So it needs more than N samples to reject anything. Whether a different test could work with a number of samples between the square root of N and N, our theorems do not say.

With no stray mass, the two sides agree in how they depend on the margin. About 1/η samples are needed, and about N·ln n/η are enough.

With stray mass, they agree in that too, since the new floor and the tolerant test both grow like one over the square of η − δ. What separates them is a factor of order N·ln n/δ. In the third row that factor is the distance from 1,632 to 200 million. We expect, and have not proved, that much of the 1/δ comes from our use of Hoeffding's inequality, which ignores that the count of stray points varies by only about the square root of n·δ. A bound that uses that variance should bring the cost of the tolerant test to about η·N·ln n/g², and the gap to a factor of order N·ln n.

For a neighbouring problem the published answer is that the size of the class must enter, at a constant error. [NM10] study "the question of fitting a manifold with a nearly optimal least squared error", given bounds on its dimension, volume and curvature. They report: "For constant error, we prove a matching minimax lower bound on the sample complexity that shows that this dependence on intrinsic dimension, volume ... and curvature is unavoidable." That result is about fitting, where ours are about testing. We do not re-prove it or carry it over to our setting.

## Beside the published tests

Three published tests have the same outline as ours.

[FMN16] treats the manifold class G(d, V, τ) itself, with nearness measured by the mean squared distance L(M, P). Its algorithm "determines which of the following two is true (at least one must be)". In the first case some manifold in the class with volume CV and reach τ/C has L at most Cε. In the second, no manifold in the class with volume V/C and reach Cτ has L at most ε/C. Here C is a constant that depends on d. The two cases leave a gap, in the bounds on the class and in the error, and both can hold at once. The number of samples is (N_p·ln⁴(N_p/ε) + ln(1/δ))/ε², with N_p = V·(1/τ^d + 1/(ε^(d/2)·τ^(d/2))). In this formula ε and δ are that paper's symbols and not ours: ε bounds a mean squared distance, and δ is the allowed probability of a wrong answer. These formulas were read from the page of the paper, as the source ledger records. The outline is that of chunk 05: a count of covering pieces times logarithms, plus the logarithm of one over the error, divided by a power of the accuracy. The surrounding dimension is absent there too. The paper's stated aim is a sample complexity that depends on the intrinsic dimension, volume and reach "but not the “ambient” dimension".

[TACI26] does the same for a class of algebraic manifolds "of prescribed dimension, bounded degree, and bounded condition number", and its procedure "either certifies the nonexistence of such a manifold, up to a controlled relaxation of the approximation threshold, or returns a candidate". Again a bounded class and a gap.

[RDC25] build a test that is run on real data, the token embeddings of language models. It assumes a reach, and its authors read it one way only: "Failing to reject the null is uninformative", and the tests "allow us to reject the structure assumed in our null hypothesis (smooth and regular), but do not permit us to infer an alternative".

Each of these tests bounds its class. The first two leave a gap between the cases they separate, and the third is read in one direction only. Our theorems suggest a reason for each. They do not prove one, since the gap of [FMN16] is in a mean squared distance and in the bounds on its class, and our theorems treat neither. Without a bound, a test that rarely rejects when the hypothesis is true rarely rejects anything (chunks 02 and 03). Without a gap in the stray mass, no finite sample is enough for a class of the kind we treat, when the two error probabilities add up to less than one.

Compared with [FMN16], our tests are weaker in two respects and simpler in two. Their class is sets covered by balls, so when one accepts, a manifold need not be near. And they are not algorithms, where [FMN16] gives one. They are simpler because every constant is written out and because the guarantees are checked in Lean.

## For manifolds of bounded volume and reach

The bounds from the margin apply to any test of a class of manifolds that is contained in `coveredSets N r`, as the class G(d, V, τ) is by the corollary of [FMN16] (cited, not re-proved in Lean; chunk 04). The bound in the size of the class does not, as said above. A distribution that is far from every set covered by N balls is far from every manifold of the class, so a test of the manifold version has to reject the distributions that our proofs construct. The Lean statements are written for any class 𝓜 contained in `coveredSets N r` (`no_confirmation_of_subset`, `no_confirmation_stray`, `no_confirmation_stray_sq`). The last two also ask that some member of 𝓜 be non-empty.

The condition stated above matters most here. The manifolds of G(d, V, τ) lie in the unit ball, and the distributions our proofs build put mass far outside it. So these bounds are for a test of the manifold version whose guarantees cover distributions on all of ℝ^D. For a test that is promised only data in the unit ball we prove none.

## What this chunk does not say

It gives no lower bound that grows faster than the square root of N and none that grows with the dimension. The bound of order one over the square of the margin is proved only for a test with a measurable set of accepted samples, and only when stray mass is allowed. The lower bounds are about the gap in the stray mass only. Whether a test could do without the gap in the distance, accepting at ε and rejecting just beyond ε, we do not address. And every bound from the margin rests on distributions with mass far from the origin, so none of them is proved for data confined to a bounded region.

## Changes after this chunk passed review

The review (`reviews/06-limits-round1.md`) passed this chunk with a score of 92 and asked for four qualifications. The chunk as it stood for that review is in commit `1834fcb`. All four are applied above.

- The bounds from the margin rest on distributions that put mass very far from the origin. The chunk did not say so. It now does, in three places, with the radii, and it says that nothing is proved for data confined to a bounded region. This matters most for manifolds, whose class lies in the unit ball.
- The verdict on the forecast said that it is wrong when stray mass is allowed. That is proved for a test with a measurable set of accepted samples and β < (1 − α)², and the text now says so.
- The chunk said that [NM10] measure error by mean squared distance, which the ledger did not support. It now quotes the abstract's own words, which are added to the ledger, and carries the words *For constant error*.
- The comparison with [FMN16] counted one weakness and named two. It now counts two.

Five smaller points were also taken up: the symbols of the formula of [FMN16] are marked as that paper's, the last column of the table is explained, the review that suggested the square is credited, the reason offered for the published gaps is said to be an analogy, and a sentence says where we expect most of the remaining gap to come from. That last sentence is an expectation and is not proved.

Two statements above have since been overtaken by Lean results in commit `062788e`, made at 14:06 UTC on 7 December 2026 in answer to the first two points of the review. Chunk 08 presents them for review.

- `no_confirmation_stray_sq`, `no_confirmation_stray_sq_covered` and the worked case of 1,632 samples no longer ask that the set of accepted samples be measurable. The verdict on the forecast therefore holds for every test, still with β < (1 − α)².
- The three bounds from the margin now have versions for a test that is promised only data in a ball (`no_confirmation_ball`, `no_confirmation_stray_ball` and `no_confirmation_stray_sq_ball` in `Confined.lean`), under the condition that the class is small beside the ball. So the sentences above that say we prove no bound for data confined to a bounded region no longer hold as written.

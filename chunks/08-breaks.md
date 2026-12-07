# 08. Attempts to break it, where it fails, and what it explains

*Covers parts 6, 7 and 8 of the claim-first format. It presents three Lean results for review. Two were made in answer to the review of chunk 06 and committed in `062788e` at 14:06 UTC on 7 December 2026, after chunks 01 to 07 had passed. The third was made in answer to the first review of this chunk and committed in `f46f42b` and `c363a56`, at 14:35 and 14:39 UTC the same day. The new theorems are in `lean/ManifoldHypothesis/Confined.lean`, except `no_confirmation_stray_on` in `Tolerant.lean`, `no_confirmation_stray_sq_on` in `SecondMoment.lean`, and `OnSet.mix` and `onSet_dirac` in `Testing.lean`. The worked numbers are in `Examples.lean`. Five theorems that chunk 06 presented were changed and are not new. `sample_size_ge_of_sqDominated`, `no_confirmation_stray_sq`, `no_confirmation_stray_sq_covered` and `no_confirmation_stray_sq_example` lost the condition that the set of accepted samples be measurable. `no_confirmation_stray` kept its statement and is now derived from `no_confirmation_stray_on`. The proof of `no_confirmation_example`, from chunk 06, now shares an arithmetic step with a new example, and its statement is unchanged. None of the three results was predicted. Every other theorem named here was presented in chunks 01 to 07.*

## Attempts to break it

No person outside the loop has tested any claim in this write-up. Every attempt below was made inside it. Lean checked the proofs. A reviewer model, started fresh each round, read the prose against the theorems. A researcher model wrote both the proofs and the prose. A reader should weigh what follows with that in mind.

The attempts are grouped by the way the main claim could be wrong.

### A proof could be wrong

Every theorem named in this write-up is stated and proved in Lean 4 with Mathlib [Mathlib20], under `lean/`. The build fails if a proof is unfinished. A separate file, `lean/Audit.lean`, fails the build if any declaration of the project depends on an axiom beyond the three that Lean's standard library uses. At the time of writing it checks 308 declarations. The build was run and logged for every review round, and each log is saved beside its review under `reviews/`. Most reviews report that the reviewer also ran the build itself.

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
- The first version of this chunk said that for a test promised data in a ball the number of samples grows without limit as the margin in the stray mass goes to zero. The theorems behind that sentence hold only for margins at least as large as the share of the ball that the class takes up (chunk 08, round 1). A new theorem now proves the sentence for the class of all sets covered by N balls, when the ball has room for it. For a class inside that one the sentence is withdrawn.
- The same version said that we had opened no source for the method of comparing two distributions. The ledger's entry for [GPVW12] is about that method (chunk 08, round 1).
- Its summaries dropped conditions that earlier rounds had restored: ε > 0 and δ > 0 for the reading *near*, the independence of the noise, and the words *a sample can check* (chunk 08, round 1).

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

The two bounds with stray mass are now proved once, for any measurable region K, any point of K that lies on a member of 𝓜, and any distribution on K that leaves at least 1 − g of its mass farther than ε₁ from every member (`no_confirmation_stray_on`, `no_confirmation_stray_sq_on`). The point and the distribution are mixed as in chunk 06, and a mixture of two distributions on K sits on K (`OnSet.mix`, `onSet_dirac`). Taking the whole space for K, with a large ball, gives back the two theorems of chunk 06. Taking B for K, with the uniform distribution on B, gives the second part above. The first part is proved directly in the same way.

In numbers, take the unit ball of a space of 16 or more dimensions, a hundred balls, and r + ε ≤ 1/2 for the first and r + ε₁ ≤ 1/2 for the second. The share is at most 100/2^16, which is below 1/200. So two floors of chunk 06 hold for a test that is promised data in the unit ball, with both errors at 1/20 as there: 27 samples with no stray mass and a margin of a twentieth (`no_confirmation_ball_example`), and 1,632 samples for telling a stray mass of 1/20 from one of 11/200 (`no_confirmation_stray_sq_ball_example`).

**The second part stops at a fixed margin.** Write s for the share N·((r + ε₁)/R)^D. For a fixed class, ball and distance ε₁, with r + ε₁ > 0, it is a fixed positive number, and the second part is proved only for margins g ≥ s. A test that does the job for a smaller margin also does it for the margin s, so the second part gives it the floor at g = s and no more. With stray mass allowed, the second part therefore does not show that a test promised data in a ball needs more and more samples as the margin goes to zero. The first version of this chunk said that it did, and the review corrected that. The share is N times the D-th power of (r + ε₁)/R. For r + ε₁ < R it is small in a space of many dimensions, and it is still a positive number.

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

For manifolds this removes part of the objection and leaves a number we cannot give. The class G(d, V, τ) lies in the unit ball, and for r ≤ τ it is contained in the covered class with N balls, where N is the least whole number that is at least C·V·(1/τ^d + 1/r^d) (the corollary of [FMN16], cited and not re-proved in Lean). So the first theorem holds for a test of that class that is promised data in the unit ball, when N·(r + ε)^D is at most 1/2 for its first part, and, when the class has a non-empty member, at most g for its second part with ε₁ in place of ε. Then N is at most C·V·(1/τ^d + 1/r^d) + 1, so taking r equal to ε, with ε ≤ τ, the left side is at most 2^(D + 1)·C·V·ε^(D − d) + (2ε)^D, an elementary estimate that is not in Lean. So for manifolds of dimension below D the first part holds once the distance ε is small enough, and the second part holds for margins down to that same quantity. How small depends on C, which has no stated value.

### The square could hold only for well-behaved tests

Chunk 06 proved the bound with the square of the margin for a test whose set of accepted samples is measurable. The verdict on our own forecast rested on that theorem and did not carry the condition. The review asked for the condition to be added. We removed it from the theorem.

The condition was there because the proof takes the mean of the function that is one on the accepted samples and zero elsewhere, and a mean needs a measurable function. The way round is that only two distributions enter the proof. Any set A of samples lies in a measurable set T that has the same probability as A under both of them (Mathlib's `exists_measurable_superset₂`). For a set that is not measurable, probability here means the outer measure, as chunk 01 said. The test that accepts on T has the same two acceptance probabilities as the one that accepts on A, so the bound proved for T is a bound for A.

**Theorem** (`sample_size_ge_of_sqDominated`, `no_confirmation_stray_sq`, `no_confirmation_stray_sq_covered`). Let the space have dimension at least one, let r ≥ 0 and ε₁ ≥ 0, and let every member of 𝓜 be covered by N balls of radius r, with one member non-empty. Let δ ≥ 0, g > 0, δ + 2g < 1, α < 1 and β > 0. Suppose a test on samples of size n, with any set of accepted samples, accepts with probability at least 1 − α every distribution that satisfies the hypothesis for 𝓜 at distance ε₀ with stray mass δ, and accepts with probability at most β every distribution that leaves at least δ + g of its mass farther than ε₁ from every member of 𝓜. Then n ≥ ((δ + 2g)(1 − δ − 2g)/(4g²))·ln((1 − α)²/β).

The worked case follows: every test that tells a stray mass of 1/20 from one of 11/200, with both errors at 1/20, needs at least 1,632 samples (`no_confirmation_stray_sq_example`). The bound has content only when β < (1 − α)², as before.

Five of the main theorems still ask for a measurable set: `no_refutation_exact`, `no_refutation_exact_compact`, `no_refutation_of_forall_finite_subset`, `reject_le_of_covered` and `sq_ge_of_covered`. So do the lemmas behind them. The step above handles two distributions at a time, and those proofs use one distribution for each list of points. We did not find a way round that.

### The tests could owe their power to a generous margin

They do need a margin, and so does every test (`no_confirmation`, `no_confirmation_stray`). When the two error probabilities add up to less than one, the number of samples grows without limit as the margin in the stray mass goes to zero. For a test that is promised data in a ball, that is proved in two cases. With no stray mass, it holds when the class is small beside the ball (`no_confirmation_ball`). With stray mass, it holds for the class of all sets covered by N balls, when the ball has room for the separated points (`no_confirmation_stray_wide_ball`, `no_confirmation_stray_orthonormal`). With stray mass and a class inside the covered class, it is not proved for data in a ball. Nor is it shown that our tests are close to the best possible. What they use is far above the floors we prove for every test, and the table under *Where it fails* gives the numbers.

### It could all be known

Parts of it are. [RDC25] says in words that a finite sample can be fitted exactly by a manifold of high curvature. Moving finitely many points to chosen places by a change of coordinates, the step behind the theorem for compact manifolds, is a routine construction, and we claim nothing new in it. [Loaiza24] notes that a distribution on a manifold of lower dimension has no density. [KRW19] and [EED22] warn of manifolds that fill space or interweave. [AIE26] reaches the conclusion of our first claim for a different kind of data. The bounds from the margin compare two distributions that differ in a small share of their mass. Exhibiting two distributions that few samples cannot tell apart is the standard way to show that no procedure succeeds with few samples, and [GPVW12] do it through a lemma: "We will make use of the following result due to LeCam (1973)." Our bounds are of that kind. They are proved directly in Lean and do not use that lemma. In the sources we opened we did not find the statement that every distribution is near a curve, the two theorems about what a test can do when nothing is bounded, or the table as a whole. We did not search exhaustively. Every source is listed in `sources/ledger.md` with the words relied on.

### What was not tried

Two checks would threaten the claims and have not been made.

- No one outside has read the Lean statements against the prose. The reviewer model did, and it comes from the same maker as the researcher model.
- The definitions were not checked against a second, independent formalization.

## Where it fails

**Which bound is needed.** With nothing bounded the hypothesis has no content a sample can check, for curves and for compact manifolds of every dimension from 1 to D − 1. With the volume and the reach both bounded a sample can contradict it, through the cited corollary. We do not prove what happens when only one of the two is bounded. The one case we have is the length of a curve. A bound on it alone makes some samples fail (`card_sub_one_mul_le_of_length_le`).

**Other shapes.** The compact manifolds we build are all round spheres moved by a change of coordinates of the whole space, and the theorems about them are for the usual distance in ℝ^D. The Lean theorems apply to a class that contains the class of graph curves, or the class of all compact real-analytic submanifolds of some dimension from 1 to D − 1. For any other class, such as tori alone, none of the results in which the hypothesis holds applies, and neither does the result on refutation. The proof would also serve a class that contains the moved spheres, and that is not stated in Lean.

**For manifolds, the bounded rows are not checked from end to end.** Lean has no class of manifolds with bounded volume and reach. The rows for a bounded class are proved for sets covered by N balls. They reach the manifold class G(d, V, τ) of [FMN16] through a cited corollary, in three steps that each lose something.

- The number of balls N is known only up to a constant C that depends on d and has no stated value. So for a manifold class we cannot give the number of samples as a number.
- When a test accepts, a set covered by balls is near the data. A manifold need not be.
- The tests reject a distribution that is far from every set covered by the balls. A distribution that is far from every manifold of the class and near some covered set is not rejected.

**Nearness in the sense of [FMN16].** That paper measures nearness by the mean squared distance. A small mean squared distance gives nearness in our sense (`nearSet_of_meanSq_le`). The other direction is not proved, so our statements about nearness are not yet statements about that quantity.

**Data in a bounded region.** For a test that is promised data in a ball, three things are proved.

- With no stray mass, the bound from the margin holds when N balls of radius r + ε hold at most half of the ball's volume.
- With stray mass, the two bounds hold for any class inside the covered class with a member that meets the ball, when N balls of radius r + ε₁ hold at most the share g of the ball's volume. For a fixed class and ball that share is a fixed number s, so the two bounds are proved only for margins down to s, and the floor they give stops growing there.
- With stray mass, for the class of all sets covered by N balls, two larger bounds hold at every margin with δ + g ≤ 1/2, when the ball has room for 2N points that are pairwise more than 2(r + ε₁) apart.

The case that matters most for manifolds is missing. It is a class inside the covered class, with stray mass allowed and a margin below s. There we do not show that a test promised data in a ball needs more samples as the margin shrinks. When N balls of radius r cover the ball, no bound can hold for the covered class. Between the cases we prove nothing. For a manifold class the conditions involve the constant C of the cited corollary, so we cannot say for which classes they hold. The bound in the size of the class is not proved for a bounded region.

**What a test needs and what our tests use do not meet.** The numbers are for 100 balls and both errors at 1/20. Each number for the covered class is a theorem in `Examples.lean`. For a class inside it the floor of 27 is one as well (`no_confirmation_example`), and the floors of 5 and 1,632 follow from `no_confirmation_stray` and `no_confirmation_stray_sq` by the arithmetic of those examples.

| The job | Our test uses | Floor from the margin, for any class inside the covered class | Floor from the margin, for the covered class itself | Floor from the size of the class |
| --- | --- | --- | --- | --- |
| No stray mass, margin 1/20 | 20,000 samples | 27 | 56 | 10 |
| Stray mass 1/20, margin 1/4 | 70,000 samples | 5 | 14 | 10 |
| Stray mass 1/20, margin 11/200 | 200,000,000 samples | 1,632 | 6,015 | 10 |

The third column holds for every class whose members are covered by the hundred balls, a manifold class included, with a non-empty member for the last two rows, and so for the covered class as well. The fourth is proved for the class of all sets covered by the balls, in a space of dimension at least one, and it does not pass to a class inside that one (`no_confirmation_whole_space_example`, `no_confirmation_stray_whole_space_example_wide`, `no_confirmation_stray_whole_space_example`). The fifth is for the covered class too. In all three columns the test is promised nothing about the data.

The floors of 27 and 1,632 also hold for a test that is promised data in the unit ball of a space of 16 or more dimensions, when r + ε ≤ 1/2 for the first and r + ε₁ ≤ 1/2 for the second, where ε and ε₁ are the distances beyond which those theorems count mass as far, the second for a class with a member that meets the ball. The floor of 6,015 also holds for a test that is promised data in the unit ball of a space of 100 or more dimensions whose distance comes from an inner product, when r + ε₁ ≤ 1/2 (`no_confirmation_stray_orthonormal_example`).

What our tests use grows like N·ln n. The floors grow at most like the square root of N, and the floor that grows with N is proved for the covered class only, for a test whose set of rejected samples is measurable. With stray mass allowed, the floor and our test agree in how they grow as the margin shrinks, and differ by a factor of order N·ln n/δ.

**The gap in distance.** The tests accept at distance ε and reject only at distance r + 2ε. The gap includes the radius of the balls. For a manifold class a smaller radius means more balls and more samples.

**The tests are rules, not algorithms.** Deciding whether N balls cover a sample is a search, and we say nothing about its cost. A test here is a fixed rule with no random numbers of its own. Five of the main theorems also ask that the set of samples on which the test rejects be measurable (`no_refutation_exact`, `no_refutation_exact_compact`, `no_refutation_of_forall_finite_subset`, `reject_le_of_covered`, `sq_ge_of_covered`).

**Two forecasts missed.** The answer we expected before any proof said that a sample could support the bounded hypothesis up to a leftover fraction that shrinks about like one over the sample size. With stray mass allowed that is wrong, and the leftover shrinks no faster than about one over the square root of the sample size (`no_confirmation_stray_sq`, when β < (1 − α)²). The forecast about the main result of [FMN16], B1 in `records/predictions.md`, used words that fit the source on one reading and miss it on another.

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

## Changes after this chunk passed review

The text reviewed in round 2 is commit `85ef108`, and the review is `reviews/08-breaks-round2.md`, with a score of 91. The review found nothing wrong and asked for six qualifications. All six were applied above.

- In *What it explains*, the sentence on `no_refutation_exact` now carries the condition that the set of rejected samples is measurable.
- The two passages on tori said that nothing is proved for such a class. Two results do not depend on the class, and the passages now say which results fail to apply.
- Under *Data in a bounded region*, the sentence that no bound can hold when the balls cover the ball now says that this is for the covered class.
- *Far above what any test needs* became *far above the floors we prove for every test*, since we do not prove that our tests are wasteful.
- *It can make failure by a margin unlikely* became *it rarely accepts a distribution that fails by a margin*, which is what is proved.
- The header named chunk 05 as the place where `no_confirmation_example` was presented. It was chunk 06.

The review also pointed out that a test which is right about every distribution is right about those on a wide ball, so that for the covered class the larger floors hold for a test that is promised nothing. That is now a theorem, `no_confirmation_stray_whole_space`, with three worked numbers, committed in `ef82ae4` at 14:57 UTC on 7 December 2026. The sentences that cite it, the fourth column of the table, and the paragraph below the table were added after the review. The count of declarations in the audit went from 302 to 308. None of this was part of the reviewed text. Chunk 09 presents the new theorem and its numbers for review.

- Several sentences dropped a condition of their theorems. The two bounds with stray mass for data in a ball, and the floors of 5 and 1,632 for a class inside the covered class, now carry the condition that a member of the class is non-empty or meets the ball. This correction was made in the check before the pull request, after the loop's reviews.
- The text said that each number of the table is a theorem in `Examples.lean`. For a class inside the covered class, the floors of 5 and 1,632 follow from the general theorems by the arithmetic of those examples, and the text now says so. This correction was made in the check before the pull request, after the loop's reviews.
- The condition for the bounds to reach G(d, V, τ) used C·V·(1/τ^d + 1/r^d) as a number of balls, which need not be a whole number. It now uses the least whole number N at least that large, and the estimate is corrected to 2^(D + 1)·C·V·ε^(D − d) + (2ε)^D. The conclusion is unchanged. This correction was made in the check before the pull request, after the loop's reviews.
- Two sentences on the floors of 27 and 1,632 for data in the unit ball gave the condition r + ε ≤ 1/2 for both. The second floor needs r + ε₁ ≤ 1/2, and both sentences now say so. This correction was made in the check before the pull request, after the loop's reviews.

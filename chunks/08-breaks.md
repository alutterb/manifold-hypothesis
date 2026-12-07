# 08. Attempts to break it, where it fails, and what it explains

*Covers parts 6, 7 and 8 of the claim-first format. It presents two Lean results for review, both made in answer to the review of chunk 06 and committed in `062788e` at 14:06 UTC on 7 December 2026, after chunks 01 to 07 had passed. The new theorems are in `lean/ManifoldHypothesis/Confined.lean`, except `no_confirmation_stray_on` in `Tolerant.lean`, `no_confirmation_stray_sq_on` and `sample_size_ge_of_sqDominated` in `SecondMoment.lean`, and `OnSet.mix` and `onSet_dirac` in `Testing.lean`. The worked numbers are in `Examples.lean`. Neither result was predicted. Every other theorem named here was presented in chunks 01 to 07.*

## Attempts to break it

No person outside the loop has tested any claim in this write-up. Every attempt below was made inside it. Lean checked the proofs. A reviewer model, started fresh each round, read the prose against the theorems. A researcher model wrote both the proofs and the prose. A reader should weigh what follows with that in mind.

The attempts are grouped by the way the main claim could be wrong.

### A proof could be wrong

Every theorem named in this write-up is stated and proved in Lean 4 with Mathlib [Mathlib20], under `lean/`. The build fails if a proof is unfinished. A separate file, `lean/Audit.lean`, fails the build if any declaration of the project depends on an axiom beyond the three that Lean's standard library uses. At the time of writing it checks 278 declarations. The build was run and logged for every review round, and each log is saved beside its review under `reviews/`. Most reviews report that the reviewer also ran the build itself.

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
- Chunk 06 did not say that its bounds from the margin compare the hypothesis with distributions that put mass very far from the origin, so that they say nothing about a test that is promised data in a bounded region (chunk 06, round 1). This was the most serious point of any review. The text was first narrowed. Then new theorems removed most of the restriction. They are presented below, under *The bounds from the margin could lean on data far away*.
- Chunk 06 said that our forecast of the rate is wrong when stray mass is allowed. The theorem behind that asked for a measurable set of accepted samples, and the sentence did not (chunk 06, round 1). The condition has since been removed from the theorem. That is presented below, under *The square could hold only for well-behaved tests*.
- Chunk 06 said that [NM10] measure error by a mean squared distance, which the ledger did not show (chunk 06, round 1). The text now quotes the paper's abstract.
- Chunk 07 summed up its theorem on the reading *near* without the conditions ε > 0 and δ > 0 (chunk 07, round 1).

Before any proof was tried we forecast that this would happen: in at least one round the reviewer would mark as wrong a sentence that claims more than its theorem (C1 in `records/predictions.md`). It happened in the first round.

### The class with nothing bounded could be too generous

If the class allowed wild sets, the claim that every sample lies on a member would be cheap. We prove it for two classes, and both are small. The first is the graph curves. They are real-analytic, never cross themselves, have a closed image, and are submanifolds in the sense of [FMN16] with a single chart. Such a curve has dimension one and is not compact, and a reader may hold that the hypothesis means a compact manifold, or one of a given dimension. The second class answers that. Its members are compact real-analytic submanifolds of any chosen dimension d with 1 ≤ d < D, each of them a round sphere moved by a change of coordinates of the whole space (`exists_compactSubmanifold_through_finite`).

The hypothesis gets easier as the class grows (`Hypothesis.mono`). So the two results in which it holds, for every sample and for every distribution, pass to any class that contains one of these two. A result in which it fails does not pass upward. The one we have, for a distribution with a density, is proved separately for a much larger class: every countable union of differentiable images of lower-dimensional spaces (`not_onSet_iUnion_image`).

The objection that remains is about shape. A reader may hold that the hypothesis means manifolds of some other kind only, such as tori. For a class that contains neither our curves nor our moved spheres, we prove nothing.

### Nobody may hold the version with nothing bounded

Claims about it would then answer a position no one takes. What can be checked is how the hypothesis is stated. The four statements quoted at the start of the write-up, from [BCV13], [Brown23], [KWW24] and [vRR23], carry no bound. Against that, [RDC25] describes the hypothesis that papers assume as one about "a low curvature manifold without boundary", and low curvature is a bound. So some users have one in mind. The write-up shows that the statements are made without a bound, and what follows when they are read as made. It cannot show what their authors meant.

### The stand-in class could be doing the work

Sets covered by balls are not manifolds. The results in which the hypothesis fails pass to any class of manifolds inside the covered class (`Hypothesis.mono`). The results in which it holds do not pass, and the uniform distribution on a ball shows it (`uniformBall_covered_not_submanifold`). The step from the covered class to the manifold class of [FMN16] rests on a corollary of that paper, which we cite and do not re-prove, and its constant has no stated value.

### The bounds from the margin could lean on data far away

They did. Each of the three bounds from the margin compares two distributions. One satisfies the hypothesis. The other has part of its mass moved onto a ball so large that the members of the class catch almost none of it. The radius of that ball is (2N + 1)(r + ε) + 1 in the first proof and N(r + ε₁)/g + 1 in the other two. A test that is promised data in a bounded region never meets the second distribution, so the theorems said nothing about such a test. And the manifolds of G(d, V, τ) lie in the unit ball.

The proofs never used that the ball is large. They used a distribution that the whole class misses, and a large ball is one way to get one. A ball of any size will do when the class is small beside it. In a space of dimension D, the points within ε of a set covered by N balls of radius r make up at most the share N·((r + ε)/R)^D of the volume of a ball of radius R (`uniformBall_cthickening_le` in `Spread.lean`). When that share is at most g, the uniform distribution on the ball leaves at least 1 − g of its mass farther than ε from every such set (`uniformBall_far`). It also sits on the ball (`onSet_uniformBall`).

**Theorem** (`no_confirmation_ball`, `no_confirmation_stray_ball`, `no_confirmation_stray_sq_ball`, in `Confined.lean`). Let the space have dimension D. Let R > 0 and r ≥ 0, let every member of 𝓜 be covered by N balls of radius r, and write B for the closed ball of radius R about the origin. Let α < 1 and β > 0.

1. Let ε ≥ 0, 0 < η < 1 and N·((r + ε)/R)^D ≤ 1/2. Suppose a test on samples of size n accepts some distribution on B with probability at least 1 − α, and accepts with probability at most β every distribution on B that leaves at least η/2 of its mass farther than ε from every member of 𝓜. Then n ≥ ((1 − η)/η)·ln((1 − α)/β).
2. Let ε₁ ≥ 0, δ ≥ 0, g > 0, δ + 2g < 1 and N·((r + ε₁)/R)^D ≤ g, and let some member of 𝓜 have a point in B. Suppose a test on samples of size n accepts with probability at least 1 − α every distribution on B that satisfies the hypothesis for 𝓜 at distance ε₀ with stray mass δ, and accepts with probability at most β every distribution on B that leaves at least δ + g of its mass farther than ε₁ from every member of 𝓜. Then n ≥ ((1 − δ − 2g)/(2g))·ln((1 − α)/β), and n ≥ ((δ + 2g)(1 − δ − 2g)/(4g²))·ln((1 − α)²/β).

The right-hand sides are those of `no_confirmation`, `no_confirmation_stray` and `no_confirmation_stray_sq`. Only the tests have changed. They are asked to be right about distributions on B and about no others.

The two bounds with stray mass are now proved once, for any measurable region K, any point of K that lies on a member of 𝓜, and any distribution on K that leaves at least 1 − g of its mass farther than ε₁ from every member (`no_confirmation_stray_on`, `no_confirmation_stray_sq_on`). The point and the distribution are mixed as in chunk 06, and a mixture of two distributions on K sits on K (`OnSet.mix`, `onSet_dirac`). Taking the whole space for K, with a large ball, gives back the two theorems of chunk 06. Taking B for K, with the uniform distribution on B, gives the second part above. The first part is proved directly in the same way.

In numbers, take the unit ball of a space of 16 or more dimensions, a hundred balls, and r + ε ≤ 1/2. The share is at most 100/2^16, which is below 1/200. So two floors of chunk 06 hold for a test that is promised data in the unit ball, with both errors at 1/20 as there: 27 samples with no stray mass and a margin of a twentieth (`no_confirmation_ball_example`), and 1,632 samples for telling a stray mass of 1/20 from one of 11/200 (`no_confirmation_stray_sq_ball_example`).

Some condition on the class is needed. If N balls of radius r cover the region, every distribution on it satisfies the hypothesis for the covered class, and none fails by a margin (`hypothesis_coveredSets_of_onSet`, `not_farFromAll_of_onSet`). The test that accepts every sample is then never wrong, with any number of samples. Between the two cases, where the class takes up more than the share g of the ball and does not cover it, we prove nothing.

For manifolds this removes most of the objection and leaves a number we cannot give. The class G(d, V, τ) lies in the unit ball, and for r ≤ τ it is contained in the covered class with N = C·V·(1/τ^d + 1/r^d) balls (the corollary of [FMN16], cited and not re-proved in Lean). So the bounds hold for a test of that class that is promised data in the unit ball, when C·V·(1/τ^d + 1/r^d)·(r + ε)^D is at most 1/2 for the first, and at most g for the other two with ε₁ in place of ε. Taking r equal to ε, with ε ≤ τ, the left side is at most 2^(D + 1)·C·V·ε^(D − d), an elementary estimate that is not in Lean. So for manifolds of dimension below D the bounds hold once the distance ε is small enough. How small depends on C, which has no stated value.

### The square could hold only for well-behaved tests

Chunk 06 proved the bound with the square of the margin for a test whose set of accepted samples is measurable. The verdict on our own forecast rested on that theorem and did not carry the condition. The review asked for the condition to be added. We removed it from the theorem.

The condition was there because the proof takes the mean of the function that is one on the accepted samples and zero elsewhere, and a mean needs a measurable function. The way round is that only two distributions enter the proof. Any set A of samples lies in a measurable set T that has the same probability as A under both of them (Mathlib's `exists_measurable_superset₂`). For a set that is not measurable, probability here means the outer measure, as chunk 01 said. The test that accepts on T has the same two acceptance probabilities as the one that accepts on A, so the bound proved for T is a bound for A.

**Theorem** (`sample_size_ge_of_sqDominated`, `no_confirmation_stray_sq`, `no_confirmation_stray_sq_covered`). Let the space have dimension at least one, let r ≥ 0 and ε₁ ≥ 0, and let every member of 𝓜 be covered by N balls of radius r, with one member non-empty. Let δ ≥ 0, g > 0, δ + 2g < 1, α < 1 and β > 0. Suppose a test on samples of size n, with any set of accepted samples, accepts with probability at least 1 − α every distribution that satisfies the hypothesis for 𝓜 at distance ε₀ with stray mass δ, and accepts with probability at most β every distribution that leaves at least δ + g of its mass farther than ε₁ from every member of 𝓜. Then n ≥ ((δ + 2g)(1 − δ − 2g)/(4g²))·ln((1 − α)²/β).

The worked case follows: every test that tells a stray mass of 1/20 from one of 11/200, with both errors at 1/20, needs at least 1,632 samples (`no_confirmation_stray_sq_example`). The bound has content only when β < (1 − α)², as before.

Four theorems still ask for a measurable set: `no_refutation_exact`, `no_refutation_exact_compact`, `reject_le_of_covered` and `sq_ge_of_covered`. The step above handles two distributions at a time, and those proofs use one distribution for each list of points. We did not find a way round that.

### The tests could owe their power to a generous margin

They do need a margin, and so does every test (`no_confirmation`, `no_confirmation_stray`). When the two error probabilities add up to less than one, the number of samples grows without limit as the margin in the stray mass goes to zero. The same holds for a test that is promised data in a ball, when the class is small beside the ball (`no_confirmation_ball`, `no_confirmation_stray_ball`). What is not shown is that our tests are close to the best possible. What they use is far above what any test needs, and the table under *Where it fails* gives the numbers.

### It could all be known

Parts of it are. [RDC25] says in words that a finite sample can be fitted exactly by a manifold of high curvature. Moving finitely many points to chosen places by a change of coordinates, the step behind the theorem for compact manifolds, is a routine construction, and we claim nothing new in it. [Loaiza24] notes that a distribution on a manifold of lower dimension has no density. [KRW19] and [EED22] warn of manifolds that fill space or interweave. [AIE26] reaches the conclusion of our first claim for a different kind of data. The bounds from the margin compare two distributions that differ in a small share of their mass, which is a common way to bound a test from below. We opened no source for the method and cite none. In the sources we opened we did not find the statement that every distribution is near a curve, the two theorems about what a test can do when nothing is bounded, or the table as a whole. We did not search exhaustively. Every source is listed in `sources/ledger.md` with the words relied on.

### What was not tried

Two checks would threaten the claims and have not been made.

- No one outside has read the Lean statements against the prose. The reviewer model did, and it comes from the same maker as the researcher model.
- The definitions were not checked against a second, independent formalization.

## Where it fails

**Which bound is needed.** With nothing bounded the hypothesis has no content, for curves and for compact manifolds of every dimension below D. With the volume and the reach both bounded it has content, through the cited corollary. We do not prove what happens when only one of the two is bounded. The one case we have is the length of a curve. A bound on it alone makes some samples fail (`card_sub_one_mul_le_of_length_le`).

**Other shapes.** The compact manifolds we build are all round spheres moved by a change of coordinates of the whole space, and the theorems about them are for the usual distance in ℝ^D. For a class that contains neither those nor the graph curves, nothing is proved.

**For manifolds, the bounded rows are not checked from end to end.** Lean has no class of manifolds with bounded volume and reach. The rows for a bounded class are proved for sets covered by N balls. They reach the manifold class G(d, V, τ) of [FMN16] through a cited corollary, in three steps that each lose something.

- The number of balls N is known only up to a constant C that depends on d and has no stated value. So for a manifold class we cannot give the number of samples as a number.
- When a test accepts, a set covered by balls is near the data. A manifold need not be.
- The tests reject a distribution that is far from every set covered by the balls. A distribution that is far from every manifold of the class and near some covered set is not rejected.

**Nearness in the sense of [FMN16].** That paper measures nearness by the mean squared distance. A small mean squared distance gives nearness in our sense (`nearSet_of_meanSq_le`). The other direction is not proved, so our statements about nearness are not yet statements about that quantity.

**Data in a bounded region.** For a test that is promised data in a ball, the bounds from the margin are proved when N balls of radius r + ε hold at most a small share of the ball's volume: a half for the first bound, and g for the two with stray mass. When N balls of radius r cover the ball, no bound can hold. In between we prove nothing. For a manifold class the condition involves the constant C of the cited corollary, so we cannot say for which classes it holds. The bound in the size of the class is not proved for a bounded region.

**What a test needs and what our tests use do not meet.** The numbers are for 100 balls and both errors at 1/20, and each is a theorem in `Examples.lean`.

| The job | Our test uses | Floor from the margin | Floor from the size of the class |
| --- | --- | --- | --- |
| No stray mass, margin 1/20 | 20,000 samples | 27 | 10 |
| Stray mass 1/20, margin 1/4 | 70,000 samples | 5 | 10 |
| Stray mass 1/20, margin 11/200 | 200,000,000 samples | 1,632 | 10 |

The floors of 27 and 1,632 also hold for a test that is promised data in the unit ball of a space of 16 or more dimensions, when r + ε ≤ 1/2.

What our tests use grows like N·ln n. The floors grow at most like the square root of N, and the floor that grows with N is proved for the covered class only, for a test whose set of rejected samples is measurable. With stray mass allowed, the floor and our test agree in how they grow as the margin shrinks, and differ by a factor of order N·ln n/δ.

**The gap in distance.** The tests accept at distance ε and reject only at distance r + 2ε. The gap includes the radius of the balls. For a manifold class a smaller radius means more balls and more samples.

**The tests are rules, not algorithms.** Deciding whether N balls cover a sample is a search, and we say nothing about its cost. A test here is a fixed rule with no random numbers of its own. Four theorems also ask that the set of samples on which the test rejects be measurable (`no_refutation_exact`, `no_refutation_exact_compact`, `reject_le_of_covered`, `sq_ge_of_covered`).

**Two forecasts missed.** The answer we expected before any proof said that a sample could support the bounded hypothesis up to a leftover fraction that shrinks about like one over the sample size. With stray mass allowed that is wrong, and the leftover shrinks no faster than about one over the square root of the sample size (`no_confirmation_stray_sq`, when β < (1 − α)²). The forecast about the main result of [FMN16], B1 in `records/predictions.md`, used words that fit the source on one reading and miss it on another.

**No dataset.** The write-up is theory. It does not say whether images, or the embeddings of a model, satisfy a bounded version of the hypothesis for any given number of balls, radius, distance and stray mass.

## What this explains and retires

### What it explains

**Why every test with a guarantee bounds its class.** [FMN16] bounds volume and reach. [TACI26] bounds degree and condition number. [RDC25] assumes a reach. The guarantee of [LON23] holds "when n is large enough", with constants that depend on the manifold. With nothing bounded, the reading *near* is true of every distribution (`hypothesis_graphCurves`, `hypothesis_compactSubmanifolds`), and for the reading *on*, a test that rarely rejects when the hypothesis is true rarely rejects anything (`no_refutation_exact`). So a test that keeps its false alarms rare and still rejects something has to assume a bound.

**Why those tests leave a gap or are read one way.** [FMN16] chooses between two cases that leave a gap. [TACI26] certifies that no manifold fits "up to a controlled relaxation of the approximation threshold". The authors of [RDC25] write that "Failing to reject the null is uninformative". No test separates the two cases without a gap in the stray mass, for a class of the kind we treat and error probabilities that add up to less than one (`no_confirmation_stray`).

**Why the statistics literature assumes a reach.** [KRW19] impose conditions "to avoid pathological cases, such as space-filling manifolds". Our theorems say what happens without such conditions. A curve, or a compact manifold of any dimension below D, comes within any distance of all but any fraction of any distribution (`hypothesis_graphCurves`, `hypothesis_compactSubmanifolds`).

**What an estimate of intrinsic dimension can show.** [Pope21] find that image datasets "have very low intrinsic dimension relative to the high number of pixels", and they add a caution: "we cannot be sure if the dataset actually resembles a sampling of points on or near a manifold". [Loaiza24] report that such works "provide explicit evidence supporting the manifold hypothesis". Our first claim sharpens the caution. With nothing bounded, every sample lies on a curve and on a compact manifold of each dimension below D, so no measurement on a sample can count for or against that version. A low estimate can be evidence for a version with a bound, and the bound has to be stated for the evidence to mean something.

**A result of the same kind for learning.** [KWW24] study learning under the hypothesis and find that it "is hard under input manifolds of bounded curvature", while "additional assumptions on the volume of the data manifold alleviate these fundamental limitations". There, as here, what is bounded decides the answer.

### What it retires

- The hypothesis with nothing bounded, as a claim that a sample could contradict. Read as *the sample lies on or near a manifold*, or as *the distribution is near a manifold*, it is true of everything, for any class that contains the graph curves or the compact manifolds we build.
- The reading *on a manifold* for measured data. Noise with a density, however small, gives the data a density, and then they sit on no submanifold of lower dimension whose charts have a continuous derivative (`not_onSet_isSubmanifold_of_noise`).
- The hope of confirming a manifold hypothesis exactly from a sample. A test can reject a bounded version, and it can make failure by a margin unlikely.

It does not retire the bounded versions or the tests built for them. Those are the versions with content, and [FMN16] is a test of one.

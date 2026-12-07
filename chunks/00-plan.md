# Plan: which manifold hypothesis can be proved, refuted or tested

## The question

The author's question: "Can we set an auto research loop to try to prove or disprove the manifold hypothesis?"

The manifold hypothesis says that real data lie on or near a low-dimensional manifold. One widely cited statement is that real-world data in high-dimensional spaces "are expected to concentrate in the vicinity of a manifold M of much lower dimensionality" [BCV13]. This is a claim about data, so no proof can settle it for all data. The author was told this and chose a loop with theory only, in these words: "Formalise a precise version and prove or disprove it under stated assumptions about the data (for example, how many samples a test needs), Lean-verified. No experiments."

The difficulty is that the sentence leaves three things open. It does not say what the data are: the finite sample in hand, or the probability distribution the sample was drawn from. It does not say what lying on or near a manifold means. And it does not say which manifolds are allowed. Each way of closing the three gives a different statement, and the statements do not have the same answer.

## The one idea

The key insight is that one of the three choices decides almost everything: whether anything about the manifold is bounded. By a bound we mean a limit on how large the manifold is and how sharply it bends, such as a largest volume and a smallest radius of curvature.

With no bound, a manifold may be a curve long and winding enough to visit any finite set of points. Then the hypothesis holds for every sample, so it tells us nothing about the sample. For the distribution behind the sample there are two cases. Read as *near*, the hypothesis again holds for every distribution. Read as *on*, it is false for every distribution that has a density and true for some others, and no test can tell which, however many samples it is given.

With a bound, the hypothesis is a property that some distributions have and others lack. A test on a sample can then tell a distribution that has it from one that misses it by a margin, and we can say how many samples that takes. No test can do this without a margin. The notes under Table 1 say what the margin is measured against.

Table 1 is the display the paper will be built around. Behind each cell is a theorem checked in Lean, and the paper's version will name the theorem in each cell. The notes under the table say where a cell rests on more than Lean.

| Reading of the hypothesis | For the sample in hand | For the distribution the sample came from |
| --- | --- | --- |
| On a manifold, nothing bounded | True of every sample | False when there is a density. In general, no test refutes or confirms it at any sample size |
| Near a manifold, nothing bounded | True of every sample | True of every distribution |
| On a manifold from a bounded class | True of some samples and false of others | False when there is a density. Otherwise as in the row below |
| Near a manifold from a bounded class | True of some samples and false of others | True of some distributions and false of others. A test tells the two kinds apart when the second kind fails by a margin, from a stated number of samples. No test does so without a margin |

Five notes say exactly what the cells claim.

- **The space.** The data are in ℝ^D with D ≥ 2, so that a curve has lower dimension than the space. The entries that say *true of every sample* and *true of every distribution* also hold for D = 1, where the curve is the whole line and they say nothing.
- **Rows 1 and 2.** The manifold is a curve from the class with nothing bounded, defined below. *Near* means that all but a stray fraction δ of the mass is within a distance ε. Row 2 holds for every ε > 0 and δ > 0, and with δ = 0 when the mass sits on a closed and bounded set.
- **The entry about densities.** It is about submanifolds of dimension below D, and for them it needs no bound. It is false for the stand-in class of rows 3 and 4: one ball covers a ball, and the uniform distribution on a ball has a density.
- **Rows 3 and 4.** The Lean statements are about sets covered by a fixed number N of balls of radius r. They reach manifolds of bounded volume and bending only through claim 5, which rests on a published result that is not checked in Lean. So for manifolds these two rows are not machine-checked from end to end. For manifolds there is also a third gap, between the class and its cover. The tests reject a distribution only when it is far from every set covered by the N balls. A distribution that is far from every manifold of the class and near some set covered by the balls is not caught. The uniform distribution on a ball is an example for the reading *on*: one ball covers it, so the covering test accepts it with probability 1, and it sits on no submanifold of lower dimension (`uniformBall_covered_not_submanifold`). [FMN16] has a gap of this kind too, between the bounds on volume and reach in its two cases.
- **The tests in row 4.** A test is asked to accept a distribution that has all but δ of its mass within ε of a member, and to reject one for which every member leaves at least η of the mass farther than r + 2ε away, with η > δ. The two cases leave a gap in the distance, ε against r + 2ε, and in the stray mass, δ against η. With δ = 0 the test never rejects a distribution of the first kind, and about (N ln n + ln(1/β))/η samples are enough for an error of at most β on the second kind. With δ > 0 the test errs on both kinds, and about (N ln n + ln(1/β))/(2a²) samples are enough, where a is a little under half of η − δ. No test of any kind works without a margin: if its two error probabilities add up to less than one, the number of samples it needs grows without limit as η − δ goes to zero.

Several facts in this table are already in print in some form, and the paper will say so where each appears. That any finite sample lies on a manifold is noted in [RDC25]: "Classical Lagrange interpolation asserts that any finite sample of points can be fit exactly by a manifold." That a distribution on a lower-dimensional manifold has no density is noted in [Loaiza24]. Tests with guarantees for a bounded class are the subject of [FMN16]. The idea behind row 2 is stated informally in the statistics literature, as a reason to impose bounds: [KRW19] set conditions on their class to avoid "pathological cases, such as space-filling manifolds", and [EED22] warn of a curve "so interwoven that it looks as a d-dimensional manifold". The closest result we found is [AIE26], dated two weeks before this work. It concludes that the hypothesis does not constrain a finite set of distances measured inside the manifold unless the candidate manifolds satisfy further conditions. Our data are of another kind: points, or a distribution, in the surrounding space.

What we add is the table as a whole with a Lean theorem behind every cell, the statement that every distribution is near a curve, the two statements that no test decides the exact reading, and sample sizes with every constant written out. We did not find those statements in the sources we opened. We did not search exhaustively.

## Terms

Short versions. Chunk 01 gives the full ones with their Lean definitions.

- **Space.** Data are points of ℝ^D. In Lean this is a finite-dimensional real normed space `E`.
- **Distribution and sample.** A distribution μ is a probability measure on ℝ^D, the law of one data point. A sample of size n is n independent draws from μ. Its law is the product measure `iid μ n`.
- **On.** μ sits on a set M when the points outside M have mass zero (`OnSet μ M`).
- **Near.** μ is near M at distance ε with stray mass δ when the points farther than ε from M have mass at most δ (`NearSet μ M ε δ`).
- **The hypothesis for a class.** Given a class 𝓜 of sets, a distance ε and a stray mass δ, the hypothesis holds for μ when μ is near some member of 𝓜 (`Hypothesis 𝓜 μ ε δ`). With ε = 0 and δ = 0 and a closed set this is the reading *on* (`nearSet_zero_zero_iff`).
- **Submanifold.** A closed set that a chart straightens near each point: the chart is a smooth change of coordinates near the point, with a smooth inverse, that carries the set onto a piece of a d-dimensional flat (`IsSubmanifold`). This is Definition 3 of [FMN16], with the word chart spelled out as a map that has an inverse of the same smoothness.
- **The class with nothing bounded.** Smooth curves that are graphs over a line: a real-analytic map γ from the real line into ℝ^D for which some linear function ℓ reads the parameter back, ℓ(γ(t)) = t (`IsGraphCurve`, `graphCurves`). Such a curve never crosses itself, has no end and no boundary, and is a closed set. It is a one-dimensional submanifold in the sense above, with one chart for the whole space (`IsGraphCurve.isSubmanifold`). Every such curve is infinitely long. Nothing limits how much of it lies in a bounded region, or how sharply it bends. It has dimension one, the lowest a manifold can have without being a set of isolated points.
- **The bounded class.** Sets that N closed balls of radius r cover (`CoveredBy`, `coveredSets N r`). We use it because a manifold of bounded volume and bending has such a cover, with N set by the bounds. That fact is Corollary 6 of [FMN16], which we cite and do not re-prove in Lean. It is stated for the class that paper studies: submanifolds of the unit ball, without boundary, with two continuous derivatives, of dimension d, volume at most V and reach at least τ. The reach is how that class bounds the bending: the largest distance τ such that every point closer than τ to the manifold has a unique nearest point on it. When we speak of manifolds of bounded volume and reach we mean that class, and no wider one.
- **Test.** A rule that looks at a sample and answers yes or no. In Lean it is the set A of samples on which it answers yes, so `iid μ n A` is the probability that it accepts. One theorem, the first half of claim 1 (d), needs this set to be measurable. The others hold for any set.
- **Failing by a margin.** μ fails a bounded version by a margin η at distance ε when every member of the class leaves at least η of the mass farther than ε away (`FarFromAll`).

## Claims

| # | Claim | Evidence | What would show it false | Where it stands |
| --- | --- | --- | --- | --- |
| 1 | With nothing bounded, the hypothesis is either settled before any data are seen or out of reach of any data. (a) Every finite sample in ℝ^D, D ≥ 1, lies on a smooth curve that is a graph over a line. (b) Every distribution has all but δ of its mass within ε of such a curve, for every ε > 0 and δ > 0, and with δ = 0 when its mass sits on a closed and bounded set. (c) For D ≥ 2, no distribution with a density sits on a submanifold of lower dimension, on such a curve, or on countably many differentiable images of lower-dimensional spaces. Adding independent noise that has a density to any data gives a distribution with a density. A distribution with finitely many values always sits on such a curve. (d) A test with a measurable rejection set that rejects with probability at most α whenever the distribution sits on such a curve rejects every distribution with probability at most α. A test that accepts one distribution with probability at least 1 − α accepts, with probability at least 1 − α′ for any α′ > α, a distribution that sits on no set of volume zero. | Lean: (a) `exists_graphCurve_through_finite`; (b) `hypothesis_graphCurves`, `hypothesis_graphCurves_of_compact`; (c) `not_onSet_of_isSubmanifold`, `not_onSet_graphCurve`, `not_hypothesis_graphCurves_zero`, `not_onSet_iUnion_image`, `conv_absolutelyContinuous_vol`, `not_onSet_of_noise`, `onSet_graphCurve_of_finite`; (d) `no_refutation_exact`, `no_confirmation_exact` | A Lean statement that does not say what the prose says. A version of the hypothesis in use that has no bound and that our curves do not meet. They are one-dimensional and not compact, so a version that asks for a compact manifold, or for a prescribed dimension of two or more, with nothing else bounded, is outside what is proved. | Proved. `lake build` passes. |
| 2 | A bound gives the hypothesis content. A curve that comes within ε of m + 1 points, any two at least s apart, has length at least m(s − 2ε). A set covered by N balls of radius r has within ε of it at most c·N·ω·(r + ε)^D of the mass of a distribution whose density is at most c, where ω is the volume of the unit ball. In 16 dimensions, a set covered by a million balls with r + ε ≤ 1 has at most a tenth of the mass of the standard Gaussian within ε of it. For samples, N + 1 points that are pairwise more than 2(r + ε) apart are not all within ε of any member, and N points or fewer always lie on a member. | Lean: `length_ge_of_near_separated`, `measure_cthickening_le_of_density'`, `not_hypothesis_of_density`, `stdGaussian_sixteen`, `stdGaussian_sixteen_not_hypothesis`, `card_le_of_coveredBy`, `coveredBy_of_card_le` | A Lean statement that does not say what the prose says. | Proved. |
| 3 | A sample can tell a distribution that satisfies a bounded version from one that fails it by a margin, at a stated cost. *With no stray mass.* The covering test accepts a sample when N balls of radius r + ε cover it. It accepts with probability 1 when all of the mass is within ε of a member. When the distribution fails by a margin η at distance r + 2ε, it accepts with probability at most n^N(1 − η)^(n − N), which is at most β once n − N ≥ (N ln n + ln(1/β))/η. For N = 100 and η = β = 1/20, 20,000 samples are enough. *With stray mass δ.* The covering test can then reject a distribution that satisfies the hypothesis, with a probability that tends to 1 as the sample grows (`exists_hypothesis_coverAccept_le`). So the tolerant test lets k sample points stray: it accepts when N balls of radius r + ε cover all but k of them. With k = 0 it is the covering test. Let a ≥ 0 be the room on each side of k, so that n(δ + a) ≤ k and k + na ≤ (n − N)η. Then the test rejects a distribution that satisfies the hypothesis with stray mass δ with probability at most β once 2a²n ≥ ln(1/β), and accepts one that fails by the margin η at distance r + 2ε with probability at most β once 2a²n ≥ N ln n + ln(1/β). For N = 100, δ = 1/20, η = 1/4 and β = 1/20, 70,000 samples with k = 10,500 are enough. In neither case does the dimension D appear. | Lean: `covering_test_accepts`, `covering_test_rejects`, `covering_test_rejects_of_sample_size`, `covering_test_example`; `tolerant_test_accepts`, `tolerant_test_rejects`, `tolerant_test_accepts_of_sample_size`, `tolerant_test_rejects_of_sample_size`, `tolerant_test_example`, `tolerantAccept_zero`, `exists_hypothesis_coverAccept_le` | A Lean statement that does not say what the prose says. | Proved. |
| 4 | No test confirms a bounded version exactly, and none does the job of claim 3 with few samples. *With no stray mass.* A test that accepts one distribution with probability at least 1 − α, and accepts with probability at most β every distribution that fails by a margin η/2, needs n ≥ ((1 − η)/η)·ln((1 − α)/β) samples. For α = β = 1/20 and a margin of 1/20 that is at least 27. *With stray mass δ.* Let N ≥ 1, g > 0 and δ + 2g < 1. A test that accepts with probability at least 1 − α every distribution that satisfies the hypothesis with stray mass δ, and accepts with probability at most β every distribution that fails by the margin δ + g, needs n ≥ ((1 − δ − 2g)/(2g))·ln((1 − α)/β). When α + β < 1 this grows without limit as g goes to zero. For α = β = 1/20 and δ = 1/20 it is at least 277 when the margin is 11/200, and at least 5 when the margin is 1/4. The bounds do not meet those of claim 3: 27 against 20,000, and 5 against 70,000. The lower bounds do not grow with N and the upper bounds do. The covering test itself accepts every sample of N points or fewer. | Lean: `no_confirmation`, `exists_alternative`, `iid_real_ge`, `no_confirmation_example`, `coverAccept_eq_univ_of_le`; `no_confirmation_stray`, `no_confirmation_stray_covered`, `no_confirmation_stray_example`, `no_confirmation_stray_example_wide` | A Lean statement that does not say what the prose says. A test that meets both conditions with fewer samples would contradict the theorem. | Proved. The upper and lower bounds do not meet. |
| 5 | Claims 2 to 4 are about sets covered by balls. They carry over in one direction to the manifold class of [FMN16]: submanifolds of the unit ball without boundary, of dimension d, volume at most V and reach at least τ. Such a manifold is covered by a number of balls of radius r that is fixed by d, V, τ and r. So a distribution that fails the covered version fails the manifold version, what the two tests promise for a distribution that satisfies the covered version holds for one that satisfies the manifold version, and the lower bounds of claim 4 apply to any test of the manifold version. Satisfying the covered version does not carry over. The uniform distribution on a ball satisfies it with ε = 0 and δ = 0 and sits on no submanifold of lower dimension. We give no such example in Lean for ε > 0. | The cover: Corollary 6 of [FMN16], cited and not re-proved, with a constant that depends on the dimension and is not given a value. The rest: `Hypothesis.mono`, `no_confirmation_of_subset`, `no_confirmation_stray`, `uniformBall_covered_not_submanifold` | An error in the cited corollary, or in our reading of it. | Partial. It rests on a published result we did not check in Lean. |

Claim 1 is the headline. Three candidate titles, to be chosen in chunk 08:

1. The manifold hypothesis says nothing a sample can check until the manifold is bounded.
2. With no bound on the manifold, the manifold hypothesis is true of every sample and beyond every test, and with a bound a sample can refute it at a cost we can state.
3. A manifold hypothesis can be refuted from data only after its manifold is bounded, and it can never be confirmed exactly.

## The mathematics, already checked

Following [Carlini26] ("You want to de-risk the project as quickly as possible"), the first proofs were attempted before any chunk was written, and all of them went through. The Lean project is in `lean/`, on Lean 4 with Mathlib. `lake build` passes, and `lean/Audit.lean` fails the build if any theorem depends on an unfinished proof or on an axiom beyond Lean's three standard ones. The build log of each review round shows the count of declarations it checked.

The first review of this plan (`reviews/00-plan-round1.md`) found two things wrong. The table claimed the test results for any stray mass when they were proved only with none, and the plan said a step could not be stated in Lean when it could. We answered both with proofs, committed in `9815a6f` after that review: the definition of a submanifold by charts and the theorems that use it, the tolerant test with its sample size, and the lower bound with stray mass. That commit also adds two small theorems for claim 1, (b) with δ = 0 and (c) for finitely many values.

| File | What it holds |
| --- | --- |
| `Defs.lean` | The terms above, and the proof that a graph curve is a submanifold. |
| `Unbounded.lean` | A curve through any finite sample, a flat through few points, a curve near any distribution, and the least length of a curve that fits separated points. |
| `Exact.lean` | A density gives no mass to a submanifold of lower dimension, or to countably many differentiable images of lower-dimensional spaces. Noise with a density gives a density. |
| `Untestable.lean` | No test refutes or confirms the exact reading when nothing is bounded. |
| `Bounded.lean` | The packing count for samples, and the bound on the mass near a set covered by balls. |
| `Spread.lean` | The uniform distribution on a ball and the standard Gaussian as worked cases. |
| `Testing.lean` | The covering test and its sample size, and the lower bound for every test. |
| `Tolerant.lean` | The same when some of the mass may stray: the tolerant test, its sample size, and the lower bound. |
| `ClassSize.lean` | A lower bound that grows with the number of balls. Added after this plan passed review. |
| `Examples.lean` | The numbers quoted above, so that Lean checks the arithmetic too. |

Three things the write-up relies on are not in Lean, and the paper will say so where each is used.

- Corollary 6 of [FMN16], which covers a manifold of bounded volume and reach by a known number of balls. Claim 5 rests on it.
- The definition of the reach. No Lean theorem here mentions it. It enters only through that corollary.
- The remark that a manifold with boundary is also, near each point, inside a differentiable image of a lower-dimensional space. Lean proves this for a submanifold without boundary (`IsSubmanifold.locallyLowerDim`). The theorem for densities is stated for any set with that local property (`not_onSet_of_locallyLowerDim`), so it applies to a manifold with boundary once the remark is granted.

## Predictions registered before any proof or search

`records/predictions.md` holds seventeen predictions. It was committed in `8246ada` at 01:18 UTC on 7 December 2026. The file gives its own time of writing as 01:20, two minutes after the commit that holds it. That time was typed by the researcher model as an estimate, and the commit is the record. The first Lean file was committed in `6b50087` at 01:57, and the checked sources in `9a7d369` at 03:08. The commit list in each review shows this order.

- **A1 to A10** are ten mathematical statements in words, each with a forecast that it can be proved in Lean as stated. All ten were proved as stated. A1 came out slightly stronger: the curve is real-analytic. A9 was flagged as the one most likely to need a change, and needed none.
- **B1 to B5** are forecasts of what the sources would say. All five held in the sources we opened.
  - B1. The forecast was that the main result of [FMN16] would be "a choice between two cases that do not meet", and that it would not claim to decide exactly whether a fitting manifold exists. In the source the test chooses between two cases of which at least one holds and both may. So B1 held on the reading that the two cases leave a gap between them, which is the reading its title gives ("The known test has a gap"). On the reading that the two cases cannot both hold, it is a partial miss.
  - B2. Its class is bounded in dimension, volume and reach, and its sample size is free of the surrounding dimension.
  - B3. Its sample size contains the term V/τ^d, with τ < 1 assumed, so for fixed V and τ it grows exponentially in d, as forecast. Two cautions. V is a d-dimensional volume, so comparing across d at a fixed V is loose, and the constants of the paper also depend on d in a way it does not state. The same paper has a sentence that seems to say the opposite: "the bounds here are linear in the dimension d rather than exponential in it". That sentence is from its section on fitting k affine subspaces, a different problem, and it sets those bounds against the ones for fitting manifolds.
  - B4. [Brown23] supports the union-of-manifolds hypothesis by estimating dimension on each part of the data and gives no test with a guarantee.
  - B5. We found no published test with a guarantee for a class with nothing bounded, after a few searches and following references.
- **C1** held at once. It forecast that a reviewer would mark as wrong a sentence that claims more than the Lean theorem behind it says, and the first point of the first review of this plan is that. **C2**, that every chunk passes within three rounds, is still open.

The same file opens with the answer we expected, in three parts, written before anything else. Here is how each fared.

1. *With nothing bounded the hypothesis holds for every finite sample and for every probability distribution.* Held, for the reading *near* with ε > 0 and δ > 0.
2. *Read exactly, it is false for every distribution that has a density.* Held.
3. *With a bound and a tolerance, a sample can refute it and can support it only up to a leftover fraction of the mass that shrinks about like one over the sample size.* Held in part. With no stray mass allowed, the leftover fraction that n samples cannot rule out is at least of order 1/n (claim 4), and the covering test rules out a fraction of order N·ln n/n (claim 3). So one over the sample size is right up to the factor N·ln n. With stray mass allowed, our test only rules out a fraction of order the square root of N·ln n/n, and our lower bound is still of order 1/n. We have not proved which of the two is closer to the truth. We expect the square root, because with stray mass allowed a test has to tell one stray fraction from a slightly larger one by counting, as one tells two coins apart. If that is right, part 3 is a miss when stray mass is allowed.

We did not foresee that the exact reading cannot be tested at all (claim 1 d).

The A forecasts were made by the same model that then wrote the proofs. They show that no statement was weakened after the proofs were tried. They are weaker evidence than a forecast about data.

Several results were not predicted, and the paper will label them so: the two theorems that no test decides the exact reading (claim 1 d), the theorem about noise, the bound for the covering test over the whole class (claim 3 replaces the finite list of candidates in A8, which is also proved), the proof that a graph curve is a submanifold, the worked numbers, the lower bound for any class inside the covered class (`no_confirmation_of_subset`), the example of a distribution that satisfies the covered version and sits on no submanifold (`uniformBall_covered_not_submanifold`), and everything added after the first review: the tolerant test, the lower bound with stray mass, the theorem that a density gives no mass to a submanifold given by charts, claim 1 (b) with no stray mass, and claim 1 (c) for finitely many values.

Three proved results back no claim in the table above and are used in the chunks. The flat through few points (`exists_affineSubspace_through`) is in chunk 02. The link from mean squared distance to nearness (`nearSet_of_meanSq_le`) and the cover of a union (`CoveredBy.union`) are in chunks 01 and 04.

## How the twelve parts map to chunks

The write-up follows the author's claim-first format, which has twelve parts.

| Part | Content | Chunk |
| --- | --- | --- |
| 1. Title | The headline claim as one sentence, three options | 08 |
| 2. Abstract | Four sentences: finding, advance prediction and outcome, strongest attempt to break it, where it stops | 08 |
| 3. Claims ledger | The table above with final statuses. Each claim is worded so that it carries a short definition of any term it uses | 08 |
| 4. The finding | It opens with the terms: the definitions and the two classes. Then Table 1 with a theorem in each cell, and each row in words | 01 to 06 |
| 5. Predictions registered in advance | The expected answer and the seventeen predictions with outcomes, misses kept | 08 |
| 6. Attempts to break it | Each objection and what answers it. No outside person has tested the claims, and the part will say so | 07 |
| 7. Where it fails | What is not proved, with the reason | 07 |
| 8. What this explains and retires | Published statements and practices the table accounts for | 07 |
| 9. Decision log | What was tried first and what changed, from the dated commits and reviews | 08 |
| 10. Standing prediction | A draft, awaiting the author's commitment | 08 |
| 11. Accountability | Who decided what, what the models did, what verified each claim | 08 |
| 12. Reproduction | One build command | 08 |

The format has no part for methods. The definitions go at the start of part 4, so that no term is used there before it is defined. The title, the abstract and the ledger come before part 4, and they will use plain words or define a term where it first appears.

The chunks, in order:

1. `01-terms`: the three open choices, the definitions, the two classes and why these two, what a test is.
2. `02-unbounded`: a curve through every sample, a curve near every distribution, and what the fit costs in length. Claim 1 (a) and (b), and the first part of claim 2.
3. `03-exact`: the exact reading for distributions. It fails for every density, noise produces a density, and no test decides the remaining cases. Claim 1 (c) and (d).
4. `04-bounded`: a bound gives content. The mass bound, the Gaussian and uniform cases, the count for samples, and the passage to manifolds of bounded volume and reach. Claims 2 and 5.
5. `05-testing`: the covering test and the tolerant test, and how many samples each needs. Claim 3.
6. `06-limits`: what no test can do. The lower bounds, the gap between them and the tests, and how this sits beside [FMN16] and [NM10]. Claim 4.
7. `07-breaks`: attempts to break it, where it fails, what it explains and retires.
8. `08-frame`: title, abstract, final ledger, predictions with outcomes, decision log, standing prediction, accountability, reproduction.
9. `paper.md`: the chunks assembled into the twelve parts and reviewed as a whole.

## How it will be judged

Each chunk goes to a separate reviewer model, Claude Opus 5.5 at max effort, with the instructions in `loop/reviewer-prompt.md`. The reviewer starts fresh each round, can read the repository and run the Lean build, and cannot change anything. It sorts its points into wrong, needs a qualification and wants more, and gives a score. A chunk passes at 90 or above. Each review is saved once under `reviews/` and never edited. The plan and its first two reviews were committed only after the second round (`6c659d1`, `45dd920`), so the commits do not show the order in which they were written. From the next chunk on, each chunk is committed before it goes to review, and each review is committed when it is saved.

## What could sink it

- **It may be a formalization of the obvious.** Parts of the table are known, as said above. The paper has to earn its place through the whole table, the statements about tests, and the explicit numbers. We will not claim that the known parts are new.
- **The bounded class is a stand-in.** Sets covered by balls are not manifolds. Claim 5 says which results carry over and which do not, and it rests on a cited corollary whose constant has no stated value. So for a manifold class the number N is known only up to that constant.
- **The curves are not compact and have dimension one.** A reader who holds that the hypothesis means a compact manifold, or a manifold of a given dimension above one, can say claim 1 does not reach it. We prove nothing for those versions and will say so.
- **Nobody may hold the unbounded version.** If every user of the hypothesis has a bound in mind, claim 1 refutes a position no one takes. The statements we quote ([BCV13], [Brown23], [KWW24], [vRR23]) carry no bound. [RDC25] describes the hypothesis that many papers "tacitly" assume as one about "a low curvature manifold without boundary", so some users do have a bound in mind. The paper can show that the statements are made without a bound. It cannot show what their authors had in mind.
- **The sample bounds do not meet.** 27 against 20,000 is a wide gap, and 5 against 70,000 is wider. With stray mass allowed the two bounds also differ in how they depend on the margin: the test needs a number of samples of order one over the square of η − δ, and the lower bound is of order one over η − δ. A published lower bound that grows with the size of the class exists for a related problem [NM10], and we do not re-prove it.
- **The tests leave a gap in distance that includes the ball radius.** They accept at distance ε and reject only at distance r + 2ε. To shrink that gap one has to shrink r, and for a manifold class a smaller r means a larger number of balls N, and so more samples.
- **The test is not an algorithm.** Deciding whether N balls cover a sample is a search over where to put the balls. We give the number of samples and say nothing about the cost of the computation.
- **Lean checks proofs, not meanings.** A reviewer has to read each statement and each definition against the prose.
- **No one outside has tested any of this.** The loop is a researcher model and a reviewer model. The paper will say so.

## Changes after this plan passed review

The second review (`reviews/00-plan-round2.md`) passed this plan with a score of 91 and asked for four qualifications. The plan as it stood for that review is in commit `45dd920`. The text above differs from it in these ways.

- The four qualifications are applied. For manifolds the tests have a third gap, between the class and its cover (the notes under Table 1). The covering test under stray mass rejects some distributions that satisfy the hypothesis, and this is now a theorem (claim 3). Only the first proofs came before the first chunk. And B1 is reported in its recorded words.
- Five smaller points of that review are applied, as it suggested: our guess at the true rate with stray mass, the name of the noise theorem, the length of a graph curve, the list of results that were not predicted, and what the commits can and cannot show.
- Three results were proved after the plan passed, in commit `b9e621d`, and no claim above includes them yet. Each will be presented for review in its chunk and labelled as not predicted.
  - A distribution with a density sits on no countable union of submanifolds of lower dimension (`not_onSet_iUnion_isSubmanifold`, chunk 03).
  - The covering test under stray mass (`exists_hypothesis_coverAccept_le`, chunk 05).
  - A lower bound that grows with the number of balls (`reject_le_of_covered`, `sq_ge_of_covered`, chunk 06). A test of the covered class with a measurable rejection set, which rejects with probability at most α every distribution that satisfies the hypothesis and rejects some distribution with probability at least 1 − β, needs n² ≥ (1 − α − β)·N samples. So the sentence in claim 4 that the lower bounds do not grow with N now holds only for the two bounds stated there. The new bound is for the covered class alone. Its proof uses that any N points lie on a member, which is false for a class of manifolds of bounded volume and reach.
- Claim 1 was later extended to compact manifolds of every dimension d with 1 ≤ d < D (`lean/ManifoldHypothesis/Compact.lean`, commit `ff1f182`). The extension is a chunk the list above does not have, chunk 07, and the chunk on attempts to break the claim is now chunk 08 and the frame chunk 09. It overtakes two sentences above: the falsifier of claim 1 that names a compact manifold or a higher dimension, and the entry on curves under what could sink it.

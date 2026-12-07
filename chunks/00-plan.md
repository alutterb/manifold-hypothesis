# Plan: which manifold hypothesis can be proved, refuted or tested

## The question

The author's question: "Can we set an auto research loop to try to prove or disprove the manifold hypothesis?"

The manifold hypothesis says that real data lie on or near a low-dimensional manifold. One widely cited statement is that real-world data in high-dimensional spaces "are expected to concentrate in the vicinity of a manifold M of much lower dimensionality" [BCV13]. This is a claim about data, so no proof can settle it for all data. The author was told this and chose a loop with theory only, in these words: "Formalise a precise version and prove or disprove it under stated assumptions about the data (for example, how many samples a test needs), Lean-verified. No experiments."

The difficulty is that the sentence leaves three things open. It does not say what the data are: the finite sample in hand, or the probability distribution the sample was drawn from. It does not say what "on or near" means. And it does not say which manifolds are allowed. Each way of closing the three gives a different statement, and the statements do not have the same answer.

## The one idea

The key insight is that one of the three choices decides almost everything: whether anything about the manifold is bounded. By a bound we mean a limit on how large the manifold is and how sharply it bends, such as a largest volume and a smallest radius of curvature.

With no bound, a manifold may be a curve long and winding enough to visit any finite set of points. Then the hypothesis holds for every sample, so it tells us nothing about the sample. For the distribution behind the sample there are two cases. Read as "near", the hypothesis again holds for every distribution. Read as "on", it is false for every distribution that has a density and true for some others, and no test can tell which, however many samples it is given.

With a bound, the hypothesis is a property that some distributions have and others lack. A sample can then refute it, and we can say how many samples that takes.

Table 1 is the display the paper will be built around. Each cell is a theorem checked in Lean, and the paper's version will name the theorem in each cell.

| Reading of the hypothesis | For the sample in hand | For the distribution the sample came from |
| --- | --- | --- |
| On a manifold, nothing bounded | True of every sample | False when there is a density. In general, no test refutes or confirms it at any sample size |
| Near a manifold, nothing bounded | True of every sample | True of every distribution |
| On a manifold from a bounded class | True of some samples and false of others | False when there is a density. Otherwise as in the row below |
| Near a manifold from a bounded class | True of some samples and false of others | True of some distributions and false of others. A test refutes it from a stated number of samples. No test confirms it exactly |

In the first two rows the manifold is a curve from the class with nothing bounded, defined below. "Near" means that all but a stray fraction δ of the mass is within a distance ε, and the second row holds for every ε > 0 and δ > 0. In the last two rows the Lean statements are about sets covered by a fixed number of balls, and they reach manifolds of bounded volume and bending through claim 5. The entry "false when there is a density" needs no bound: it holds for any manifold of dimension below D.

Three of the facts in this table are already in print in some form, and the paper will say so where each appears. That any finite sample lies on a manifold is noted in [RDC25]: "Classical Lagrange interpolation asserts that any finite sample of points can be fit exactly by a manifold." That a distribution on a lower-dimensional manifold has no density is noted in [Loaiza24]. Tests with guarantees for a bounded class are the subject of [FMN16]. What we add is the table as a whole with a machine-checked proof in every cell, the two statements about distributions when nothing is bounded, and sample sizes with every constant written out. We did not find those statements about distributions in the sources we opened. We did not search exhaustively.

## Terms

Short versions. Chunk 01 gives the full ones with their Lean definitions.

- **Space.** Data are points of ℝ^D. In Lean this is a finite-dimensional real normed space `E`.
- **Distribution and sample.** A distribution μ is a probability measure on ℝ^D, the law of one data point. A sample of size n is n independent draws from μ. Its law is the product measure `iid μ n`.
- **On.** μ sits on a set M when the points outside M have mass zero (`OnSet μ M`).
- **Near.** μ is near M at distance ε with stray mass δ when the points farther than ε from M have mass at most δ (`NearSet μ M ε δ`).
- **The hypothesis for a class.** Given a class 𝓜 of sets, a distance ε and a stray mass δ, the hypothesis holds for μ when μ is near some member of 𝓜 (`Hypothesis 𝓜 μ ε δ`). With ε = 0 and δ = 0 and a closed set this is "on" (`nearSet_zero_zero_iff`).
- **The class with nothing bounded.** Smooth curves that are graphs over a line: a real-analytic map γ from the real line into ℝ^D for which some linear function ℓ reads the parameter back, ℓ(γ(t)) = t (`IsGraphCurve`, `graphCurves`). Such a curve never crosses itself, has no end and no boundary, and is a closed set. A change of coordinates of the whole space carries it onto a straight line (`IsGraphCurve.exists_straightening`), which is the definition of a submanifold used in [FMN16]: a closed set that a chart straightens near each point. Nothing limits its length or its bending. It has dimension one, the lowest a manifold can have without being a set of isolated points.
- **The bounded class.** Sets that N closed balls of radius r cover (`CoveredBy`, `coveredSets N r`). We use it because a manifold of bounded volume and bending has such a cover, with N set by the bounds. That fact is Corollary 6 of [FMN16], which we cite and do not re-prove in Lean. The bending is bounded there through the reach: the largest distance τ such that every point closer than τ to the manifold has a unique nearest point on it.
- **Test.** A rule that looks at a sample and answers yes or no. In Lean it is the set A of samples on which it answers yes, so `iid μ n A` is the probability that it accepts. One theorem, the first half of claim 1 (d), needs this set to be measurable. The others hold for any set.
- **Failing by a margin.** μ fails a bounded version by a margin η at distance ε when every member of the class leaves at least η of the mass farther than ε away (`FarFromAll`).

## Claims

| # | Claim | Evidence | What would show it false | Where it stands |
| --- | --- | --- | --- | --- |
| 1 | With nothing bounded, the hypothesis is either settled before any data are seen or out of reach of any data. (a) Every finite sample in ℝ^D, D ≥ 1, lies on a smooth curve that is a graph over a line. (b) Every distribution has all but δ of its mass within ε of such a curve, for every ε > 0 and δ > 0. (c) No distribution with a density sits on a manifold of lower dimension, or on countably many of them, and adding independent noise that has a density to any data gives such a distribution. (d) A test with a measurable rejection set that rejects with probability at most α whenever the distribution sits on such a curve rejects every distribution with probability at most α. A test that accepts one distribution with probability at least 1 − α accepts, with probability at least 1 − α′ for any α′ > α, a distribution that sits on no set of volume zero. | Lean: (a) `exists_graphCurve_through_finite`; (b) `hypothesis_graphCurves`; (c) `not_onSet_iUnion_image`, `not_onSet_of_locallyLowerDim`, `not_onSet_of_noise`; (d) `no_refutation_exact`, `no_confirmation_exact` | A Lean statement that does not say what the prose says. A version of the hypothesis in use that has no bound and that our curves do not meet. They are one-dimensional and not compact, so a version that asks for a compact manifold, or for a prescribed dimension of two or more, with nothing else bounded, is outside what is proved. | Proved. `lake build` passes. |
| 2 | A bound gives the hypothesis content. A curve that comes within ε of m + 1 points, any two at least s apart, has length at least m(s − 2ε). A set covered by N balls of radius r has within ε of it at most c·N·ω·(r + ε)^D of the mass of a distribution whose density is at most c, where ω is the volume of the unit ball. In 16 dimensions, a set covered by a million balls with r + ε ≤ 1 has at most a tenth of the mass of the standard Gaussian within ε of it. For samples, N + 1 points that are pairwise more than 2(r + ε) apart are not all within ε of any member, and N points or fewer always lie on a member. | Lean: `length_ge_of_near_separated`, `measure_cthickening_le_of_density'`, `not_hypothesis_of_density`, `stdGaussian_sixteen`, `stdGaussian_sixteen_not_hypothesis`, `card_le_of_coveredBy`, `coveredBy_of_card_le` | A Lean statement that does not say what the prose says. | Proved. |
| 3 | A sample can refute a bounded version at a stated cost. The covering test accepts a sample when N balls of radius r + ε cover it. It accepts with probability 1 when all of the mass is within ε of a member. When the distribution fails by a margin η at distance r + 2ε, it accepts with probability at most n^N(1 − η)^(n − N), which is at most β once n − N ≥ (N ln n + ln(1/β))/η. The dimension D does not appear. For N = 100 and η = β = 1/20, 20,000 samples are enough. | Lean: `covering_test_accepts`, `covering_test_rejects`, `covering_test_rejects_of_sample_size`, `covering_test_example` | A Lean statement that does not say what the prose says. | Proved. |
| 4 | No test confirms a bounded version exactly, and none does the job of claim 3 with few samples. A test that accepts one distribution with probability at least 1 − α, and rejects with probability at least 1 − β every distribution that fails by a margin η/2, needs n ≥ ((1 − η)/η)·ln((1 − α)/β) samples. For α = β = 1/20 and a margin of 1/20 that is at least 27. Between 27 and 20,000 our theorems say nothing about tests in general: the lower bound does not grow with N and the upper bound does. The covering test itself accepts every sample of N points or fewer. | Lean: `no_confirmation`, `exists_alternative`, `iid_real_ge`, `no_confirmation_example`, `coverAccept_eq_univ_of_le` | A Lean statement that does not say what the prose says. A test that meets both conditions with fewer samples would contradict the theorem. | Proved. The two bounds do not meet. |
| 5 | Claims 2 to 4 are about sets covered by balls. They carry over to manifolds of bounded dimension, volume and reach in one direction. Such a manifold is covered by a number of balls fixed by the bounds, so a refutation of the covered version refutes the manifold version, and the lower bound of claim 4 applies to any test of the manifold version. An acceptance does not carry over, because a set covered by balls need not be near a manifold of the class. | The cover: Corollary 6 of [FMN16], cited and not re-proved, with a constant that depends on the dimension and is not given a value. The rest: `Hypothesis.mono`, `no_confirmation_of_subset` | An error in the cited corollary, or in our reading of it. | Partial. It rests on a published result we did not check in Lean. |

Claim 1 is the headline. Three candidate titles, to be chosen in chunk 07:

1. The manifold hypothesis says nothing a sample can check until the manifold is bounded.
2. With no bound on the manifold, the manifold hypothesis is true of every sample and beyond every test, and with a bound a sample can refute it at a cost we can state.
3. A manifold hypothesis can be refuted from data only after its manifold is bounded, and it can never be confirmed exactly.

## The mathematics, already checked

Following [Carlini26] ("You want to de-risk the project as quickly as possible"), the proofs were attempted before any chunk was written, and all of them went through. The Lean project is in `lean/`, on Lean 4 with Mathlib. `lake build` passes, and `lean/Audit.lean` fails the build if any theorem depends on an unfinished proof or on an axiom beyond Lean's three standard ones. The build log of each review round shows the count of declarations it checked.

| File | What it holds |
| --- | --- |
| `Defs.lean` | The terms above, and the lemma that a chart straightens a graph curve. |
| `Unbounded.lean` | A curve through any finite sample, a flat through few points, a curve near any distribution, and the least length of a curve that fits separated points. |
| `Exact.lean` | A density gives no mass to lower-dimensional sets. Noise with a density gives a density. |
| `Untestable.lean` | No test refutes or confirms the exact reading when nothing is bounded. |
| `Bounded.lean` | The packing count for samples, and the bound on the mass near a set covered by balls. |
| `Spread.lean` | The uniform distribution on a ball and the standard Gaussian as worked cases. |
| `Testing.lean` | The covering test and its sample size, and the lower bound for every test. |
| `Examples.lean` | The numbers quoted above, so that Lean checks the arithmetic too. |

One step is not in Lean. The theorems of `Exact.lean` are about sets that are, near each of their points, a differentiable image of a piece of a lower-dimensional space. That a submanifold is such a set is how a submanifold is defined, through its charts. Mathlib does not yet define a submanifold of ℝ^D, so we cannot state that step in Lean, and the paper will say so.

## Predictions registered before any proof or search

`records/predictions.md` holds seventeen predictions. It was committed in `8246ada` at 01:18 UTC on 7 December 2026. The first Lean file was committed in `6b50087` at 01:57, and the checked sources in `9a7d369` at 03:08. The commit list in each review shows this order.

- **A1 to A10** are ten mathematical statements in words, each with a forecast that it can be proved in Lean as stated. All ten were proved as stated. A1 came out slightly stronger: the curve is real-analytic. A9 was flagged as the one most likely to need a change, and needed none.
- **B1 to B5** are forecasts of what the sources would say. All five held in the sources we opened: the test of [FMN16] chooses between two cases that do not meet (B1), for a class bounded in dimension, volume and reach, with a sample size free of the surrounding dimension (B2) and a term that grows like the volume over the reach to the power d (B3). [Brown23] supports the union-of-manifolds hypothesis by estimating dimension on each part of the data and gives no test with a guarantee (B4). We found no published test with a guarantee for a class with nothing bounded (B5), after a few searches and following references.
- **C1 and C2** are about this loop and are still open.

The A forecasts were made by the same model that then wrote the proofs. They show that no statement was weakened after the proofs were tried. They are weaker evidence than a forecast about data.

Several results were not predicted, and the paper will label them so: the two theorems that no test decides the exact reading (claim 1d), the theorem about noise, the bound for the covering test over the whole class (claim 3 replaces the finite list of candidates in A8, which is also proved), the lemma that a chart straightens the curve, and the worked numbers.

## How the twelve parts map to chunks

The write-up follows the author's claim-first format, which has twelve parts.

| Part | Content | Chunk |
| --- | --- | --- |
| 1. Title | The headline claim as one sentence, three options | 07 |
| 2. Abstract | Four sentences: finding, advance prediction and outcome, strongest attempt to break it, where it stops | 07 |
| 3. Claims ledger | The table above with final statuses | 07 |
| 4. The finding | Table 1 with a theorem in each cell, and each row in words | 02 to 05 |
| Methods, after part 4 | The definitions and the two classes | 01 |
| 5. Predictions registered in advance | The seventeen predictions with outcomes, misses kept | 07 |
| 6. Attempts to break it | Each objection and what answers it. No outside person has tested the claims, and the part will say so | 06 |
| 7. Where it fails | What is not proved, with the reason | 06 |
| 8. What this explains and retires | Published statements and practices the table accounts for | 06 |
| 9. Decision log | What was tried first and what changed, from the dated commits and reviews | 07 |
| 10. Standing prediction | A draft, awaiting the author's commitment | 07 |
| 11. Accountability | Who decided what, what the models did, what verified each claim | 07 |
| 12. Reproduction | One build command | 07 |

The chunks, in order:

1. `01-terms`: the three open choices, the definitions, the two classes and why these two, what a test is.
2. `02-unbounded`: a curve through every sample, a curve near every distribution, and what the fit costs in length. Claim 1 (a) and (b), and the first part of claim 2.
3. `03-exact`: the exact reading for distributions. It fails for every density, noise produces a density, and no test decides the remaining cases. Claim 1 (c) and (d).
4. `04-bounded`: a bound gives content. The mass bound, the Gaussian and uniform cases, the count for samples, and the passage to manifolds of bounded volume and reach. Claims 2 and 5.
5. `05-testing`: the covering test, its sample size, the lower bound for every test, the gap between the two, and how this sits beside [FMN16] and [NM10]. Claims 3 and 4.
6. `06-breaks`: attempts to break it, where it fails, what it explains and retires.
7. `07-frame`: title, abstract, final ledger, predictions with outcomes, decision log, standing prediction, accountability, reproduction.
8. `paper.md`: the chunks assembled into the twelve parts and reviewed as a whole.

## How it will be judged

Each chunk goes to a separate reviewer model, Claude Opus 5.5 at max effort, with the instructions in `loop/reviewer-prompt.md`. The reviewer starts fresh each round, can read the repository and run the Lean build, and cannot change anything. It sorts its points into wrong, needs a qualification and wants more, and gives a score. A chunk passes at 90 or above. Each review is saved once under `reviews/` and never edited.

## What could sink it

- **It may be a formalization of the obvious.** Parts of the table are known, as said above. The paper has to earn its place through the whole table, the statements about tests, and the explicit numbers. We will not claim that the known parts are new.
- **The bounded class is a stand-in.** Sets covered by balls are not manifolds. Claim 5 says which results carry over and which do not, and it rests on a cited corollary whose constant has no stated value. So for a manifold class the number N is known only up to that constant.
- **The curves are not compact and have dimension one.** A reader who holds that the hypothesis means a compact manifold, or a manifold of a given dimension above one, can say claim 1 does not reach it. We prove nothing for those versions and will say so.
- **Nobody may hold the unbounded version.** If every user of the hypothesis has a bound in mind, claim 1 refutes a position no one takes. The statements we quote ([BCV13], [Brown23], [KWW24], [vRR23]) carry no bound. [RDC25] describes the hypothesis that many papers "tacitly" assume as one about "a low curvature manifold without boundary", so some users do have a bound in mind. The paper can show that the statements are made without a bound. It cannot show what their authors had in mind.
- **The sample bounds do not meet.** 27 against 20,000 is a wide gap. A published lower bound that grows with the size of the class exists for a related problem [NM10], and we do not re-prove it.
- **The test is not an algorithm.** Deciding whether N balls cover a sample is a search over where to put the balls. We give the number of samples and say nothing about the cost of the computation.
- **Lean checks proofs, not meanings.** A reviewer has to read each statement and each definition against the prose.
- **No one outside has tested any of this.** The loop is a researcher model and a reviewer model. The paper will say so.

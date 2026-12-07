# Predictions written before any search or proof

Written on 6 December 2026 (7 December, 01:20 UTC). The commit that adds this file is the dated record. At that commit the repository holds a README and nothing else: no Lean file, no source ledger, no chunk.

The writer is a language model whose training data ends around the middle of 2026. Before writing this file it had read its instructions, the claim-first format, an essay on how to write a paper, and the scripts of three earlier research loops on unrelated questions. It had not opened any paper on the manifold hypothesis in this session, had not run a web search, and had not written or compiled a line of Lean. Everything below about published work is recalled from training, which is why it can be wrong. Each item says what the writer already knew, because a forecast of something already known is not a forecast.

A prediction that turns out wrong stays in this file, and the write-up reports it as a miss.

## The answer we expect

The question is whether the manifold hypothesis ("real data lies near a low-dimensional manifold") can be proved or disproved. We expect the answer to depend on what is bounded about the manifold, in three parts.

1. With nothing bounded (no limit on length, volume or curvature), the hypothesis holds for every finite sample and for every probability distribution, so it says nothing.
2. Read exactly ("all the mass sits on a manifold of dimension below the ambient one"), it is false for every distribution that has a density.
3. With the manifold's size and bending bounded and a tolerance allowed, it is a statement about the distribution that a sample can refute and can support only up to a leftover fraction of the mass that shrinks about like one over the sample size.

Parts A and B below are what would have to be true for this answer to stand.

## A. The mathematics, as first stated

These are the statements the writer plans to prove in Lean 4 with Mathlib. They are given in words, before any proof was tried. We predict that each can be proved as stated. If one is false as stated, or has to be weakened or given an extra assumption, the decision log will say which and how. Here R^D is D-dimensional Euclidean space with D at least 1, "volume" is Lebesgue measure, and "within ε of M" means at distance at most ε from the set M.

- **A1. A curve through any finite sample.** For every finite set S of points in R^D there are a smooth curve γ from the real line into R^D and a linear function ℓ on R^D such that ℓ(γ(t)) = t for every t and every point of S is on the curve. Because ℓ undoes γ, the curve is a graph over a line: it never crosses itself, never stops and never slows to a halt. Confidence 95%.
- **A2. A flat through few points.** Any n + 1 points of R^D lie in an affine subspace of dimension at most n. Confidence 95%. *Already known:* this is a textbook fact, and the writer expects Mathlib to contain it.
- **A3. Every distribution is near a curve.** For every finite Borel measure μ on R^D and every ε > 0 and δ > 0 there is a curve as in A1 such that the points farther than ε from the curve have μ-mass at most δ. No assumption on μ: no moments, no bounded support, no density. Confidence 90%.
- **A4. What fitting costs.** A curve that passes within ε of each of m + 1 points, any two of which are at least s apart, has length at least m·(s − 2ε). Confidence 85%.
- **A5. The exact reading fails for densities.** If μ has a density with respect to volume on R^D, then every countable union of images of differentiable maps from R^d into R^D with d < D has μ-mass zero. Differentiability is enough; the derivative need not be continuous. Confidence 85%. *Already known:* the writer recalls that Mathlib has a measure-zero statement of Sard type for differentiable maps between spaces of the same dimension, and plans to reduce to it. Whether that lemma exists in the form recalled has not been checked.
- **A6. A bounded set holds little of a spread-out distribution.** If μ(A) ≤ c·volume(A) for every measurable A, and M is covered by N closed balls of radius r, then the points within ε of M have μ-mass at most c·N·ω·(r + ε)^D, where ω is the volume of the unit ball. Confidence 90%.
- **A7. A sample can refute a bounded version.** If M is covered by N balls of radius r, then any set of points that are each within ε of M and pairwise more than 2(r + ε) apart has at most N points. In the other direction, any n points are covered by n balls of any radius, so a sample of n points cannot contradict a class of sets that needs n or more balls. Confidence 95%.
- **A8. Enough samples catch stray mass.** Take K candidate sets. If for each of them at least a fraction η of the mass of μ lies farther than ε away, then the chance that n independent draws from μ all land within ε of one and the same candidate is at most K·(1 − η)^n. Confidence 85%.
- **A9. Too few samples cannot.** If ν(A) ≥ (1 − η)·μ(A) for every measurable A, then for every measurable set T of n-samples, the chance that n independent draws from ν land in T is at least (1 − η)^n times the chance that n independent draws from μ do. So a test that accepts μ with chance at least 1 − α accepts ν with chance at least (1 − α)·(1 − η)^n. Confidence 75%. This is the statement the writer thinks most likely to need a change, because it needs facts about product measures that may not be in Mathlib in a convenient form.
- **A10. The stray mass can be made to violate every bounded manifold.** Let ρ be a probability measure with ρ(A) ≤ c·volume(A), and suppose c·N·ω·(r + ε)^D ≤ 1/2. For any probability measure μ and any η between 0 and 1, the mixture ν = (1 − η)·μ + η·ρ satisfies the condition of A9, and for every set M covered by N balls of radius r, at least η/2 of the mass of ν lies farther than ε from M. Confidence 85%.

## B. What the sources will say

Recalled from training and not yet opened. Each will be checked against the source text, and the checked words will be saved in the source ledger.

- **B1. The known test has a gap.** Fefferman, Mitter and Narayanan's "Testing the manifold hypothesis" will state its main result as a choice between two cases that do not meet: a manifold of bounded dimension, volume and reach fits the distribution to within a constant times ε, or no manifold with somewhat tighter bounds fits to within ε divided by a constant. It will not claim to decide exactly whether a fitting manifold exists. Confidence 85%.
- **B2. Its class is bounded.** The same paper will define its class of manifolds by a dimension, an upper bound on volume and a lower bound on reach, and its number of samples will not depend on the dimension of the ambient space. Confidence 85%.
- **B3. Its cost grows fast with dimension.** The number of samples in that result will grow at least exponentially in the manifold's dimension d, through a term such as volume divided by reach to the power d. Confidence 70%.
- **B4. The union-of-manifolds paper estimates and does not test.** Brown and co-authors' "Verifying the union of manifolds hypothesis for image data" will support its claim by estimating intrinsic dimension separately for parts of an image dataset and finding that the estimates differ. It will not give a test with a guarantee on its error like the one in B1. Confidence 80%.
- **B5. Nobody tests the unbounded version.** We will find no published test of the manifold hypothesis with a finite-sample guarantee for a class of manifolds that has no bound on volume, reach, curvature or any equivalent measure of size and bending. A miss is one such test. Confidence 80%.

## C. The loop itself

- **C1.** In at least one review round of a chunk whose Lean build passes, the reviewer will mark as wrong a sentence that claims more than the Lean theorem behind it says. Confidence 85%. *Already known:* the writer read a summary of an earlier loop in which this happened often, so this forecast is informed.
- **C2.** Every chunk will pass within three review rounds. Confidence 65%.

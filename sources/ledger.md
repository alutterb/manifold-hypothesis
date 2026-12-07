# Source ledger

Every source the write-up cites is listed here under a key such as `[FMN16]`. Each entry gives the link, what was opened, and the exact words relied on. The researcher model opened every source on the manifold hypothesis on 6 December 2026 (7 December UTC), after the predictions in `records/predictions.md` were committed, and saved its text. `loop/check_quotes.py`, run with `--by-entry` and a shortest length of 8 characters, then checked that each quoted passage below appears in the saved text of the source it is listed under, up to spacing and typography. The saved texts are not in this repository, because most of them are under copyright.

One source was read earlier. The essay [Carlini26], which is about how to write a paper, was read before the predictions were written, as the predictions file says. Its text was saved with the others, after the predictions. An earlier version of this page said that every source was opened after the predictions.

No person has checked these sources. A reader who doubts a quotation can open the link and search for it.

Formulas do not survive the conversion of a PDF to text, so a formula cannot be checked as a quotation. Where the write-up relies on a formula, the entry says so with the words read from the page, and gives the page: the researcher model rendered that page as an image and read the formula from it.

Titles, authors and dates of arXiv papers were taken from the arXiv record, fetched the same day.

## Tests of the hypothesis for a bounded class

### [FMN16]
Charles Fefferman, Sanjoy Mitter, Hariharan Narayanan. *Testing the manifold hypothesis.* Journal of the American Mathematical Society 29(4), 983–1049, 2016 (journal details from the Crossref record for DOI 10.1090/jams/852). Opened as arXiv:1310.0425v2, 19 December 2013. https://arxiv.org/abs/1310.0425

> "The hypothesis that high dimensional data tend to lie in the vicinity of a low dimensional manifold is the basis of manifold learning."

> "Let G(d, V, τ) be the set of submanifolds of the unit ball of H whose volume is at most V and reach (which is the supremum of all r such that any point at a distance less than r has a unique nearest point on the manifold) is at least τ."

> "We say that a closed subset M of H is a d−dimensional C r −submanifold of H if the following is true. For every point p ∈ M there exists a chart (U ⊆ H, φ : U → H), where U is an open subset of H containing p such that φ possesses k continuous derivatives and φ(M ∩ U) is the intersection of a d-dimensional affine subspace with φ(U)."

> "be the family of boundaryless Cr −submanifolds of BH having dimension d, volume less or equal to V, reach greater or equal to τ. We assume that τ < 1 and r = 2."

> "Let L(M, P) denote mean-squared distance of a random point from the probability distribution P to M."

> "The algorithm takes i.i.d random samples from P as input, and determines which of the following two is true (at least one must be):"

> "The answer is correct with probability at least 1 − δ."

> "The desired result is that the sample complexity of the task depends only on the “intrinsic” dimension, volume and reach, but not the “ambient” dimension."

> "These constants are "controlled constants" in the sense that their value is entirely determined by the dimension d unless explicitly specified otherwise"

> "We say that Y is an r−net of X if Y ⊆ X and for every x ∈ X, there is a point y ∈ Y such that d(x, y) < r."

> "Let M ∈ G, and M be equipped with the metric dH of the H. Then, for any r > 0, there is an"

> "It suffices to prove that for any r ≤ τ, there is an r−net of M consisting of no more than"

> "Unlike the earlier bounds for fitting manifolds, the bounds here are linear in the dimension d rather than exponential in it."

Read from the page (page 6 of the PDF). The two cases are: (1) there exists M in G(d, CV, τ/C) such that L(M, P) ≤ Cε; (2) there exists no M in G(d, V/C, Cτ) such that L(M, P) ≤ ε/C. The number of data points is given as n := (N_p ln⁴(N_p/ε) + ln δ⁻¹)/ε², where N_p := V(1/τ^d + 1/(ε^{d/2} τ^{d/2})).

Read from the page (page 11 of the PDF, proof of Corollary 6). The sentence quoted above ends with the count CV(1/τ^d + 1/r^d), and the proof concludes that the number of net points is at most V/(c′ r^d) for all r in (0, τ]. The corollary itself states the same count for nets of radius √(τr), written CV(1/τ^d + 1/(τr)^(d/2)).

The sentence about bounds that are linear in the dimension d comes from Section 4.1 of the paper, on fitting k affine subspaces of dimension d. It is not about the manifold class, and it sets those bounds against the ones for fitting manifolds.

In the definition of a submanifold, the text conversion separates the letter C from its exponent, and the source itself writes both r and k for the number of derivatives. B_H is the unit ball of the Hilbert space H.

Used for: the one published test with a guarantee that we build on. Its definition of a submanifold is a closed set that a chart straightens near each point. Its class is bounded (dimension, volume, reach), its notion of nearness is mean squared distance, its answer is a choice between two cases of which at least one holds and both may, and its sample count does not involve the ambient dimension. Its Corollary 6 is the bridge from manifolds of bounded volume and reach to sets covered by a known number of balls. We cite that corollary and do not prove it in Lean.

### [NM10]
Hariharan Narayanan, Sanjoy Mitter. *Sample complexity of testing the manifold hypothesis.* Advances in Neural Information Processing Systems 23 (NIPS 2010). https://papers.nips.cc/paper_files/paper/2010/hash/8a1e808b55fde9455cb3d8857ed88389-Abstract.html

> "In this paper, we study statistical aspects of the question of fitting a manifold with a nearly optimal least squared error."

> "Given upper bounds on the dimension, volume, and curvature, we show that Empirical Risk Minimization can produce a nearly optimal manifold using a number of random samples that is independent of the ambient dimension of the space in which data lie."

> "We obtain an upper bound on the required number of samples that depends polynomially on the curvature, exponentially on the intrinsic dimension, and linearly on the intrinsic volume."

> "For constant error, we prove a matching minimax lower bound on the sample complexity that shows that this dependence on intrinsic dimension, volume ... and curvature is unavoidable."

Used for: the published lower bound in which the cost grows with the size of the class. It is stated for constant error, and the problem is fitting a manifold with small squared error, where ours is testing. Our own lower bounds have that dependence only through the square root of the number of balls, and only for the class of sets covered by balls. Only the abstract is relied on.

### [TACI26]
Alessandro Tamai. *Testing Algebraic Complete Intersections.* arXiv:2610.12288v1, 8 October 2026. https://arxiv.org/abs/2610.12288

> "we study the problem of testing whether the distribution is concentrated near a real algebraic complete intersection of prescribed dimension, bounded degree, and bounded condition number"

> "either certifies the nonexistence of such a manifold, up to a controlled relaxation of the approximation threshold, or returns a candidate regression manifold with controlled geometric complexity"

Used for: a second test with a guarantee, again for a bounded class and again with a gap. Only the abstract is relied on.

### [RDC25]
Michael Robinson, Sourya Dey, Tony Chiang. *Token embeddings violate the manifold hypothesis.* 39th Conference on Neural Information Processing Systems (NeurIPS 2025), as stated on the paper. arXiv:2504.01002v3, 22 October 2025. https://arxiv.org/abs/2504.01002

> "In many—if not most—AI research papers, a manifold hypothesis is tacitly assumed, that the data are concentrated near a low curvature manifold without boundary."

> "Classical Lagrange interpolation asserts that any finite sample of points can be fit exactly by a manifold. The resulting manifold may have extremely high curvature"

> "Failing to reject the null is uninformative"

> "we construct a practical implementation of hypothesis tests for manifolds and fiber bundles with a specified embedded reach"

> "only the slope changes that occur for radii less than the embedded reach correspond to rejections of the manifold or fiber bundle hypotheses"

> "these tests allow us to reject the structure assumed in our null hypothesis (smooth and regular), but do not permit us to infer an alternative"

> "all four token subspaces cannot locally be manifolds with large reach"

> "Fefferman et al. [2016] presented a test for whether data lie on a manifold with a specified embedded reach, but did not present the values of constants that are critical for practical implementation."

Used for: a published statement that any finite sample lies on a manifold of high curvature, which is our first theorem in words; a published test that is run on real data, assumes a reach, and says of itself that it can reject and cannot confirm; and the remark that the constants of [FMN16] have no stated values.

## Statements of the hypothesis

### [BCV13]
Yoshua Bengio, Aaron Courville, Pascal Vincent. *Representation Learning: A Review and New Perspectives.* arXiv:1206.5538v3, 23 April 2014. https://arxiv.org/abs/1206.5538

> "probability mass concentrates near regions that have a much smaller dimensionality than the original space where the data lives"

> "according to which real-world data presented in high dimensional spaces are expected to concentrate in the vicinity of a manifold M of much lower dimensionality"

Used for: a widely cited statement of the hypothesis. It is of the near kind and puts no bound on the manifold.

### [Brown23]
Bradley C. A. Brown, Anthony L. Caterini, Brendan Leigh Ross, Jesse C. Cresswell, Gabriel Loaiza-Ganem. *Verifying the Union of Manifolds Hypothesis for Image Data.* ICLR 2023. arXiv:2207.02862v3, 2 March 2023. https://arxiv.org/abs/2207.02862

> "the manifold hypothesis, which states that the data lies on an unknown manifold of low intrinsic dimension"

> "the union of manifolds hypothesis, which states that data lies on a disjoint union of manifolds of varying intrinsic dimensions"

> "first by confirming their supports are disconnected, and then by estimating the intrinsic dimension on each component, finding that there is indeed variation in these estimates"

> "The disjoint union of d-dimensional manifolds is a d-dimensional manifold (Lee, 2013): the possibility of having different intrinsic dimensions separates the union of manifolds hypothesis from the manifold hypothesis."

Used for: the union-of-manifolds version. It is stated in the on form with no bound, and it is supported by estimates of dimension, not by a test with a guarantee.

### [Loaiza24]
Gabriel Loaiza-Ganem, Brendan Leigh Ross, Rasa Hosseinzadeh, Anthony L. Caterini, Jesse C. Cresswell. *Deep Generative Models through the Lens of the Manifold Hypothesis: A Survey and New Connections.* Transactions on Machine Learning Research, September 2024. arXiv:2404.02954v2. https://arxiv.org/abs/2404.02954

> "One way of mathematically expressing this structure is by taking a literal interpretation of the ... manifold hypothesis; that is, assuming that"

> "being manifold-supported implies that it is not a full-dimensional density (i.e. with respect to the D-dimensional Lebesgue measure)"

> "simply concentrates most of its mass around a manifold – rather than all of it"

> "These works unanimously estimate the intrinsic dimension of images to be orders of magnitude smaller than their ambient dimension"

> "All these works provide explicit evidence supporting the manifold hypothesis."

Read from the page (page 7 of the PDF). The first passage continues, with symbols the text conversion scatters: the data distribution is supported on a d*-dimensional submanifold M, where 0 < d* < D and both M and d* are unknown.

Used for: the literal reading (all the mass on a manifold, nothing bounded), the known fact that a distribution on a lower-dimensional manifold has no density, the relaxed reading (most of the mass near a manifold), and the kind of evidence usually offered.

### [KWW24]
Bobak T. Kiani, Jason Wang, Melanie Weber. *Hardness of Learning Neural Networks under the Manifold Hypothesis.* arXiv:2406.01461v1, 3 June 2024. https://arxiv.org/abs/2406.01461

> "The manifold hypothesis presumes that high-dimensional data lies on or near a low-dimensional manifold."

> "We prove that learning is hard under input manifolds of bounded curvature"

> "additional assumptions on the volume of the data manifold alleviate these fundamental limitations"

Used for: a statement of the hypothesis as on or near, and a result of the same shape as ours for a different question (learning, not testing): which quantity is bounded decides the answer. Only the abstract is relied on.

### [vRR23]
Julius von Rohrscheidt, Bastian Rieck. *Topological Singularity Detection at Multiple Scales.* ICML 2023, as stated in the arXiv record. arXiv:2210.00069v4, 14 June 2023. https://arxiv.org/abs/2210.00069

> "The manifold hypothesis, which assumes that data lies on or close to an unknown manifold of low intrinsic dimension, is a staple of modern machine learning research."

Used for: one more statement of the hypothesis. The paper scores how far a neighbourhood is from Euclidean. We found no guarantee in it of the kind in [FMN16]; only the abstract and the passages that mention guarantees were read.

## Why bounds are imposed

### [KRW19]
Jisu Kim, Alessandro Rinaldo, Larry Wasserman. *Minimax Rates for Estimating the Dimension of a Manifold.* Journal of Computational Geometry 10(1), 2019 (venue from the arXiv record and the paper's header). arXiv:1605.01011v3, 31 December 2019. https://arxiv.org/abs/1605.01011

> "We impose several regularity conditions on the set of manifolds supporting the distribution in the class P, in order to make the problem analytically tractable and also to avoid pathological cases, such as space-filling manifolds."

> "a manifold with low reach may appear more space-filling than a manifold of the same dimension but with higher reach"

Used for: evidence that the statistics literature knows a manifold with nothing bounded can fill space, and assumes this away.

### [AKCMRW19]
Eddie Aamari, Jisu Kim, Frédéric Chazal, Bertrand Michel, Alessandro Rinaldo, Larry Wasserman. *Estimating the Reach of a Manifold.* arXiv:1705.04565v3, 8 April 2019. https://arxiv.org/abs/1705.04565

> "Estimating a manifold, or functionals of a manifold, requires regularity conditions."

> "is the largest number such that any point at distance less than"

> "The reach is affected by two factors: the curvature of the manifold and the width of the narrowest bottleneck-like structure of M"

> "The positive reach assumption is routinely imposed in the statistical analysis of geometric structures"

Used for: what the reach is and why it is assumed. The second passage is the middle of the definition: the reach of a set is the largest number such that any point at distance less than that number from the set has a unique nearest point on the set.

### [EED22]
Lucien Grillet, Juan Souto. *Effective Estimation of the Dimensions of a Manifold from Random Samples.* The title is as in the arXiv record; the PDF has the singular, Dimension. arXiv:2209.01839v2, 7 September 2022. https://arxiv.org/abs/2209.01839

> "we do need to have some a priori control on the local geometry: otherwise we could have a 1-dimesional submanifold so interwoven that it looks as a d-dimensional manifold for some d ⩾ 2"

> "We trust however that our data set is good enough"

Used for: a plain statement that with no control on the geometry a curve can pass for a manifold of any dimension (the misspelling in the first passage is the source's). The paper also proposes an estimator that needs no bound on the reach and describes it as heuristic; the second passage is from the assumption it states for that estimator.

### [AIE26]
Sirui Liu, Zongpeng Li, Baochun Li. *Almost-Isometric Embeddings of Graphs into Riemannian Manifolds.* arXiv:2611.29469v1, 22 November 2026. https://arxiv.org/abs/2611.29469

> "every finite metric space embeds with distortion arbitrarily close to 1 into a two-dimensional smooth closed surface whose topology and Riemannian metric may depend on the data"

> "For the manifold hypothesis to constrain finite intrinsic distance data, the candidate manifolds must therefore satisfy further conditions."

Used for: the closest result we found to our first claim. It appeared two weeks before this work and reaches the same conclusion for a different kind of data: a finite set of distances measured inside the manifold, where ours is a set of points, or a distribution, in the surrounding space. Only the abstract and introduction were read.

### [LON23]
Uzu Lim, Harald Oberhauser, Vidit Nanda. *HADES: Fast Singularity Detection with Local Measure Comparison.* arXiv:2311.04171v1, 7 November 2023. https://arxiv.org/abs/2311.04171

> "we prove that HADES correctly detects singularities with high probability when the data sample lives on a transverse intersection of equidimensional manifolds"

> "the following implications both hold for all i with probability at least q, when n is large enough"

Used for: a published detector of non-manifold points with a guarantee. The guarantee holds for large enough n, with constants that depend on the manifold, so it is not a guarantee at a stated sample size over an unbounded class.

## Evidence usually offered

### [Pope21]
Phillip Pope, Chen Zhu, Ahmed Abdelkader, Micah Goldblum, Tom Goldstein. *The Intrinsic Dimension of Images and Its Impact on Learning.* ICLR 2021, as stated in the arXiv record. arXiv:2104.08894v1, 18 April 2021. https://arxiv.org/abs/2104.08894

> "common natural image datasets indeed have very low intrinsic dimension relative to the high number of pixels in the images"

> "While the hypothesis that natural images lie on or near a low-dimensional manifold is controversial,"

> "There is an inherent uncertainty in estimating the ID of a given dataset. First, we cannot be sure if the dataset actually resembles a sampling of points on or near a manifold. Second, there are typically no guarantees that the sampling satisfies the conditions assumed by the ID estimators we are using."

Used for: the best-known measurement of intrinsic dimension on image data, and its authors' own statement of what the measurement does not establish.

## Methods we use

### [GPVW12]
Christopher R. Genovese, Marco Perone-Pacifico, Isabella Verdinelli, Larry Wasserman. *Minimax Manifold Estimation.* arXiv:1007.0549v3, 28 September 2011. https://arxiv.org/abs/1007.0549

> "We will make use of the following result due to LeCam (1973). The following version is from Lemma 1 of Yu (1997)."

> "are unobserved variables drawn from a distribution supported on a manifold"

> "In other words, the noise is perpendicular to the manifold."

Used for: the standard way to show that no procedure can succeed with few samples, by exhibiting two distributions that few samples cannot tell apart. Our lower bound is of this kind and is proved directly in Lean; we do not use the lemma as stated there. The second passage is from the paper's model of data as a point on a manifold plus noise. The third says what the noise is in that model: it is drawn on the normal to the manifold at the clean point, so it depends on that point. Our theorem on noise asks for noise that is independent of the clean point and has a density, and does not cover that model.

### [FW95]
Sally Floyd, Manfred Warmuth. *Sample Compression, Learnability, and the Vapnik-Chervonenkis Dimension.* Machine Learning 21, 269–304, 1995. https://link.springer.com/content/pdf/10.1007/BF00993593.pdf

> "We demonstrate that the existence of a sample compression scheme of fixed-size for a class C is sufficient to ensure that the class C is pac-learnable."

Used for: the idea behind our bound for the covering test. A covering of the sample is rebuilt from a few of the sample points, and the remaining points are independent of those few. Our bound is proved directly in Lean and does not use a theorem from this paper.

### [Mathlib20]
The mathlib Community. *The Lean mathematical library.* arXiv:1910.09336v2, 16 December 2019. https://arxiv.org/abs/1910.09336

No words quoted. Used for: the library our proofs build on. The measure-zero theorem we reduce to is Mathlib's `MeasureTheory.addHaar_image_eq_zero_of_det_fderivWithin_eq_zero`, read locally at the pinned revision.

## How the work was done

### [Carlini26]
Nicholas Carlini. *How to win a best paper award (or, an opinionated take on how to do important research).* 9 March 2026. https://nicholas.carlini.com/writing/2026/how-to-win-a-best-paper-award.html

> "Remember that the goal of a paper is to advance a single idea."

> "You want to de-risk the project as quickly as possible."

Used for: two rules the loop followed. The write-up makes one claim, and the first proofs were attempted before any chunk was written, hardest first.

### [Kassis26]
Timothy Kassis, Vinayak Agarwal, Yuhuan He, Darshil Patel, Aubrey M. Brueckner. *Scientific Agent Skills: A Library of Procedural Knowledge for Research Agents.* arXiv:2609.00065, 2026. https://arxiv.org/abs/2609.00065

No words quoted. Used for: the researcher model followed a writing procedure from this library. Title and authors are from the arXiv record.

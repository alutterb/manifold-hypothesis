## Wrong
None.

## Needs a qualification
1. **Line 176 drops the measurability condition again.** The sentence "a test that rarely rejects when the hypothesis is true rarely rejects anything (`no_refutation_exact`)" leaves out that the test's set of rejected samples must be measurable. The theorem has `hR : MeasurableSet R`, and line 166 lists it among the five theorems that need this. Fix: "a test with a measurable set of rejected samples that rarely rejects…".
2. **Lines 51 and 134 understate what is proved for tori.** Line 51 says "for it we prove nothing" and line 134 says "no theorem here applies". But two theorems apply to any class:
   - `not_onSet_of_isSubmanifold` covers every submanifold of lower dimension, tori included.
   - `no_confirmation_exact` does not mention a class at all.

   Line 49 says this, but line 134 has nothing near it to correct the impression. Fix: "none of the results in which the hypothesis holds, and not the result on refutation, applies".
3. **Line 150: "When N balls of radius r cover the ball, no bound can hold."** This is proved for the covered class only (`hypothesis_coveredSets_of_onSet`), and line 99 says so. Here it sits in a paragraph about a class inside the covered class. For a manifold class the uniform distribution on the ball can still fail by a margin, so nothing says that no bound can hold. Fix: add "for the covered class".
4. **Line 117: "What they use is far above what any test needs".** This can be read as saying our tests are wasteful, which is not proved. Chunk 06 says "we do not know where the truth lies". Fix: "far above the floors we prove for every test".
5. **Line 190: "it can make failure by a margin unlikely".** This reads as a claim about the data once the test accepts. What is proved is that the test accepts a distribution that fails by the margin with probability at most β, which is the point chunk 05 corrected. Fix: "and it rarely accepts a distribution that fails by a margin".
6. **Line 3 names the wrong chunk.** `no_confirmation_example` was presented in chunk 06, not chunk 05. The decision log will draw on this list, so the number matters.

## Wants more
1. **The table can show higher floors for the covered class itself.**
   - A test that must be right about every distribution is also right about every distribution on a ball of radius R > (2N − 1)(r + ε₁).
   - So `no_confirmation_stray_wide_ball` together with `six_thousand_fifteen_le` gives 6,015 for the close job with 100 balls. This holds in any dimension from one up and for any r and ε₁, not only in the unit ball of 100 or more dimensions as line 160 suggests. It would take a one-line corollary in Lean.
   - By my own arithmetic, not checked in Lean, rows 1 and 2 would rise to about 56 and 14.
   - Keeping 27, 5 and 1,632 as the floors that carry over to a manifold class would make the comparison in the table clearer.

## Verdict
Both wrong points and all six qualifications from round 1 are fixed. The new construction is correct and matches the prose: two separated lists of points, `mix_empirical_closedBall_le`, `sample_size_ge_of_mix`, and its two cases, a line and orthonormal vectors. I checked the hypotheses, the definitions of `mix`, `empirical` and `FarFromAll`, and the numbers 6,015 and 100/2^16 < 1/200. The build passes in the log and in my own run, with 302 declarations checked. What remains are small fixes of a clause each: one summary sentence drops a condition again, two statements of scope are too broad, two phrases invite a stronger reading than is proved, and one cross-reference names the wrong chunk.

SCORE: 91

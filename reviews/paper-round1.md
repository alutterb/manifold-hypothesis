## Wrong
None.

## Needs a qualification
1. **Table 1 and its notes drop conditions that the rest of the paper keeps (lines 57, 67, 68, 580).** Line 62 says the notes "say exactly what the cells claim", so these matter in the central display.
   - **Row 1, "No test refutes it or confirms it".** `no_refutation_exact` has `hR : MeasurableSet R`. The abstract, claim 1 and line 259 all carry that condition; the table does not. Fix: "No test with a measurable set of rejected samples refutes it, and no test confirms it, at any sample size."
   - **The "Rows 3 and 4" note.** It lost the sentence on the third gap, which the plan's second review asked to have in this note. "In one direction" only implies it. Fix: add one sentence: for manifolds the margin is measured against the covered class, so a distribution far from every manifold of the class but near some set covered by the balls is not caught.
   - **The "tests in row 4" note, and line 580.** For the covered class with data in a ball, `no_confirmation_stray_wide_ball` and `_orthonormal` need δ + g ≤ 1/2. So the floor grows without limit as g → 0 only when δ < 1/2. Line 549 says this; the two summaries don't. Fix: add "for δ < 1/2".

2. **Line 570, "as *Terms* said", points to a sentence that is no longer there.** Chunk 01 had "For any other set, `iid μ n A` is the outer measure." The assembled Terms section (line 117) dropped it. Several theorems allow any set of accepted samples: `no_confirmation`, `no_confirmation_exact` and the square bound. Without that sentence, a reader can't tell what their probabilities mean. Fix: restore the sentence at line 117.

3. **Accountability, line 697: what the quotation check did.** By default `check_quotes.py` skips any passage under 25 characters (line 39).
   - The ledger holds 63 quotations. "68" is the script's count after it splits at " ... " and at inner quotation marks.
   - Two of those 68 parts are under 25 characters: "These constants are" and "dimension".
   - In the write-up, "at least one must be", "a literal interpretation" and "when n is large enough" are also too short to be checked.
   
   Unless the run used a lower threshold, write "each quoted passage of 25 or more characters" and give the threshold. The second review of chunk 09 asked for this.

4. **Line 695, "suggested four results", is too low a count.** By the paper's own decision log and attempts list, reviews led to at least seven proved results:
   - `IsSubmanifold.locallyLowerDim` (plan, round 1);
   - `exists_hypothesis_coverAccept_le` and the square bound (plan, round 2);
   - `IsGraphCurve.eVariationOn_eq_top` (chunk 01);
   - the floors from separated points (chunk 08, round 1);
   - the corollary for a test promised nothing (chunk 08, round 2);
   - the collision test (chunk 09, round 1).
   
   The figure of four came from the last review. Write "several results" or give the count.

## Wants more
1. **The word "reach".** The abstract and claim 5 use it as a noun before it is defined. Claim 5 also uses it as a verb right beside the noun: "they reach manifolds of bounded volume and reach". A short definition in the ledger preamble, and a different verb such as "carry over to", would help.
2. **Line 156.** It cites `Hypothesis.mono` for a class that contains the moved spheres. Add what lines 514 and 597 say: this step is read off the proof and is not stated in Lean.
3. **The letter R in *What no test can do*.** It names the ball's radius at line 379 and the set of rejected samples at line 383. Rename one of them.

## Verdict
All twelve parts are present and in order. They agree with each other and with the passed chunks, and I found no claim that a passed chunk did not make. I checked the cited theorems, hypotheses included, and the numbers: the ledger quotations, Table 2 (27, 5, 1,632; 56, 14, 6,015; 10), the collision test and the worked tests. The build passes both in the log and in my own run, with 333 declarations audited. What remains are clauses that assembly dropped or miscounted, and each needs only a sentence.

SCORE: 91

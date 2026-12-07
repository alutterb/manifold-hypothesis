## Wrong
None.

## Needs a qualification
1. **The summary drops the condition ε > 0** (`chunks/07-compact.md:48`). The sentence "The reading *near* is true of every sample and every distribution" comes straight after the sentence saying that at distance zero the hypothesis fails for every distribution with a density. The theorem behind it, `hypothesis_compactSubmanifolds`, needs ε > 0, and it needs δ > 0 unless the mass sits on a compact set. Line 42 states both conditions. Add "at every distance ε > 0" here too.

## Wants more
1. **Say which earlier text this chunk overrides.** Several earlier passages still say that nothing is proved for a compact manifold or a dimension above one:
   - chunk 01, "The choice has two limits";
   - chunk 02, "What these theorems do not say";
   - the plan's claim 1 row, in its "What would show it false" column;
   - the plan's "What could sink it" bullet on curves.

   The plan's chunk list also gives 07 to "breaks". One sentence in the header naming the overridden sentences, and the parts of the write-up this chunk feeds, would stop the assembled paper from contradicting itself.
2. **Line 58 undersells what a larger class inherits.** It says a larger class keeps only "the results in which the hypothesis holds". The no-refutation result carries over too, because a test that is careful on every member of a larger class is careful on every moved sphere. No-confirmation carries over to any class of sets of volume zero. Saying this shows that all of rows 1 and 2 survive a larger class.
3. **The "routine construction" sentence has no source** (line 17). The text is honest that no source was opened. If one is opened, the homogeneity lemma in Milnor's *Topology from the Differentiable Viewpoint* is the standard reference, and it could go in the ledger.
4. **The restriction to the usual distance comes from the proof** (line 60). Neither compactness nor the chart definition depends on which norm ℝ^D carries, so the compact class is the same under every norm. A clause could say so, marked as not proved in Lean.
5. **The open question in line 62 may be half answerable.** For d ≥ 2, a thin tube around a closed curve through the sample has volume as small as one likes. That suggests a bound on volume alone gives no content in dimension two and above. With a Lean proof, this would settle half of the question the chunk leaves open.

## Verdict
Every theorem the chunk names says what the prose says, including the hypotheses 1 ≤ d < D and the inner-product space behind "the usual distance". I read `Compact.lean` against the text. The sphere chart, the shear and its inverse, the choice of q(y), and the radius R = 1 + Σ|τ(y)| all match the description. The worked example checks out:
- g(0) = −2, g(1) = 1 − √3, g(2) = 0;
- the shear carries the three circle points to the three sample points;
- with ℓ the first coordinate, the Lean radius would be 4.

I reran `lake build --dir=lean`: it completed successfully (18279 jobs), and the audit reports only the three standard axioms. The chunk is clear and honest that its results were proved after chunk 04 passed review and were not predicted. One small qualification remains.

SCORE: 93

## Wrong
None.

## Needs a qualification
1. **Line 125, and lines 47 and 129: the alternative distributions sit far outside any bounded region.**
   - `exists_alternative` spreads mass over a ball of radius (2N + 1)(r + ε) + 1.
   - `exists_spread` uses a ball of radius N(r + ε₁)/g + 1. For the close job with r + ε₁ = 1/10, that radius is 2,001.
   - So the bounds hold only for a test whose guarantee covers distributions with mass that far out. The manifolds of G(d, V, τ) lie in the unit ball, and real data are usually bounded.
   - For a test promised only on a bounded region, the conclusion can fail. Suppose one ball of the class covers the whole region. Then every distribution there satisfies the hypothesis, and the test that accepts every sample does the job with n = 0.
   - **Fix:** add a sentence at line 125 and one in the last section. For example: "The distributions our proofs build put mass far outside the unit ball, so these bounds are for tests whose guarantees cover all of ℝ^D. We prove none for data confined to a bounded region."
   - In the same place, "The lower bounds apply" should read "The bounds from the margin apply". Line 87 says the bound in the size of the class does not carry over to manifolds.
2. **Line 71: the forecast's verdict drops a condition.** The sentence "The leftover g that a test with n samples can handle is then at least of order the square root of δ/n" rests on `no_confirmation_stray_sq`. That theorem needs a measurable acceptance set and β < (1 − α)². For any test at all, the proved floor is still of order 1/n, which agrees with the forecast. This sentence will carry the outcome of the expected answer into the abstract. **Fix:** write "a test with a measurable set of accepted samples".
3. **Line 107: [NM10] says more than the ledger supports.**
   - "With error measured by mean squared distance": none of the three [NM10] passages in the ledger says this. Add the abstract's words that do to the ledger, or drop the clause.
   - The ledger's sentence opens "For constant error". Add that to "the published answer is that the size of the class must enter".
4. **Line 121: the count is off.** The line says our tests are "weaker in one respect", then gives a second weakness: "They also are not algorithms". Write "two respects".

## Wants more
1. **Line 113: symbols clash.** The [FMN16] formula uses δ for the chance of a wrong answer and ε for a bound on a mean squared distance. The rest of the chunk uses δ for stray mass and ε for a distance. Rename δ there (β, as for our tests), or say these are the paper's symbols.
2. **Line 105: where the gap probably comes from.** Much of the factor 1/δ likely comes from Hoeffding's inequality, which ignores that the stray count has variance of about nδ. A variance-aware (Chernoff) bound would put the tolerant test's cost at about η·N·ln n/g² and shrink the gap to order N·ln n. One sentence saying so, marked as expected and not proved, would help the reader.
3. **The table's last column.** Say why the floor of 10 also applies to the rows with stray mass. A test that accepts at (ε, δ) accepts every distribution that sits on a member (`Hypothesis.mono`). Also say that this floor, like 1,632, needs a measurable rejection set.
4. **Line 71: credit the review.** The plan's second review suggested the order δ/g² (`reviews/00-plan-round2.md`, wants more 1). The plan took that up as its expectation before `a4b1a39`. Saying so here helps part 11.
5. **Line 119: "a reason" for [FMN16]'s gap is by analogy.** Its gap is in mean squared distance and in the class bounds, and our theorems treat neither. A few words would keep the sentence from reading as a proof.

## Verdict
I read every theorem and definition the chunk names, and each says what the prose says, hypotheses included. The build passes in this round's log and in my own run, with 262 declarations audited.

Every worked number checks:
- 9·ln 19 ≈ 26.50, 94·ln 19 ≈ 276.8 and (11/8)·ln 19 ≈ 4.05
- 564·ln(361/20) ≈ 1,631.7
- √90 ≈ 9.5 and √9,000 ≈ 94.9
- the close-job test: 10,450,000 ≤ 10,500,000, then 10,950,000 ≤ 10,999,994.5, then 2,025 ≥ 1,914.4

The commit list supports the dating of A9, A10 and the two later results. Nothing is wrong, and the counting explanation of the square is easy to hold in one's head. The first qualification matters most: line 125 and the last section should say that the bounds rest on alternatives far outside any bounded region.

SCORE: 92

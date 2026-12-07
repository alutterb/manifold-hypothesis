## Wrong
1. **Standing prediction 2 (line 85) is already false as written.** It says no test meets both error conditions of `sq_ge_of_covered` with far fewer than N samples. A simple collision test does.
   - **The test.** Reject when no two of the n sample points are within 2r of each other. That set of samples is open, so it is measurable.
   - **It rarely rejects the data it should accept.** If the mass sits on N closed balls of radius r, two points in the same ball are within 2r of each other. So the test rejects only when the n points land in n different balls. That has probability at most (1 − 1/N)(1 − 2/N)…(1 − (n−1)/N) ≤ exp(−n(n−1)/(2N)), which is at most α once n(n−1) ≥ 2N·ln(1/α).
   - **It rejects some distribution.** Take the uniform distribution on K points spaced more than 2r apart. The test rejects it whenever no point is drawn twice, which has probability at least 1 − n²/(2K). For large K that is at least 1 − β.
   - **The count.** With α = β = 1/20, N = 10,000 needs about 246 samples, against N^0.9 ≈ 3,981. So the bound √N is the right order for those conditions, up to a factor of about √ln(1/α), and the counterexample the prediction names already exists.
   - **Fix.** Restate the forecast for the job of claim 3, where the test must reject every distribution that fails by a fixed margin. The analogy with counting the values a distribution takes is about that job. For the conditions of `sq_ge_of_covered`, say that √N is the right order.
2. **The decision log miscounts the declined suggestions (line 76).** It says one review suggestion was declined. At least three were:
   - chunk 02: give the length of the curve as a number;
   - chunk 03: one example each of a distribution for which the reading holds and fails (`chunks/03-exact.md:102`);
   - chunk 07: cite Milnor for the routine construction (`chunks/07-compact.md:70`).

   List all three.

## Needs a qualification
1. **Standing prediction 3, last sentence (line 86).** `no_refutation_exact` needs a measurable set of rejected samples and a class that contains the graph curves. It also concludes something different from what the sentence says. It does not show that such a test has no guarantee on its false alarm rate. It shows that if the test has one, it rejects every distribution at most that often. Fix: "By `no_refutation_exact`, if its class contains the graph curves and its set of rejected samples is measurable, a guarantee on its false alarm rate would make it reject every distribution at most that often."
2. **What the commits can date (lines 21, 64 and 66).**
   - `9815a6f` (03:56) is given as the answer to the plan's first review, but that review was committed at 04:15 (`6c659d1`). The plan itself says that for its two reviews the commits do not show the order. Carry that clause here.
   - Line 64 dates the opening of the sources by the ledger's commit. That commit shows only when the ledger was committed. Also, [Carlini26] is a ledger source, and it guided the 01:57 step. `records/predictions.md` says only that no paper *on the manifold hypothesis* had been opened. Say "sources on the manifold hypothesis" in line 64 and in the abstract.
3. **Claim 4 (line 32): the floors for data in the unit ball are for 100 balls.** The thresholds of 16 and 100 dimensions come from 100/2^16 < 1/200 and from 100 orthonormal vectors. With 10^6 balls in 16 dimensions the share is about 15, so the condition fails. The floors for the whole space in the sentence before hold for any N, so a reader may carry that over. Add "with 100 balls", and write r + ε₁ for the 1,632 case.
4. **Claim 1, the falsifier column (line 29).** The Lean statements cover a class that contains the graph curves, or all compact real-analytic submanifolds of some dimension. A class that contains only the moved spheres is covered by the proof and not by a Lean statement, as chunk 08 says. Add that clause.

## Wants more
1. **The floors 27, 5 and 1,632 do not need Corollary 6.** The members of G(d, V, τ) lie in the unit ball, so the class is inside `coveredSets 1 1`. Those three floors depend on neither N nor r. Claim 5 could rest that part on Lean and the definition of the class.
2. **The collision test could go into Lean.** It would show that `sq_ge_of_covered` is tight, and turn one open gap under *Where it fails* into a result.
3. **Define two terms above the ledger.** Define "stray mass" and "fails by a margin" in the sentence that already defines distribution, sample and test.
4. **Abstract wording.** In "within any chosen positive distance of one", the word "one" reads like the number. Write "of such a curve or manifold".
5. **Reproduction (line 108).** The audit line begins `info: Audit.lean:46:0:`, and `Build completed successfully` is a separate last line.
6. **Decision log (line 71).** "Every dimension below D" should be "every dimension from 1 to D − 1".

## Verdict
The new theorem `no_confirmation_stray_whole_space` says what the chunk says, and its three numbers check out by my arithmetic: 19·ln 19 ≈ 55.9, (75/16)·ln(361/20) ≈ 13.6 and 2,079·ln(361/20) ≈ 6,014.9. The build passes with 308 declarations checked, both in the log and in my own run. The abstract, the ledger and the record of predictions match the theorems and the order of the commits. Two things are wrong. Standing prediction 2 is already refuted by a collision test, and the decision log miscounts the declined suggestions. Both are quick to fix, and each qualification needs only a clause.

SCORE: 85

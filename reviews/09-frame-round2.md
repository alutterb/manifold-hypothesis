## Wrong
None.

## Needs a qualification
1. **The abstract and claim 5 now disagree (lines 29 and 41).** The abstract says our theorems reach classes of manifolds with bounded volume and reach "only through a cited result". Claim 5 now says, correctly, that the floors 27, 5 and 1,632 reach the class of [FMN16] without Corollary 6. Its manifolds lie in the unit ball by definition, so the class sits inside `coveredSets 1 1`, and `no_confirmation_of_subset`, `no_confirmation_stray` and `no_confirmation_stray_sq` hold for any such class. **Fix:** "which our tests reach only through a cited result, and our lower bounds through its definition of the class, in one direction…".

2. **What the quote script checks (line 110).** The text says `loop/check_quotes.py` checked each quotation against "the saved text of its source". The script does less:
   - It reads every `*.txt` under the sources folder into one pooled text.
   - By default it skips passages shorter than 25 characters.
   - It compares after normalising spacing and typography, and as a last resort it ignores all spaces and hyphens.

   So it shows that each longer passage appears in some saved source, not in the source it is attributed to. **Fix:** "checked that every quoted passage of 25 or more characters in the ledger appears, up to spacing and typography, in the saved texts of the sources. It does not check which source a passage comes from."

3. **The reviewer's part in Accountability (line 108).** The decision log credits reviews with suggesting four results that were then proved:
   - the 1/g² rate with stray mass (plan, round 2);
   - the separated points for the covered class (chunk 08, round 1);
   - the corollary for a test promised nothing (chunk 08, round 2);
   - the collision test (this chunk, round 1).

   Part 11 says only that the reviewer read the chunks, ran the build and gave scores. **Fix:** add one sentence: "Its reviews also suggested four results that the researcher model then proved; the decision log names them."

4. **"Is open" in claim 4's status (line 40).** Standing prediction 2 says the researcher model remembers published results that put the cost of the first job near N.
   - As I recall (I can't check this here), lower bounds of about N/log N are in print for telling a distribution on at most N values from one far from all such distributions (Valiant and Valiant, 2011).
   - Place the support points on a line, more than 4(r + ε) apart. Then the first job of claim 3 contains that problem.

   So "open" may be false as a statement about the field. **Fix:** "is not settled here; see standing prediction 2".

## Wants more
1. **Abstract, sentence 2.** It uses "stray mass" before line 33 defines it. A few words would let the abstract stand alone, for example "with part of the mass allowed to lie away from the manifold".
2. **Standing prediction 2.** If the remembered results carry over, the forecast is already settled in print once a person checks the reduction. One sentence saying so would help the author decide whether to commit to it.
3. **Claim 1, evidence column.** Add `onSet_compactSubmanifold_of_finite` and `hypothesis_compactSubmanifolds_of_compact`, which the compact half of the claim uses.

## Verdict
Both new results say what the chunk says, hypotheses included, and every number checks:
- Collision test: 25·24 = 600 ≥ 200·ln 20 ≈ 599.1, and 246·245 = 60,270 ≥ 59,915. Both are the least such n.
- Their floors: 10 and 95.
- New floors for the covered class: 19·ln 19 ≈ 55.9, (75/16)·ln(361/20) ≈ 13.6, and 2,079·ln(361/20) ≈ 6,014.9.

Both wrong points and all four qualifications from round 1 are fixed, and the list of declined suggestions now matches the reviews. The build passes in the log and in my own run, with 333 declarations audited. Each remaining point needs only a sentence or less.

SCORE: 92

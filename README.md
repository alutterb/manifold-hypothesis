# manifold-hypothesis

A research loop on one question, in the author's words:

> Can we set an auto research loop to try to prove or disprove the manifold hypothesis?

The manifold hypothesis says that real data lie on or near a low-dimensional manifold. It is a claim about data, so no proof can settle it for all data. This loop makes the hypothesis precise. It then proves, in Lean, which precise versions hold for all data, which fail, which no test can decide, and which a sample can refute and at what cost in samples. It is theory only. There is no experiment and no dataset.

## What it found

The write-up is `paper.md`. Its headline is that the manifold hypothesis says nothing a sample can check until the manifold is bounded.

- With no limit on the manifold's size and bending, every finite sample lies on a smooth curve, and on a compact manifold of any dimension from one up to one less than that of the space. Every probability distribution has all but any chosen positive fraction of its mass within any chosen positive distance of such a curve or manifold.
- Read exactly, as all of the mass on a manifold of lower dimension than the space whose charts have a continuous derivative, the hypothesis is false for every distribution with a density. With no limit on the manifold's size and bending, it is true for every distribution with finitely many values. No test on a sample can confirm it, and none with a measurable set of rejected samples can refute it.
- With a limit, here the sets that a fixed number of balls can cover, the hypothesis is true of some data and false of others. A test on a sample can tell data that satisfy it from data that miss it by a margin, and the number of samples is stated. No test can do so without a margin.

The limits are in the paper's part *Where it fails*. The main one is that the results with a limit are proved for sets covered by balls, and the tests carry over to manifolds of bounded volume and reach only through a published result that is cited and not checked in Lean.

## How the loop works

A researcher model writes a plan and then one chunk at a time. A separate reviewer model reads each chunk, gives feedback and a score from 0 to 100. A chunk passes at 90 or higher and is revised otherwise. When every chunk has passed, the paper is assembled from the chunks and reviewed as a whole. The researcher is Claude Fable 5.2 at maximum effort. The reviewer is Claude Opus 5.5 at max effort. Each round it runs as a new read-only session that can read the repository and run the Lean build, and that knows nothing of earlier rounds beyond the files it is handed (`loop/review.sh`, `loop/reviewer-prompt.md`).

The loop has finished. Every step passed, with these scores. A score of 90 or higher passes.

| Step | Rounds | Scores |
| --- | --- | --- |
| Plan (`chunks/00-plan.md`) | 2 | 80, 91 |
| 01. Terms | 1 | 91 |
| 02. With nothing bounded | 1 | 93 |
| 03. On a manifold, read exactly | 1 | 92 |
| 04. A bound gives the hypothesis content | 1 | 92 |
| 05. A test on a sample | 1 | 92 |
| 06. What no test can do | 1 | 92 |
| 07. Compact manifolds of any dimension | 1 | 93 |
| 08. Attempts to break it, where it fails | 2 | 86, 91 |
| 09. Title, abstract, ledger, predictions, decisions | 2 | 85, 92 |
| Write-up (`paper.md`) | 1 | 91 |

A review that passed a step often still asked for small changes. They were made afterwards. Each chunk ends with a list of them, and those of the write-up are in its decision log.

`milestones.json` on the `loop-progress` branch lists the same steps in plain words. Its dates, and the times in the commit lists under `reviews/`, are in UTC.

No person has checked the claims. The commits and the review files are the dated record.

## Layout

| Path | What it holds |
| --- | --- |
| `paper.md` | The write-up, assembled from the chunks and reviewed as a whole. |
| `chunks/` | The plan and the chunks, each reviewed on its own. |
| `reviews/` | The reviewer's output for every round, with the Lean build log and the list of commits of that round. Never edited. |
| `lean/` | The Lean 4 project that states and proves the mathematics. |
| `records/predictions.md` | Predictions written down before any proof was tried or any source on the manifold hypothesis opened. |
| `sources/ledger.md` | Every cited source, with its link and the exact words relied on. |
| `loop/` | The review script, the reviewer's instructions, and two small scripts that save a source as text and check quotations against it. |

## Check it yourself

The mathematics, with Lean 4 and Mathlib (the toolchain is pinned in `lean/lean-toolchain`):

```
cd lean && lake exe cache get && lake build
```

The first command downloads Mathlib's compiled files. The build fails if any proof is unfinished or any axiom is added beyond Lean's standard three (`lean/Audit.lean`).

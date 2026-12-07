# manifold-hypothesis

A research loop on one question, in the author's words:

> Can we set an auto research loop to try to prove or disprove the manifold hypothesis?

The manifold hypothesis says that real data lie on or near a low-dimensional manifold. It is a claim about data, so no proof can settle it for all data. This loop makes the hypothesis precise. It then proves, in Lean, which precise versions hold for all data, which fail, which no test can decide, and which a sample can refute and at what cost in samples. It is theory only. There is no experiment and no dataset.

## How the loop works

A researcher model writes a plan and then one chunk at a time. A separate reviewer model reads each chunk, gives feedback and a score from 0 to 100. A chunk passes at 90 or higher and is revised otherwise. When every chunk has passed, the paper is assembled from the chunks and reviewed as a whole. The researcher is Claude Fable 5.2 at maximum effort. The reviewer is Claude Opus 5.5 at max effort. Each round it runs as a new read-only session that can read the repository and run the Lean build, and that knows nothing of earlier rounds beyond the files it is handed (`loop/review.sh`, `loop/reviewer-prompt.md`).

The loop is in progress. `milestones.json` on the `loop-progress` branch lists the steps that have passed. Its dates, and the times in the commit lists under `reviews/`, are in UTC.

No person has checked the claims. The commits and the review files are the dated record.

## Layout

| Path | What it holds |
| --- | --- |
| `chunks/` | The plan and the chunks, each reviewed on its own. |
| `reviews/` | The reviewer's output for every round, with the Lean build log and the list of commits of that round. Never edited. |
| `lean/` | The Lean 4 project that states and proves the mathematics. |
| `records/predictions.md` | Predictions written down before any proof was tried or any source opened. |
| `sources/ledger.md` | Every cited source, with its link and the exact words relied on. |
| `loop/` | The review script, the reviewer's instructions, and two small scripts that save a source as text and check quotations against it. |

## Check it yourself

The mathematics, with Lean 4 and Mathlib (the toolchain is pinned in `lean/lean-toolchain`):

```
cd lean && lake exe cache get && lake build
```

The first command downloads Mathlib's compiled files. The build fails if any proof is unfinished or any axiom is added beyond Lean's standard three (`lean/Audit.lean`).

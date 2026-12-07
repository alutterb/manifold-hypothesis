module

public import ManifoldHypothesis.Untestable

/-!
# The size of the class enters the cost of every test

`Testing.lean` and `Tolerant.lean` bound from below the number of samples any test needs. Those
bounds do not involve the number of balls `N`. This file gives one that does, for the class of
sets covered by `N` balls.

1. `reject_le_of_covered`: let a test reject with probability at most `α` every distribution
   that sits on a set covered by `N` balls. With `n ≤ N` samples, the probability `p` that it
   rejects any distribution at all satisfies `(1 - n ^ 2 / N) * p ≤ α`. The reason is that `N`
   points drawn from any distribution are covered by `N` balls, one on each point, and `n` picks
   from them rarely pick the same point twice.
2. `sq_ge_of_covered`: so a test that rejects some distribution with probability at least
   `1 - β` needs `n ^ 2 ≥ (1 - α - β) * N`.

The argument is that of `Untestable.lean`, with a list of `N` points in place of a long list. It
uses that any `N` points lie on a member of the class. That is false for a class of manifolds of
bounded volume and reach, so these two theorems say nothing about such a class.
-/

@[expose] public section

open Set Metric MeasureTheory
open scoped ENNReal NNReal

namespace ManifoldHypothesis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- A pick from a list of `N` points satisfies the hypothesis for the class covered by `N` balls
exactly: one ball on each point covers the list. -/
theorem hypothesis_coveredSets_empirical {N : ℕ} {r : ℝ} (hr : 0 ≤ r) (Y : Fin N → E) :
    Hypothesis (coveredSets N r) (empirical Y) 0 0 :=
  ⟨range Y, ⟨Y, fun _ hx => by
    obtain ⟨j, rfl⟩ := hx
    exact mem_iUnion.2 ⟨j, mem_closedBall_self hr⟩⟩, (onSet_empirical Y).nearSet 0 0⟩

/-- **Too few samples for the size of the class.** Let `R` be the set of samples of size `n ≤ N`
on which a test rejects. Suppose it rejects with probability at most `α` every distribution that
sits on a set covered by `N` balls of radius `r`. Then for every distribution `ν` at all, the
probability `p` that it rejects `n` draws from `ν` satisfies `(1 - n ^ 2 / N) * p ≤ α`. -/
theorem reject_le_of_covered {n N : ℕ} (hN : 0 < N) (hnN : n ≤ N) {r : ℝ} (hr : 0 ≤ r)
    {R : Set (Fin n → E)} (hR : MeasurableSet R) {α : ℝ}
    (h : ∀ μ : Measure E, IsProbabilityMeasure μ → Hypothesis (coveredSets N r) μ 0 0 →
      (iid μ n).real R ≤ α)
    (ν : Measure E) [IsProbabilityMeasure ν] :
    (1 - (n : ℝ) ^ 2 / N) * (iid ν n).real R ≤ α := by
  obtain ⟨Y, hY⟩ := exists_empirical_iid_real_ge ν hN hnN hR
  exact hY.trans (h (empirical Y) (empirical_isProbabilityMeasure hN Y)
    (hypothesis_coveredSets_empirical hr Y))

/-- **Every test of a class covered by `N` balls needs about `√N` samples.** Suppose a test
rejects with probability at most `α` every distribution that sits on a set covered by `N` balls
of radius `r`, and rejects some distribution with probability at least `1 - β`. Then
`n ^ 2 ≥ (1 - α - β) * N`. -/
theorem sq_ge_of_covered {n N : ℕ} (hN : 0 < N) {r : ℝ} (hr : 0 ≤ r) {R : Set (Fin n → E)}
    (hR : MeasurableSet R) {α β : ℝ}
    (h : ∀ μ : Measure E, IsProbabilityMeasure μ → Hypothesis (coveredSets N r) μ 0 0 →
      (iid μ n).real R ≤ α)
    (ν : Measure E) [IsProbabilityMeasure ν] (hν : 1 - β ≤ (iid ν n).real R) :
    (1 - α - β) * N ≤ (n : ℝ) ^ 2 := by
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  set p : ℝ := (iid ν n).real R with hp
  have hp1 : p ≤ 1 := measureReal_le_one
  -- the error `α` is not negative, because some distribution satisfies the hypothesis
  have hα : 0 ≤ α :=
    measureReal_nonneg.trans (h (empirical fun _ : Fin N => (0 : E))
      (empirical_isProbabilityMeasure hN _) (hypothesis_coveredSets_empirical hr _))
  rcases le_or_gt n N with hnN | hnN
  · have hmain := reject_le_of_covered hN hnN hr hR h ν
    rw [← hp] at hmain
    have hq : (n : ℝ) ^ 2 / N * N = (n : ℝ) ^ 2 := div_mul_cancel₀ _ hNR.ne'
    have hq0 : 0 ≤ (n : ℝ) ^ 2 / N := by positivity
    by_cases hbig : 1 ≤ (n : ℝ) ^ 2 / N
    · nlinarith
    · have hbig' : 0 ≤ 1 - (n : ℝ) ^ 2 / N := by linarith
      nlinarith [mul_le_mul_of_nonneg_left hν hbig']
  · have h1 : (N : ℝ) ≤ n := by exact_mod_cast hnN.le
    have h2 : (1 : ℝ) ≤ n := by exact_mod_cast (Nat.succ_le_of_lt (hN.trans hnN))
    nlinarith

end ManifoldHypothesis

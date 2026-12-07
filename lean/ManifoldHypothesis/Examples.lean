module

public import ManifoldHypothesis.Untestable

/-!
# Worked numbers

Three instances of the general theorems, with the numbers the write-up quotes. They are stated
here so that Lean checks the arithmetic as well.

1. `stdGaussian_sixteen_not_hypothesis`: the standard Gaussian in 16 dimensions fails the bounded
   hypothesis for a million balls with `r + ε ≤ 1`, even when four fifths of the mass may stray.
2. `covering_test_example`: with 100 balls, the covering test on 20,000 samples accepts with
   probability at most 1/20 any distribution that leaves a twentieth of its mass away from every
   member of the class.
3. `no_confirmation_example`: no test does the same job with fewer than 27 samples, whatever the
   number of balls.
-/

@[expose] public section

open Set Metric MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace ManifoldHypothesis

/-- **A spread-out distribution fails a bounded version.** Take the standard Gaussian in 16
dimensions and the class of sets covered by a million balls of radius `r`. If `r + ε ≤ 1`, no
set of the class has more than a tenth of the mass within `ε` of it (`stdGaussian_sixteen`), so
the hypothesis fails even with four fifths of the mass allowed to stray. -/
theorem stdGaussian_sixteen_not_hypothesis {r ε : ℝ} (hr : 0 ≤ r) (hε : 0 ≤ ε)
    (hrε : r + ε ≤ 1) :
    ¬ Hypothesis (coveredSets 1000000 r) (stdGaussian (EuclideanSpace ℝ (Fin 16))) ε (4 / 5) := by
  refine not_hypothesis_of_forall_le (m := ENNReal.ofReal (1 / 10))
    (fun M hM => stdGaussian_sixteen hM hr hε hrε) ?_
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num), ← ENNReal.ofReal_one]
  exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by norm_num)

section Tests

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- `5 ^ 31 < 2 ^ 72`, so `31 * log 5 < 72 * log 2`. -/
theorem log_five_lt : 31 * Real.log 5 < 72 * Real.log 2 := by
  have h : Real.log ((5 : ℝ) ^ 31) < Real.log ((2 : ℝ) ^ 72) :=
    Real.log_lt_log (by positivity) (by norm_num)
  rwa [Real.log_pow, Real.log_pow] at h

/-- `2 ^ 21 < 19 ^ 5`, so `21 * log 2 < 5 * log 19`. -/
theorem log_nineteen_gt : 21 * Real.log 2 < 5 * Real.log 19 := by
  have h : Real.log ((2 : ℝ) ^ 21) < Real.log ((19 : ℝ) ^ 5) :=
    Real.log_lt_log (by positivity) (by norm_num)
  rwa [Real.log_pow, Real.log_pow] at h

/-- **Twenty thousand samples are enough for 100 balls.** Suppose every set covered by 100 balls
of radius `r` leaves at least a twentieth of the mass of `μ` farther than `r + 2 * ε` away. Then
the covering test with radius `r + ε`, run on 20,000 independent draws, accepts with probability
at most 1/20. The dimension of the space does not enter. -/
theorem covering_test_example [SecondCountableTopology E] {μ : Measure E}
    [IsProbabilityMeasure μ] {r ε : ℝ} (hr : 0 ≤ r) (hε : 0 ≤ ε)
    (h : FarFromAll μ 100 r (r + 2 * ε) (1 / 20)) :
    (iid μ 20000).real (coverAccept 100 (r + ε) 20000) ≤ 1 / 20 := by
  refine covering_test_rejects_of_sample_size (by norm_num) (by norm_num) hr hε (by norm_num)
    (by norm_num) (by norm_num) h ?_
  have h2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have h5 := log_five_lt
  have hn : Real.log ((20000 : ℕ) : ℝ) = 5 * Real.log 2 + 4 * Real.log 5 := by
    have : ((20000 : ℕ) : ℝ) = 2 ^ 5 * 5 ^ 4 := by norm_num
    rw [this, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    norm_num
  have hβ : Real.log (1 / (1 / 20 : ℝ)) = 2 * Real.log 2 + Real.log 5 := by
    have : (1 / (1 / 20 : ℝ)) = 2 ^ 2 * 5 := by norm_num
    rw [this, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    norm_num
  rw [hn, hβ, div_le_iff₀ (by norm_num)]
  push_cast
  linarith

variable [FiniteDimensional ℝ E] [Nontrivial E]

/-- **Twenty-six samples are not enough, for any number of balls.** Suppose a test on `n`-samples
accepts some distribution `μ` with probability at least 19/20, and accepts with probability at
most 1/20 every distribution that leaves at least a twentieth of its mass farther than `ε` from
every set covered by `N` balls of radius `r`. Then `n ≥ 27`. -/
theorem no_confirmation_example (vol : Measure E) [vol.IsAddHaarMeasure] (μ : Measure E)
    [IsProbabilityMeasure μ] (N : ℕ) {r ε : ℝ} (hr : 0 ≤ r) (hε : 0 ≤ ε) {n : ℕ}
    (A : Set (Fin n → E)) (hμA : 1 - 1 / 20 ≤ (iid μ n).real A)
    (hrej : ∀ ν : Measure E, IsProbabilityMeasure ν → FarFromAll ν N r ε (1 / 20) →
      (iid ν n).real A ≤ 1 / 20) :
    27 ≤ n := by
  have e : (1 : ℝ) / 10 / 2 = 1 / 20 := by norm_num
  have h := no_confirmation vol μ N (η := 1 / 10) (α := 1 / 20) (β := 1 / 20) hr hε (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) A hμA fun ν hν hfar => hrej ν hν (e ▸ hfar)
  have h19 : ((1 : ℝ) - 1 / 20) / (1 / 20) = 19 := by norm_num
  have h9 : ((1 : ℝ) - 1 / 10) / (1 / 10) = 9 := by norm_num
  rw [h19, h9] at h
  have h2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hlog := log_nineteen_gt
  have hreal : (26 : ℝ) < n := by linarith
  have hnat : 26 < n := by exact_mod_cast hreal
  omega

end Tests

end ManifoldHypothesis

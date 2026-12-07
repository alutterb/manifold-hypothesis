module

public import ManifoldHypothesis.Exact
public import ManifoldHypothesis.Tolerant
public import ManifoldHypothesis.ClassSize
public import ManifoldHypothesis.SecondMoment
public import ManifoldHypothesis.Confined
public import ManifoldHypothesis.Collision

/-!
# Worked numbers

Instances of the general theorems, with the numbers the write-up quotes. They are stated here so
that Lean checks the arithmetic as well.

1. `stdGaussian_sixteen_not_hypothesis`: the standard Gaussian in 16 dimensions fails the bounded
   hypothesis for a million balls with `r + ε ≤ 1`, even when four fifths of the mass may stray.
2. `covering_test_example`: with 100 balls, the covering test on 20,000 samples accepts with
   probability at most 1/20 any distribution that leaves a twentieth of its mass away from every
   member of the class.
3. `no_confirmation_example`: no test does the same job with fewer than 27 samples, whatever the
   number of balls.
4. `tolerant_test_example`: with 100 balls and a twentieth of the mass allowed to stray, the
   tolerant test on 70,000 samples, letting 10,500 of them stray, is wrong with probability at
   most 1/20 both for a distribution that satisfies the hypothesis and for one that leaves a
   quarter of its mass away from every member of the class.
5. `no_confirmation_stray_example` and `no_confirmation_stray_example_wide`: no test does that
   job with fewer than 5 samples, and none separates a stray mass of 1/20 from one of 11/200 with
   fewer than 277.
6. `uniformBall_covered_not_submanifold`: a distribution can satisfy the hypothesis for the
   covered class exactly and sit on no submanifold of lower dimension.
7. `sq_ge_of_covered_example`: with errors of a twentieth, every test of the class covered by a
   hundred balls needs at least 10 samples, and of the class covered by ten thousand balls at
   least 95.
8. `no_confirmation_stray_sq_example`: every test needs at least 1,632 samples to separate a
   stray mass of 1/20 from one of 11/200, where item 5 gives 277.
9. `tolerant_test_example_close`: the tolerant test does that job, for 100 balls, with
   200,000,000 samples of which 10,500,000 may stray.
10. `no_confirmation_ball_example` and `no_confirmation_stray_sq_ball_example`: the floors of
    items 3 and 8 hold for a test that is promised only data in the unit ball, in 16 or more
    dimensions, for the class covered by a hundred balls of radius `r` with `r + ε ≤ 1 / 2`.
11. `no_confirmation_stray_orthonormal_example`: for the class of all sets covered by a hundred
    balls of radius `r` with `r + ε₁ ≤ 1 / 2`, and data in the unit ball of a space of a hundred
    or more dimensions whose distance comes from an inner product, the job of item 8 needs at
    least 6,015 samples.
12. `no_confirmation_stray_wide_ball_example`: the same number in a space of any dimension, when
    `r + ε₁ ≤ 1 / 200`.
13. `no_confirmation_whole_space_example`, `no_confirmation_stray_whole_space_example_wide`,
    `no_confirmation_stray_whole_space_example`: for the class of all sets covered by `N ≥ 1`
    balls and a test that is promised nothing, the jobs of items 2, 4 and 8 need at least 56, 14
    and 6,015 samples. The floors 27, 5 and 1,632 of items 3, 5 and 8 hold for a class inside the
    covered class as well.
14. `collision_test_example` and `collision_test_example_large`: the test that rejects a sample
    when no two of its points are within `2 * r` of each other meets the two conditions of item 7
    with 25 samples for a hundred balls and with 246 for ten thousand, where item 7 gives the
    floors 10 and 95.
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

/-- `70000 ^ 4 < 2 ^ 65`, so `4 * log 70000 < 65 * log 2`. -/
theorem log_seventy_thousand_lt : 4 * Real.log 70000 < 65 * Real.log 2 := by
  have h : Real.log ((70000 : ℝ) ^ 4) < Real.log ((2 : ℝ) ^ 65) :=
    Real.log_lt_log (by positivity) (by norm_num)
  rwa [Real.log_pow, Real.log_pow] at h

/-- `20 ^ 3 < 2 ^ 13`, so `3 * log 20 < 13 * log 2`. -/
theorem log_twenty_lt : 3 * Real.log 20 < 13 * Real.log 2 := by
  have h : Real.log ((20 : ℝ) ^ 3) < Real.log ((2 : ℝ) ^ 13) :=
    Real.log_lt_log (by positivity) (by norm_num)
  rwa [Real.log_pow, Real.log_pow] at h

/-- **Seventy thousand samples are enough for 100 balls when a twentieth of the mass may stray.**
Run the tolerant covering test with 100 balls of radius `r + ε` on 70,000 independent draws, and
let it accept when the balls cover all but 10,500 of them (15 percent).

* If some set covered by 100 balls of radius `r` has all but a twentieth of the mass of `μ` within
  `ε` of it, the test rejects with probability at most 1/20.
* If every such set leaves at least a quarter of the mass of `μ` farther than `r + 2 * ε` away,
  the test accepts with probability at most 1/20. -/
theorem tolerant_test_example [SecondCountableTopology E] {μ : Measure E}
    [IsProbabilityMeasure μ] {r ε : ℝ} (hr : 0 ≤ r) (hε : 0 ≤ ε) :
    (Hypothesis (coveredSets 100 r) μ ε (1 / 20) →
        (iid μ 70000).real (tolerantAccept 100 (r + ε) 10500 70000)ᶜ ≤ 1 / 20) ∧
      (FarFromAll μ 100 r (r + 2 * ε) (1 / 4) →
        (iid μ 70000).real (tolerantAccept 100 (r + ε) 10500 70000) ≤ 1 / 20) := by
  have h2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have h20 := log_twenty_lt
  have h7 := log_seventy_thousand_lt
  have hβ : Real.log (1 / (1 / 20 : ℝ)) = Real.log 20 := by norm_num
  constructor
  · intro h
    refine tolerant_test_accepts_of_sample_size (a := 9 / 100) (by norm_num) hr hε (by norm_num)
      (by norm_num) (by norm_num) h ?_ ?_
    · norm_num
    · rw [hβ]
      push_cast
      linarith
  · intro h
    refine tolerant_test_rejects_of_sample_size (a := 9 / 100) (by norm_num) hr hε (by norm_num)
      (by norm_num) (by norm_num) h ?_ ?_
    · norm_num
    · rw [hβ]
      push_cast
      linarith

/-- `200000000 < 2 ^ 28`, so `log 200000000 < 28 * log 2`. -/
theorem log_two_hundred_million_lt : Real.log 200000000 < 28 * Real.log 2 := by
  have h : Real.log (200000000 : ℝ) < Real.log ((2 : ℝ) ^ 28) :=
    Real.log_lt_log (by positivity) (by norm_num)
  rwa [Real.log_pow] at h

/-- **Two hundred million samples for the close job.** Run the tolerant covering test with 100
balls of radius `r + ε` on 200,000,000 independent draws, and let it accept when the balls cover
all but 10,500,000 of them (5.25 percent).

* If some set covered by 100 balls of radius `r` has all but a twentieth of the mass of `μ` within
  `ε` of it, the test rejects with probability at most 1/20.
* If every such set leaves at least 11/200 of the mass of `μ` farther than `r + 2 * ε` away, the
  test accepts with probability at most 1/20. -/
theorem tolerant_test_example_close [SecondCountableTopology E] {μ : Measure E}
    [IsProbabilityMeasure μ] {r ε : ℝ} (hr : 0 ≤ r) (hε : 0 ≤ ε) :
    (Hypothesis (coveredSets 100 r) μ ε (1 / 20) →
        (iid μ 200000000).real (tolerantAccept 100 (r + ε) 10500000 200000000)ᶜ ≤ 1 / 20) ∧
      (FarFromAll μ 100 r (r + 2 * ε) (11 / 200) →
        (iid μ 200000000).real (tolerantAccept 100 (r + ε) 10500000 200000000) ≤ 1 / 20) := by
  have h2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have h20 := log_twenty_lt
  have h7 := log_two_hundred_million_lt
  have hβ : Real.log (1 / (1 / 20 : ℝ)) = Real.log 20 := by norm_num
  constructor
  · intro h
    refine tolerant_test_accepts_of_sample_size (a := 9 / 4000) (by norm_num) hr hε (by norm_num)
      (by norm_num) (by norm_num) h ?_ ?_
    · norm_num
    · rw [hβ]
      push_cast
      linarith
  · intro h
    refine tolerant_test_rejects_of_sample_size (a := 9 / 4000) (by norm_num) hr hε (by norm_num)
      (by norm_num) (by norm_num) h ?_ ?_
    · norm_num
    · rw [hβ]
      push_cast
      linarith

variable [FiniteDimensional ℝ E] [Nontrivial E]

/-- The bound of `no_confirmation` with `η = 1 / 10` and both errors `1 / 20` is more than 26. -/
theorem twenty_seven_le {n : ℕ}
    (h : ((1 : ℝ) - 1 / 10) / (1 / 10) * Real.log ((1 - 1 / 20) / (1 / 20)) ≤ n) : 27 ≤ n := by
  have h19 : ((1 : ℝ) - 1 / 20) / (1 / 20) = 19 := by norm_num
  have h9 : ((1 : ℝ) - 1 / 10) / (1 / 10) = 9 := by norm_num
  rw [h19, h9] at h
  have h2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hlog := log_nineteen_gt
  have hreal : (26 : ℝ) < n := by linarith
  have hnat : 26 < n := by exact_mod_cast hreal
  omega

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
  exact twenty_seven_le (no_confirmation vol μ N (η := 1 / 10) (α := 1 / 20) (β := 1 / 20) hr hε
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) A hμA
    fun ν hν hfar => hrej ν hν (e ▸ hfar))

/-- `2 ^ 106 < 19 ^ 25`, so `106 * log 2 < 25 * log 19`. -/
theorem log_nineteen_gt' : 106 * Real.log 2 < 25 * Real.log 19 := by
  have h : Real.log ((2 : ℝ) ^ 106) < Real.log ((19 : ℝ) ^ 25) :=
    Real.log_lt_log (by positivity) (by norm_num)
  rwa [Real.log_pow, Real.log_pow] at h

/-- **Four samples are not enough for the job of `tolerant_test_example`.** Suppose a test on
`n`-samples accepts with probability at least 19/20 every distribution that satisfies the
hypothesis for `N ≥ 1` balls with a twentieth of the mass allowed to stray, and accepts with
probability at most 1/20 every distribution that leaves at least a quarter of its mass farther
than `ε₁` from every set covered by `N` balls of radius `r`. Then `n ≥ 5`. -/
theorem no_confirmation_stray_example_wide (vol : Measure E) [vol.IsAddHaarMeasure] {N : ℕ}
    (hN : 0 < N) {r ε₀ ε₁ : ℝ} (hr : 0 ≤ r) (hε₁ : 0 ≤ ε₁) {n : ℕ} (A : Set (Fin n → E))
    (hacc : ∀ μ : Measure E, IsProbabilityMeasure μ →
      Hypothesis (coveredSets N r) μ ε₀ (1 / 20) → 1 - 1 / 20 ≤ (iid μ n).real A)
    (hrej : ∀ ν : Measure E, IsProbabilityMeasure ν → FarFromAll ν N r ε₁ (1 / 4) →
      (iid ν n).real A ≤ 1 / 20) :
    5 ≤ n := by
  have e : (1 : ℝ) / 20 + 1 / 5 = 1 / 4 := by norm_num
  have h := no_confirmation_stray_covered vol hN (δ := 1 / 20) (g := 1 / 5) (α := 1 / 20)
    (β := 1 / 20) hr hε₁ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) A
    hacc fun ν hν hfar => hrej ν hν (e ▸ hfar)
  have h19 : ((1 : ℝ) - 1 / 20) / (1 / 20) = 19 := by norm_num
  have h118 : ((1 : ℝ) - 1 / 20 - 2 * (1 / 5)) / (2 * (1 / 5)) = 11 / 8 := by norm_num
  rw [h19, h118] at h
  have h2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hlog := log_nineteen_gt
  have hreal : (4 : ℝ) < n := by linarith
  have hnat : 4 < n := by exact_mod_cast hreal
  omega

/-- **The closer the two cases, the more samples.** Suppose a test on `n`-samples accepts with
probability at least 19/20 every distribution that satisfies the hypothesis for `N ≥ 1` balls
with a twentieth of the mass allowed to stray, and accepts with probability at most 1/20 every
distribution that leaves at least 11/200 of its mass farther than `ε₁` from every set covered by
`N` balls of radius `r`. Then `n ≥ 277`. -/
theorem no_confirmation_stray_example (vol : Measure E) [vol.IsAddHaarMeasure] {N : ℕ}
    (hN : 0 < N) {r ε₀ ε₁ : ℝ} (hr : 0 ≤ r) (hε₁ : 0 ≤ ε₁) {n : ℕ} (A : Set (Fin n → E))
    (hacc : ∀ μ : Measure E, IsProbabilityMeasure μ →
      Hypothesis (coveredSets N r) μ ε₀ (1 / 20) → 1 - 1 / 20 ≤ (iid μ n).real A)
    (hrej : ∀ ν : Measure E, IsProbabilityMeasure ν → FarFromAll ν N r ε₁ (11 / 200) →
      (iid ν n).real A ≤ 1 / 20) :
    277 ≤ n := by
  have e : (1 : ℝ) / 20 + 1 / 200 = 11 / 200 := by norm_num
  have h := no_confirmation_stray_covered vol hN (δ := 1 / 20) (g := 1 / 200) (α := 1 / 20)
    (β := 1 / 20) hr hε₁ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) A
    hacc fun ν hν hfar => hrej ν hν (e ▸ hfar)
  have h19 : ((1 : ℝ) - 1 / 20) / (1 / 20) = 19 := by norm_num
  have h94 : ((1 : ℝ) - 1 / 20 - 2 * (1 / 200)) / (2 * (1 / 200)) = 94 := by norm_num
  rw [h19, h94] at h
  have h2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hlog := log_nineteen_gt'
  have hreal : (276 : ℝ) < n := by linarith
  have hnat : 276 < n := by exact_mod_cast hreal
  omega

/-- `2 ^ 96 * 20 ^ 23 < 361 ^ 23`, so `96 * log 2 < 23 * log (361 / 20)`. -/
theorem log_361_div_20_gt : 96 * Real.log 2 < 23 * Real.log (361 / 20) := by
  have h : Real.log ((2 : ℝ) ^ 96) < Real.log ((361 / 20 : ℝ) ^ 23) :=
    Real.log_lt_log (by positivity) (by norm_num)
  rwa [Real.log_pow, Real.log_pow] at h

/-- The bound of `no_confirmation_stray_sq` with `δ = 1 / 20`, `g = 1 / 200` and both errors
`1 / 20` is more than 1,631. -/
theorem sixteen_thirty_two_le {n : ℕ}
    (h : ((1 : ℝ) / 20 + 2 * (1 / 200)) * (1 - 1 / 20 - 2 * (1 / 200)) / (4 * (1 / 200) ^ 2) *
      Real.log ((1 - 1 / 20) ^ 2 / (1 / 20)) ≤ n) : 1632 ≤ n := by
  have h1 : ((1 : ℝ) - 1 / 20) ^ 2 / (1 / 20) = 361 / 20 := by norm_num
  have h2 : ((1 : ℝ) / 20 + 2 * (1 / 200)) * (1 - 1 / 20 - 2 * (1 / 200)) / (4 * (1 / 200) ^ 2) =
      564 := by norm_num
  rw [h1, h2] at h
  have hl2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hlog := log_361_div_20_gt
  have hreal : (1631 : ℝ) < n := by linarith
  have hnat : 1631 < n := by exact_mod_cast hreal
  omega

/-- The second bound of `no_confirmation_stray_separated` with `δ = 1 / 20`, `g = 1 / 200` and
both errors `1 / 20` is more than 6,014. -/
theorem six_thousand_fifteen_le {n : ℕ}
    (h : ((1 : ℝ) / 20 + 1 / 200) * (1 - 1 / 20 - 1 / 200) / (1 / 200) ^ 2 *
      Real.log ((1 - 1 / 20) ^ 2 / (1 / 20)) ≤ n) : 6015 ≤ n := by
  have h1 : ((1 : ℝ) - 1 / 20) ^ 2 / (1 / 20) = 361 / 20 := by norm_num
  have h2 : ((1 : ℝ) / 20 + 1 / 200) * (1 - 1 / 20 - 1 / 200) / (1 / 200) ^ 2 = 2079 := by
    norm_num
  rw [h1, h2] at h
  have hl2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hlog := log_361_div_20_gt
  have hreal : (6014 : ℝ) < n := by linarith
  have hnat : 6014 < n := by exact_mod_cast hreal
  omega

/-- **The job of `no_confirmation_stray_example` needs 1,632 samples, not 277.** Suppose a test
on `n`-samples accepts with probability at least 19/20 every distribution that satisfies the
hypothesis for `N ≥ 1` balls with a twentieth of the mass allowed to stray, and accepts with
probability at most 1/20 every distribution that leaves at least 11/200 of its mass farther than
`ε₁` from every set covered by `N` balls of radius `r`. Then `n ≥ 1632`. -/
theorem no_confirmation_stray_sq_example (vol : Measure E) [vol.IsAddHaarMeasure] {N : ℕ}
    (hN : 0 < N) {r ε₀ ε₁ : ℝ} (hr : 0 ≤ r) (hε₁ : 0 ≤ ε₁) {n : ℕ} (A : Set (Fin n → E))
    (hacc : ∀ μ : Measure E, IsProbabilityMeasure μ →
      Hypothesis (coveredSets N r) μ ε₀ (1 / 20) → 1 - 1 / 20 ≤ (iid μ n).real A)
    (hrej : ∀ ν : Measure E, IsProbabilityMeasure ν → FarFromAll ν N r ε₁ (11 / 200) →
      (iid ν n).real A ≤ 1 / 20) :
    1632 ≤ n := by
  have e : (1 : ℝ) / 20 + 1 / 200 = 11 / 200 := by norm_num
  exact sixteen_thirty_two_le (no_confirmation_stray_sq_covered vol hN (δ := 1 / 20)
    (g := 1 / 200) (α := 1 / 20) (β := 1 / 20) hr hε₁ (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) A hacc fun ν hν hfar => hrej ν hν (e ▸ hfar))

omit [Nontrivial E] in
/-- **Satisfying the hypothesis for the covered class is not being on a manifold.** The uniform
distribution on a ball of radius `R` sits on a set covered by one ball of radius `R`, so it
satisfies the hypothesis for that class at distance 0 with no stray mass. It sits on no
submanifold whose dimension is below that of the space. -/
theorem uniformBall_covered_not_submanifold (vol : Measure E) [vol.IsAddHaarMeasure] {R : ℝ}
    (hR : 0 < R) :
    Hypothesis (coveredSets 1 R) (uniformBall vol R) 0 0 ∧
      ∀ (k : WithTop ℕ∞) (d : ℕ) (M : Set E), IsSubmanifold k d M → k ≠ 0 →
        d < Module.finrank ℝ E → ¬ OnSet (uniformBall vol R) M := by
  have := uniformBall_isProbabilityMeasure vol hR
  refine ⟨⟨closedBall 0 R, ⟨fun _ => 0, fun x hx => mem_iUnion.2 ⟨0, hx⟩⟩, ?_⟩, ?_⟩
  · refine OnSet.nearSet ?_ 0 0
    simp [OnSet, uniformBall, Measure.restrict_apply measurableSet_closedBall.compl]
  · intro k d M hM hk hd
    exact not_onSet_of_isSubmanifold vol
      (Measure.absolutelyContinuous_of_le_smul (uniformBall_le vol R)) hM hk hd

omit [Nontrivial E] in
/-- With errors of a twentieth each, every test of the class covered by a hundred balls needs at
least 10 samples, and every test of the class covered by ten thousand balls at least 95. -/
theorem sq_ge_of_covered_example {n : ℕ} {r : ℝ} (hr : 0 ≤ r) {R : Set (Fin n → E)}
    (hR : MeasurableSet R) (ν : Measure E) [IsProbabilityMeasure ν]
    (hν : 1 - 1 / 20 ≤ (iid ν n).real R) :
    ((∀ μ : Measure E, IsProbabilityMeasure μ → Hypothesis (coveredSets 100 r) μ 0 0 →
        (iid μ n).real R ≤ 1 / 20) → 10 ≤ n) ∧
      ((∀ μ : Measure E, IsProbabilityMeasure μ → Hypothesis (coveredSets 10000 r) μ 0 0 →
        (iid μ n).real R ≤ 1 / 20) → 95 ≤ n) := by
  constructor
  · intro h
    have h1 := sq_ge_of_covered (N := 100) (by norm_num) hr hR h ν hν
    by_contra hlt
    have h2 : (n : ℝ) ≤ 9 := by exact_mod_cast Nat.le_of_lt_succ (not_le.1 hlt)
    have h3 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    push_cast at h1
    nlinarith
  · intro h
    have h1 := sq_ge_of_covered (N := 10000) (by norm_num) hr hR h ν hν
    by_contra hlt
    have h2 : (n : ℝ) ≤ 94 := by exact_mod_cast Nat.le_of_lt_succ (not_le.1 hlt)
    have h3 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    push_cast at h1
    nlinarith

/-- In 16 or more dimensions, a hundred balls of radius at most 1/2 hold at most 1/200 of the
volume of the unit ball: `100 / 2 ^ 16 ≤ 1 / 200`. -/
theorem hundred_mul_pow_le {D : ℕ} (hD : 16 ≤ D) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 1 / 2) :
    ((100 : ℕ) : ℝ) * (ρ / 1) ^ D ≤ 1 / 200 := by
  rw [div_one]
  have h1 : ρ ^ D ≤ ρ ^ 16 := pow_le_pow_of_le_one hρ0 (by linarith) hD
  have h2 : ρ ^ 16 ≤ (1 / 2) ^ 16 := pow_le_pow_left₀ hρ0 hρ 16
  calc ((100 : ℕ) : ℝ) * ρ ^ D ≤ ((100 : ℕ) : ℝ) * (1 / 2) ^ 16 :=
        mul_le_mul_of_nonneg_left (h1.trans h2) (Nat.cast_nonneg _)
    _ ≤ 1 / 200 := by norm_num

omit [Nontrivial E] in
/-- **Twenty-six samples are not enough for data in the unit ball either.** Let the space have 16
or more dimensions, and take the class of sets covered by a hundred balls of radius `r`, with
`r + ε ≤ 1 / 2`. Suppose a test on `n`-samples accepts some distribution `μ` on the unit ball
with probability at least 19/20, and accepts with probability at most 1/20 every distribution on
the unit ball that leaves at least a twentieth of its mass farther than `ε` from every set of
the class. Then `n ≥ 27`. -/
theorem no_confirmation_ball_example (vol : Measure E) [vol.IsAddHaarMeasure]
    (hD : 16 ≤ Module.finrank ℝ E) {r ε : ℝ} (hr : 0 ≤ r) (hε : 0 ≤ ε) (hrε : r + ε ≤ 1 / 2)
    (μ : Measure E) [IsProbabilityMeasure μ] (hμK : OnSet μ (closedBall 0 1)) {n : ℕ}
    (A : Set (Fin n → E)) (hμA : 1 - 1 / 20 ≤ (iid μ n).real A)
    (hrej : ∀ ν : Measure E, IsProbabilityMeasure ν → OnSet ν (closedBall 0 1) →
      FarFromAll ν 100 r ε (1 / 20) → (iid ν n).real A ≤ 1 / 20) :
    27 ≤ n := by
  have e : (1 : ℝ) / 10 / 2 = 1 / 20 := by norm_num
  have hNR : ((100 : ℕ) : ℝ) * ((r + ε) / 1) ^ Module.finrank ℝ E ≤ 1 / 2 :=
    (hundred_mul_pow_le hD (add_nonneg hr hε) hrε).trans (by norm_num)
  exact twenty_seven_le (no_confirmation_ball vol 100 (η := 1 / 10) (α := 1 / 20) (β := 1 / 20)
    subset_rfl hr hε one_pos hNR (by norm_num) (by norm_num) (by norm_num) (by norm_num) μ hμK A
    hμA fun ν hν hνK hfar => hrej ν hν hνK (e ▸ hfar))

omit [Nontrivial E] in
/-- **Nor are 1,631, when a twentieth of the mass may stray.** Let the space have 16 or more
dimensions, and take the class of sets covered by a hundred balls of radius `r`, with
`r + ε₁ ≤ 1 / 2`. Suppose a test on `n`-samples accepts with probability at least 19/20 every
distribution on the unit ball that satisfies the hypothesis with a twentieth of the mass allowed
to stray, and accepts with probability at most 1/20 every distribution on the unit ball that
leaves at least 11/200 of its mass farther than `ε₁` from every set of the class. Then
`n ≥ 1632`. -/
theorem no_confirmation_stray_sq_ball_example (vol : Measure E) [vol.IsAddHaarMeasure]
    (hD : 16 ≤ Module.finrank ℝ E) {r ε₀ ε₁ : ℝ} (hr : 0 ≤ r) (hε₁ : 0 ≤ ε₁)
    (hrε : r + ε₁ ≤ 1 / 2) {n : ℕ} (A : Set (Fin n → E))
    (hacc : ∀ μ : Measure E, IsProbabilityMeasure μ → OnSet μ (closedBall 0 1) →
      Hypothesis (coveredSets 100 r) μ ε₀ (1 / 20) → 1 - 1 / 20 ≤ (iid μ n).real A)
    (hrej : ∀ ν : Measure E, IsProbabilityMeasure ν → OnSet ν (closedBall 0 1) →
      FarFromAll ν 100 r ε₁ (11 / 200) → (iid ν n).real A ≤ 1 / 20) :
    1632 ≤ n := by
  have e : (1 : ℝ) / 20 + 1 / 200 = 11 / 200 := by norm_num
  have hNR := hundred_mul_pow_le hD (add_nonneg hr hε₁) hrε
  have hne : ∃ M ∈ coveredSets (E := E) 100 r, (M ∩ closedBall 0 1).Nonempty := by
    refine ⟨{0}, ⟨fun _ => 0, fun x hx => mem_iUnion.2 ⟨⟨0, by norm_num⟩, ?_⟩⟩, 0, rfl, ?_⟩
    · rw [mem_singleton_iff.1 hx]
      exact mem_closedBall_self hr
    · exact mem_closedBall_self zero_le_one
  exact sixteen_thirty_two_le (no_confirmation_stray_sq_ball vol 100 (δ := 1 / 20)
    (g := 1 / 200) (α := 1 / 20) (β := 1 / 20) subset_rfl hne hr hε₁ one_pos hNR (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) A hacc
    fun ν hν hνK hfar => hrej ν hν hνK (e ▸ hfar))

omit [FiniteDimensional ℝ E] in
/-- **In numbers.** Take the unit ball of a space of dimension at least one, a hundred balls, and
`r + ε₁ ≤ 1 / 200`. Suppose a test on `n`-samples accepts with probability at least 19/20 every
distribution on the unit ball that satisfies the hypothesis with a twentieth of the mass allowed
to stray, and accepts with probability at most 1/20 every distribution on the unit ball that
leaves at least 11/200 of its mass farther than `ε₁` from every set of the class. Then
`n ≥ 6015`. -/
theorem no_confirmation_stray_wide_ball_example {r ε₀ ε₁ : ℝ} (hr : 0 ≤ r)
    (hε₁ : 0 ≤ ε₁) (hrε : r + ε₁ ≤ 1 / 200) {n : ℕ} (A : Set (Fin n → E))
    (hacc : ∀ μ : Measure E, IsProbabilityMeasure μ → OnSet μ (closedBall 0 1) →
      Hypothesis (coveredSets 100 r) μ ε₀ (1 / 20) → 1 - 1 / 20 ≤ (iid μ n).real A)
    (hrej : ∀ ν : Measure E, IsProbabilityMeasure ν → OnSet ν (closedBall 0 1) →
      FarFromAll ν 100 r ε₁ (11 / 200) → (iid ν n).real A ≤ 1 / 20) :
    6015 ≤ n := by
  have e : (1 : ℝ) / 20 + 1 / 200 = 11 / 200 := by norm_num
  have hR : (2 * ((100 : ℕ) : ℝ) - 1) * (r + ε₁) < 1 := by
    push_cast
    nlinarith
  have h := (no_confirmation_stray_wide_ball (N := 100) (by norm_num) (δ := 1 / 20)
    (g := 1 / 200) (α := 1 / 20) (β := 1 / 20) hr hε₁ hR (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) A hacc
    fun ν hν hνK hfar => hrej ν hν hνK (e ▸ hfar)).2
  exact six_thousand_fifteen_le h

omit [FiniteDimensional ℝ E] in
/-- **For the covered class, 55 samples are not enough for the job of `covering_test_example`.**
Suppose a test on `n`-samples accepts with probability at least 19/20 every distribution that
satisfies the hypothesis for `N ≥ 1` balls with no stray mass, and accepts with probability at
most 1/20 every distribution that leaves at least a twentieth of its mass farther than `ε₁` from
every set covered by `N` balls of radius `r`. Then `n ≥ 56`. -/
theorem no_confirmation_whole_space_example {N : ℕ} (hN : 0 < N) {r ε₀ ε₁ : ℝ} (hr : 0 ≤ r)
    (hε₁ : 0 ≤ ε₁) {n : ℕ} (A : Set (Fin n → E))
    (hacc : ∀ μ : Measure E, IsProbabilityMeasure μ →
      Hypothesis (coveredSets N r) μ ε₀ 0 → 1 - 1 / 20 ≤ (iid μ n).real A)
    (hrej : ∀ ν : Measure E, IsProbabilityMeasure ν → FarFromAll ν N r ε₁ (1 / 20) →
      (iid ν n).real A ≤ 1 / 20) :
    56 ≤ n := by
  have e : (0 : ℝ) + 1 / 20 = 1 / 20 := by norm_num
  have h := (no_confirmation_stray_whole_space hN (δ := 0) (g := 1 / 20) (α := 1 / 20)
    (β := 1 / 20) hr hε₁ le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) A hacc
    fun ν hν hfar => hrej ν hν (e ▸ hfar)).1
  have h19 : ((1 : ℝ) - 1 / 20) / (1 / 20) = 19 := by norm_num
  have h1 : ((1 : ℝ) - 0 - 1 / 20) / (1 / 20) = 19 := by norm_num
  rw [h19, h1] at h
  have hl2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hlog := log_nineteen_gt'
  have hreal : (55 : ℝ) < n := by linarith
  have hnat : 55 < n := by exact_mod_cast hreal
  omega

omit [FiniteDimensional ℝ E] in
/-- **For the covered class, 13 samples are not enough for the job of `tolerant_test_example`.**
Suppose a test on `n`-samples accepts with probability at least 19/20 every distribution that
satisfies the hypothesis for `N ≥ 1` balls with a twentieth of the mass allowed to stray, and
accepts with probability at most 1/20 every distribution that leaves at least a quarter of its
mass farther than `ε₁` from every set covered by `N` balls of radius `r`. Then `n ≥ 14`. -/
theorem no_confirmation_stray_whole_space_example_wide {N : ℕ} (hN : 0 < N) {r ε₀ ε₁ : ℝ}
    (hr : 0 ≤ r) (hε₁ : 0 ≤ ε₁) {n : ℕ} (A : Set (Fin n → E))
    (hacc : ∀ μ : Measure E, IsProbabilityMeasure μ →
      Hypothesis (coveredSets N r) μ ε₀ (1 / 20) → 1 - 1 / 20 ≤ (iid μ n).real A)
    (hrej : ∀ ν : Measure E, IsProbabilityMeasure ν → FarFromAll ν N r ε₁ (1 / 4) →
      (iid ν n).real A ≤ 1 / 20) :
    14 ≤ n := by
  have e : (1 : ℝ) / 20 + 1 / 5 = 1 / 4 := by norm_num
  have h := (no_confirmation_stray_whole_space hN (δ := 1 / 20) (g := 1 / 5) (α := 1 / 20)
    (β := 1 / 20) hr hε₁ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) A
    hacc fun ν hν hfar => hrej ν hν (e ▸ hfar)).2
  have h1 : ((1 : ℝ) - 1 / 20) ^ 2 / (1 / 20) = 361 / 20 := by norm_num
  have h2 : ((1 : ℝ) / 20 + 1 / 5) * (1 - 1 / 20 - 1 / 5) / (1 / 5) ^ 2 = 75 / 16 := by norm_num
  rw [h1, h2] at h
  have hl2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hlog := log_361_div_20_gt
  have hreal : (13 : ℝ) < n := by linarith
  have hnat : 13 < n := by exact_mod_cast hreal
  omega

omit [FiniteDimensional ℝ E] in
/-- **For the covered class, the job of `no_confirmation_stray_sq_example` needs 6,015 samples.**
Suppose a test on `n`-samples accepts with probability at least 19/20 every distribution that
satisfies the hypothesis for `N ≥ 1` balls with a twentieth of the mass allowed to stray, and
accepts with probability at most 1/20 every distribution that leaves at least 11/200 of its mass
farther than `ε₁` from every set covered by `N` balls of radius `r`. Then `n ≥ 6015`. -/
theorem no_confirmation_stray_whole_space_example {N : ℕ} (hN : 0 < N) {r ε₀ ε₁ : ℝ}
    (hr : 0 ≤ r) (hε₁ : 0 ≤ ε₁) {n : ℕ} (A : Set (Fin n → E))
    (hacc : ∀ μ : Measure E, IsProbabilityMeasure μ →
      Hypothesis (coveredSets N r) μ ε₀ (1 / 20) → 1 - 1 / 20 ≤ (iid μ n).real A)
    (hrej : ∀ ν : Measure E, IsProbabilityMeasure ν → FarFromAll ν N r ε₁ (11 / 200) →
      (iid ν n).real A ≤ 1 / 20) :
    6015 ≤ n := by
  have e : (1 : ℝ) / 20 + 1 / 200 = 11 / 200 := by norm_num
  exact six_thousand_fifteen_le (no_confirmation_stray_whole_space hN (δ := 1 / 20)
    (g := 1 / 200) (α := 1 / 20) (β := 1 / 20) hr hε₁ (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) A hacc fun ν hν hfar => hrej ν hν (e ▸ hfar)).2

end Tests

section Euclidean

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [MeasurableSpace F]
  [BorelSpace F]

/-- **In numbers.** Take the unit ball of a space of at least a hundred dimensions whose distance
comes from an inner product, a hundred balls, and `r + ε₁ ≤ 1 / 2`. Suppose a test on `n`-samples
accepts with probability at least 19/20 every distribution on the unit ball that satisfies the
hypothesis with a twentieth of the mass allowed to stray, and accepts with probability at most
1/20 every distribution on the unit ball that leaves at least 11/200 of its mass farther than `ε₁`
from every set of the class. Then `n ≥ 6015`. -/
theorem no_confirmation_stray_orthonormal_example [FiniteDimensional ℝ F]
    (hD : 100 ≤ Module.finrank ℝ F) {r ε₀ ε₁ : ℝ} (hr : 0 ≤ r) (hε₁ : 0 ≤ ε₁)
    (hrε : r + ε₁ ≤ 1 / 2) {n : ℕ} (A : Set (Fin n → F))
    (hacc : ∀ μ : Measure F, IsProbabilityMeasure μ → OnSet μ (closedBall 0 1) →
      Hypothesis (coveredSets 100 r) μ ε₀ (1 / 20) → 1 - 1 / 20 ≤ (iid μ n).real A)
    (hrej : ∀ ν : Measure F, IsProbabilityMeasure ν → OnSet ν (closedBall 0 1) →
      FarFromAll ν 100 r ε₁ (11 / 200) → (iid ν n).real A ≤ 1 / 20) :
    6015 ≤ n := by
  have hv : Orthonormal ℝ fun i : Fin 100 => stdOrthonormalBasis ℝ F (Fin.castLE hD i) :=
    (stdOrthonormalBasis ℝ F).orthonormal.comp _ (Fin.castLE_injective hD)
  have e : (1 : ℝ) / 20 + 1 / 200 = 11 / 200 := by norm_num
  have hR : 2 * (r + ε₁) ^ 2 < (1 : ℝ) ^ 2 := by
    have h0 : 0 ≤ r + ε₁ := add_nonneg hr hε₁
    nlinarith
  have h := (no_confirmation_stray_orthonormal (N := 100) (by norm_num) hv (δ := 1 / 20)
    (g := 1 / 200) (α := 1 / 20) (β := 1 / 20) hr hε₁ one_pos hR (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) A hacc
    fun ν hν hνK hfar => hrej ν hν hνK (e ▸ hfar)).2
  exact six_thousand_fifteen_le h

end Euclidean

section Collision

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- `log 20 ≤ 3`, because `e ^ 3 > 20`. -/
theorem log_twenty_le : Real.log 20 ≤ 3 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have h1 : Real.exp 3 = Real.exp 1 ^ 3 := by
    rw [← Real.exp_nat_mul]
    norm_num
  rw [h1]
  have h2 := Real.exp_one_gt_d9
  calc (20 : ℝ) ≤ 2.7182818283 ^ 3 := by norm_num
    _ ≤ Real.exp 1 ^ 3 := by gcongr

/-- **A worked case.** With 100 balls and error rates of 1/20, 25 samples are enough for the two
conditions of `sq_ge_of_covered`, which needs at least 10 (`sq_ge_of_covered_example`). -/
theorem collision_test_example [Nontrivial E] {r : ℝ} (hr : 0 ≤ r) :
    (∀ μ : Measure E, IsProbabilityMeasure μ → Hypothesis (coveredSets 100 r) μ 0 0 →
        (iid μ 25).real (collisionReject r 25) ≤ 1 / 20) ∧
      ∃ ν : Measure E, IsProbabilityMeasure ν ∧
        1 - 1 / 20 ≤ (iid ν 25).real (collisionReject r 25) := by
  refine collision_test_of_sample_size (N := 100) (n := 25) (by norm_num) hr (by norm_num)
    (by norm_num) ?_
  have h := log_twenty_le
  have e : (1 : ℝ) / (1 / 20) = 20 := by norm_num
  rw [e]
  push_cast
  linarith

/-- **A larger worked case.** With 10,000 balls and error rates of 1/20, 246 samples are enough
for the two conditions of `sq_ge_of_covered`, which needs at least 95. -/
theorem collision_test_example_large [Nontrivial E] {r : ℝ} (hr : 0 ≤ r) :
    (∀ μ : Measure E, IsProbabilityMeasure μ → Hypothesis (coveredSets 10000 r) μ 0 0 →
        (iid μ 246).real (collisionReject r 246) ≤ 1 / 20) ∧
      ∃ ν : Measure E, IsProbabilityMeasure ν ∧
        1 - 1 / 20 ≤ (iid ν 246).real (collisionReject r 246) := by
  refine collision_test_of_sample_size (N := 10000) (n := 246) (by norm_num) hr (by norm_num)
    (by norm_num) ?_
  have h := log_twenty_le
  have e : (1 : ℝ) / (1 / 20) = 20 := by norm_num
  rw [e]
  push_cast
  linarith

end Collision

end ManifoldHypothesis

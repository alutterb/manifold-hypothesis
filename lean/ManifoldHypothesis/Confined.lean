module

public import ManifoldHypothesis.SecondMoment

/-!
# The bounds from the margin, for data confined to a ball

`no_confirmation`, `no_confirmation_stray` and `no_confirmation_stray_sq` bound from below the
number of samples a test needs. Each compares a distribution that satisfies the hypothesis with
one that spreads part of its mass over a very large ball. A test that is promised data in a
bounded region need not handle such a distribution, so those three theorems say nothing about
it. This file proves the same three bounds for a test that is promised only data in the closed
ball of radius `R` about the origin.

The spread-out distribution is now the uniform one on that ball. The condition is that the class
is small beside the ball: with `D` the dimension of the space, `N * ((r + ε) / R) ^ D` is at most
`1 / 2` for the first bound and at most `g` for the other two. The left side bounds the share of
the ball's volume that lies within `ε` of a set covered by `N` balls of radius `r`.

1. `onSet_uniformBall`, `uniformBall_far`: the uniform distribution on the ball sits on it, and
   under the condition it leaves at least `1 - g` of its mass farther than `ε` from every set
   covered by `N` balls of radius `r`.
2. `no_confirmation_ball`: the bound of `no_confirmation`, for data in the ball.
3. `no_confirmation_stray_ball`, `no_confirmation_stray_sq_ball`: the bounds of
   `no_confirmation_stray` and `no_confirmation_stray_sq`, for data in the ball.
4. `hypothesis_coveredSets_of_onSet`, `not_farFromAll_of_onSet`: some condition is needed. If `N`
   balls of radius `r` cover the region, every distribution on it satisfies the hypothesis and
   none fails by a margin, so the test that accepts every sample is never wrong.

Between the two, when the class takes up more than the share `g` of the ball and does not cover
it, nothing is proved here.
-/

@[expose] public section

open Set Metric MeasureTheory
open scoped ENNReal NNReal

namespace ManifoldHypothesis

section Covered

variable {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E]

/-- If `N` balls of radius `r` cover the region `K`, every distribution on `K` satisfies the
hypothesis for the covered class, at every distance and with no stray mass needed. -/
theorem hypothesis_coveredSets_of_onSet {K : Set E} {N : ℕ} {r : ℝ} (hK : CoveredBy K N r)
    {μ : Measure E} (hμ : OnSet μ K) (ε δ : ℝ) : Hypothesis (coveredSets N r) μ ε δ :=
  ⟨K, hK, hμ.nearSet ε δ⟩

/-- So no distribution on `K` fails the hypothesis by a margin. -/
theorem not_farFromAll_of_onSet {K : Set E} {N : ℕ} {r : ℝ} (hK : CoveredBy K N r)
    {μ : Measure E} (hμ : OnSet μ K) {ε η : ℝ} (hη : 0 < η) : ¬ FarFromAll μ N r ε η :=
  fun h => h.not_hypothesis hη hη (hypothesis_coveredSets_of_onSet hK hμ ε 0)

end Covered

section Ball

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- The uniform distribution on a ball sits on that ball. -/
theorem onSet_uniformBall (vol : Measure E) (R : ℝ) :
    OnSet (uniformBall vol R) (closedBall (0 : E) R) := by
  unfold OnSet uniformBall
  rw [smul_apply, Measure.restrict_apply measurableSet_closedBall.compl, compl_inter_self,
    measure_empty, smul_zero]

/-- **The uniform distribution on a ball misses a small class.** Let `N * ((r + ε) / R) ^ D ≤ g`,
where `D` is the dimension of the space. The uniform distribution on the ball of radius `R`
leaves at least `1 - g` of its mass farther than `ε` from every set covered by `N` balls of
radius `r`. -/
theorem uniformBall_far (vol : Measure E) [vol.IsAddHaarMeasure] {N : ℕ} {r ε g R : ℝ}
    (hr : 0 ≤ r) (hε : 0 ≤ ε) (hR : 0 < R)
    (hNR : (N : ℝ) * ((r + ε) / R) ^ Module.finrank ℝ E ≤ g) {M : Set E}
    (hM : CoveredBy M N r) :
    ENNReal.ofReal (1 - g) ≤ uniformBall vol R (cthickening ε M)ᶜ := by
  have := uniformBall_isProbabilityMeasure vol hR
  have hg0 : 0 ≤ g := le_trans (by positivity) hNR
  have h1 : uniformBall vol R (cthickening ε M) ≤ ENNReal.ofReal g := by
    refine (uniformBall_cthickening_le vol hR hM hr hε).trans ?_
    rw [← ENNReal.ofReal_natCast N, ← ENNReal.ofReal_mul (Nat.cast_nonneg N)]
    exact ENNReal.ofReal_le_ofReal hNR
  have hmeas : MeasurableSet (cthickening ε M) := isClosed_cthickening.measurableSet
  rw [prob_compl_eq_one_sub hmeas, ENNReal.ofReal_sub _ hg0, ENNReal.ofReal_one]
  exact tsub_le_tsub_left h1 1

/-- **No test confirms the bounded hypothesis from few samples, for data in a ball.** Let every
member of `𝓜` be covered by `N` balls of radius `r`, and let `N * ((r + ε) / R) ^ D ≤ 1 / 2`,
where `D` is the dimension of the space. Suppose a test on `n`-samples, with acceptance set `A`,

* accepts with probability at least `1 - α` some distribution `μ` on the ball of radius `R`, and
* accepts with probability at most `β` every distribution on that ball that leaves mass at least
  `η / 2` farther than `ε` from every member of `𝓜`.

Then `n ≥ (1 - η) / η * log ((1 - α) / β)`, as in `no_confirmation`. The proof is the same, with
the uniform distribution on the ball itself as the spread-out part. -/
theorem no_confirmation_ball (vol : Measure E) [vol.IsAddHaarMeasure] {𝓜 : Set (Set E)}
    (N : ℕ) {r ε η α β R : ℝ} (h𝓜 : 𝓜 ⊆ coveredSets N r) (hr : 0 ≤ r) (hε : 0 ≤ ε)
    (hR : 0 < R) (hNR : (N : ℝ) * ((r + ε) / R) ^ Module.finrank ℝ E ≤ 1 / 2)
    (hη0 : 0 < η) (hη1 : η < 1) (hα : α < 1) (hβ : 0 < β) (μ : Measure E)
    [IsProbabilityMeasure μ] (hμK : OnSet μ (closedBall 0 R)) {n : ℕ} (A : Set (Fin n → E))
    (hμA : 1 - α ≤ (iid μ n).real A)
    (hrej : ∀ ν : Measure E, IsProbabilityMeasure ν → OnSet ν (closedBall 0 R) →
      (∀ M ∈ 𝓜, ENNReal.ofReal (η / 2) ≤ ν (cthickening ε M)ᶜ) → (iid ν n).real A ≤ β) :
    (1 - η) / η * Real.log ((1 - α) / β) ≤ n := by
  have := uniformBall_isProbabilityMeasure vol hR
  set ν : Measure E := mix η μ (uniformBall vol R) with hν
  have hνprob : IsProbabilityMeasure ν := mix_isProbabilityMeasure hη0.le hη1.le _ _
  have hνK : OnSet ν (closedBall 0 R) := hμK.mix (onSet_uniformBall vol R) η
  have hfar : ∀ M ∈ 𝓜, ENNReal.ofReal (η / 2) ≤ ν (cthickening ε M)ᶜ := by
    intro M hM
    have h1 := uniformBall_far vol hr hε hR hNR (h𝓜 hM)
    calc ENNReal.ofReal (η / 2) = ENNReal.ofReal η * ENNReal.ofReal (1 - 1 / 2) := by
          rw [← ENNReal.ofReal_mul hη0.le]
          congr 1
          ring
      _ ≤ ENNReal.ofReal η * uniformBall vol R (cthickening ε M)ᶜ := by gcongr
      _ ≤ ν (cthickening ε M)ᶜ := le_mix' η μ _ _
  exact sample_size_ge hη0 hη1 hα hβ (le_mix η μ _) A hμA (hrej ν hνprob hνK hfar)

/-- **The bound with stray mass, for data in a ball.** Let every member of `𝓜` be covered by `N`
balls of radius `r`, let some member have a point in the ball of radius `R`, and let
`N * ((r + ε₁) / R) ^ D ≤ g`, where `D` is the dimension of the space. Suppose a test on
`n`-samples, with acceptance set `A`,

* accepts with probability at least `1 - α` every distribution on the ball that satisfies the
  hypothesis for `𝓜` at distance `ε₀` with stray mass `δ`, and
* accepts with probability at most `β` every distribution on the ball that leaves mass at least
  `δ + g` farther than `ε₁` from every member of `𝓜`.

Then `n ≥ (1 - δ - 2 * g) / (2 * g) * log ((1 - α) / β)`, as in `no_confirmation_stray`. -/
theorem no_confirmation_stray_ball (vol : Measure E) [vol.IsAddHaarMeasure] {𝓜 : Set (Set E)}
    (N : ℕ) {r ε₀ ε₁ δ g α β R : ℝ} (h𝓜 : 𝓜 ⊆ coveredSets N r)
    (hne : ∃ M ∈ 𝓜, (M ∩ closedBall 0 R).Nonempty) (hr : 0 ≤ r) (hε₁ : 0 ≤ ε₁) (hR : 0 < R)
    (hNR : (N : ℝ) * ((r + ε₁) / R) ^ Module.finrank ℝ E ≤ g)
    (hδ : 0 ≤ δ) (hg : 0 < g) (hδg : δ + 2 * g < 1) (hα : α < 1) (hβ : 0 < β) {n : ℕ}
    (A : Set (Fin n → E))
    (hacc : ∀ μ : Measure E, IsProbabilityMeasure μ → OnSet μ (closedBall 0 R) →
      Hypothesis 𝓜 μ ε₀ δ → 1 - α ≤ (iid μ n).real A)
    (hrej : ∀ ν : Measure E, IsProbabilityMeasure ν → OnSet ν (closedBall 0 R) →
      (∀ M ∈ 𝓜, ENNReal.ofReal (δ + g) ≤ ν (cthickening ε₁ M)ᶜ) → (iid ν n).real A ≤ β) :
    (1 - δ - 2 * g) / (2 * g) * Real.log ((1 - α) / β) ≤ n := by
  have := uniformBall_isProbabilityMeasure vol hR
  obtain ⟨M₀, hM₀, x₀, hx₀, hx₀K⟩ := hne
  exact no_confirmation_stray_on measurableSet_closedBall (onSet_uniformBall vol R)
    (fun M hM => uniformBall_far vol hr hε₁ hR hNR (h𝓜 hM)) hM₀ hx₀ hx₀K hδ hg hδg hα hβ A
    hacc hrej

/-- **The bound with the square, for data in a ball.** Under the conditions of
`no_confirmation_stray_ball`, `n ≥ (δ + 2 * g) * (1 - δ - 2 * g) / (4 * g ^ 2) *
log ((1 - α) ^ 2 / β)`, as in `no_confirmation_stray_sq`. -/
theorem no_confirmation_stray_sq_ball (vol : Measure E) [vol.IsAddHaarMeasure]
    {𝓜 : Set (Set E)} (N : ℕ) {r ε₀ ε₁ δ g α β R : ℝ} (h𝓜 : 𝓜 ⊆ coveredSets N r)
    (hne : ∃ M ∈ 𝓜, (M ∩ closedBall 0 R).Nonempty) (hr : 0 ≤ r) (hε₁ : 0 ≤ ε₁) (hR : 0 < R)
    (hNR : (N : ℝ) * ((r + ε₁) / R) ^ Module.finrank ℝ E ≤ g)
    (hδ : 0 ≤ δ) (hg : 0 < g) (hδg : δ + 2 * g < 1) (hα : α < 1) (hβ : 0 < β) {n : ℕ}
    (A : Set (Fin n → E))
    (hacc : ∀ μ : Measure E, IsProbabilityMeasure μ → OnSet μ (closedBall 0 R) →
      Hypothesis 𝓜 μ ε₀ δ → 1 - α ≤ (iid μ n).real A)
    (hrej : ∀ ν : Measure E, IsProbabilityMeasure ν → OnSet ν (closedBall 0 R) →
      (∀ M ∈ 𝓜, ENNReal.ofReal (δ + g) ≤ ν (cthickening ε₁ M)ᶜ) → (iid ν n).real A ≤ β) :
    (δ + 2 * g) * (1 - δ - 2 * g) / (4 * g ^ 2) * Real.log ((1 - α) ^ 2 / β) ≤ n := by
  have := uniformBall_isProbabilityMeasure vol hR
  obtain ⟨M₀, hM₀, x₀, hx₀, hx₀K⟩ := hne
  exact no_confirmation_stray_sq_on measurableSet_closedBall (onSet_uniformBall vol R)
    (fun M hM => uniformBall_far vol hr hε₁ hR hNR (h𝓜 hM)) hM₀ hx₀ hx₀K hδ hg hδg hα hβ A
    hacc hrej

end Ball

end ManifoldHypothesis

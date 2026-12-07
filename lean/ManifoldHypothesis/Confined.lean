module

public import ManifoldHypothesis.SecondMoment
public import ManifoldHypothesis.Untestable

/-!
# The bounds from the margin, for data confined to a region

`no_confirmation`, `no_confirmation_stray` and `no_confirmation_stray_sq` bound from below the
number of samples a test needs. In each proof the distribution the test must reject spreads part
of its mass over a very large ball, and in the two proofs with stray mass so does the one it must
accept. A test that is promised data in a bounded region need not handle such a distribution, so
those three theorems say nothing about it. This file proves the same three bounds for a test that
is promised only data in the closed ball of radius `R` about the origin.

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

The condition for the two bounds with stray mass involves the margin `g`. For a fixed class and a
fixed ball its left side is a fixed positive number, so those two bounds are proved only for
margins down to that number. They do not show that a test needs more and more samples as the
margin goes to zero. For the class of all sets covered by `N` balls, a second construction does.

5. `sample_size_ge_of_mix`: the two bounds for a test that tells apart two mixtures of the same
   pair of distributions, with weights `q` and `q + g` on the second.
6. `no_confirmation_stray_separated`: let the region hold `N + m` points, any two of them more
   than `2 * (r + ε₁)` apart. The two distributions mix a pick from the first `N` points with a
   pick from the other `m`. No ball of radius `r + ε₁` holds two of the points, so `N` such balls
   hold at most the mass of the first `N` points, and one member of the class holds all of it.
   Both bounds follow with `q = δ`, whenever `(δ + g) * (N + m) ≤ m`.
7. `no_confirmation_stray_wide_ball`: a ball of radius `R > (2 * N - 1) * (r + ε₁)` holds `2 * N`
   such points on a line through its centre.
8. `no_confirmation_stray_orthonormal`: when the distance comes from an inner product and the
   space has at least `N` dimensions, a ball with `R ^ 2 > 2 * (r + ε₁) ^ 2` holds `2 * N` such
   points, namely `N` orthonormal vectors scaled by `R` and their negatives.
9. `no_confirmation_stray_whole_space`: a test that is promised nothing is right in particular
   about the distributions on a wide ball. So for this class the two bounds also hold for such a
   test, in a space of dimension at least one.

Items 5 to 9 are about the class of all sets covered by `N` balls. They do not carry over to a
class inside it, such as a class of manifolds of bounded volume and reach, because the proof needs
a member of the class that holds the first `N` points.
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

section MixCore

variable {X : Type*} [MeasurableSpace X]

/-- **Two mixtures of the same pair.** The mixture with weight `q'` on `ρ` gives every set at
least `1 - t` times the mass that the mixture with weight `q ≤ q'` gives it, where
`t = (q' - q) / (1 - q)`. -/
theorem mix_le_mix (P ρ : Measure X) {q q' : ℝ} (hqq' : q ≤ q') (hq'1 : q' ≤ 1) (hq1 : q < 1)
    (s : Set X) :
    ENNReal.ofReal (1 - (q' - q) / (1 - q)) * mix q P ρ s ≤ mix q' P ρ s := by
  have h1q : 0 < 1 - q := by linarith
  set t := (q' - q) / (1 - q) with ht
  have ht0 : 0 ≤ t := div_nonneg (by linarith) h1q.le
  have ht1 : t ≤ 1 := by
    rw [ht, div_le_one h1q]
    linarith
  have e1 : (1 - t) * (1 - q) = 1 - q' := by
    rw [ht]
    field_simp
    ring
  have e2 : (1 - t) * q ≤ q' := by nlinarith [e1, ht0]
  simp only [mix, add_apply, smul_apply, smul_eq_mul]
  rw [mul_add, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by linarith),
    ← ENNReal.ofReal_mul (by linarith), e1]
  gcongr

/-- **How many samples it takes to tell two mixtures apart.** Let a test accept the mixture with
weight `q` on `ρ` with probability at least `1 - α`, and the mixture with weight `q + g` with
probability at most `β`. Then its sample size is at least `(1 - q - g) / g * log ((1 - α) / β)`,
and at least `(q + g) * (1 - q - g) / g ^ 2 * log ((1 - α) ^ 2 / β)`. -/
theorem sample_size_ge_of_mix (P ρ : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure ρ]
    {q g α β : ℝ} (hq0 : 0 ≤ q) (hg : 0 < g) (hqg : q + g < 1) (hα : α < 1) (hβ : 0 < β) {n : ℕ}
    (A : Set (Fin n → X)) (hμA : 1 - α ≤ (iid (mix q P ρ) n).real A)
    (hνA : (iid (mix (q + g) P ρ) n).real A ≤ β) :
    (1 - q - g) / g * Real.log ((1 - α) / β) ≤ n ∧
      (q + g) * (1 - q - g) / g ^ 2 * Real.log ((1 - α) ^ 2 / β) ≤ n := by
  have hμ : IsProbabilityMeasure (mix q P ρ) := mix_isProbabilityMeasure hq0 (by linarith) P ρ
  have hν : IsProbabilityMeasure (mix (q + g) P ρ) :=
    mix_isProbabilityMeasure (by linarith) (by linarith) P ρ
  have h1q : 0 < 1 - q := by linarith
  constructor
  · -- a sample tells the two apart only if it holds one of the moved draws
    set t : ℝ := (q + g - q) / (1 - q) with ht
    have ht' : t = g / (1 - q) := by rw [ht]; ring_nf
    have ht0 : 0 < t := by rw [ht']; positivity
    have ht1 : t < 1 := by
      rw [ht', div_lt_one h1q]
      linarith
    have h5 := sample_size_ge ht0 ht1 hα hβ
      (fun s => mix_le_mix P ρ (by linarith) (by linarith) (by linarith) s) A hμA hνA
    have h6 : (1 - t) / t = (1 - q - g) / g := by
      rw [ht']
      field_simp
    rwa [h6] at h5
  · -- the two differ only in how many draws come from `ρ`
    have hdom := sqDominated_mix P ρ hq0 (by linarith : q ≤ 1) (by linarith : 0 < q + g) hqg
    have hpos : 0 < (q + g) * (1 - (q + g)) := mul_pos (by linarith) (by linarith)
    have hc1 : 1 ≤ 1 + (q - (q + g)) ^ 2 / ((q + g) * (1 - (q + g))) := by
      have : 0 ≤ (q - (q + g)) ^ 2 / ((q + g) * (1 - (q + g))) := by positivity
      linarith
    have h5 := sample_size_ge_of_sqDominated hc1 hα hβ hdom A hμA hνA
    have h6 : (n : ℝ) * (1 + (q - (q + g)) ^ 2 / ((q + g) * (1 - (q + g))) - 1) =
        n * g ^ 2 / ((q + g) * (1 - q - g)) := by
      have e1 : (q - (q + g)) ^ 2 = g ^ 2 := by ring
      have e2 : 1 - (q + g) = 1 - q - g := by ring
      rw [e1, e2]
      ring
    have hpos' : 0 < (q + g) * (1 - q - g) := mul_pos (by linarith) (by linarith)
    rw [h6, le_div_iff₀ hpos'] at h5
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith

/-- A pick from a list gives mass zero to a set that holds no entry of the list. -/
theorem empirical_apply_eq_zero {m : ℕ} (Y : Fin m → X) {S : Set X} (hS : MeasurableSet S)
    (h : ∀ i, Y i ∉ S) : empirical Y S = 0 := by
  rw [empirical, Measure.map_apply (measurable_of_finite Y) hS]
  have : Y ⁻¹' S = ∅ := by
    ext i
    simp [h i]
  rw [this, measure_empty]

/-- A pick from a list of `m` entries gives mass at most `1 / m` to a set that holds at most one
of the entries. -/
theorem empirical_apply_le_inv {m : ℕ} (Y : Fin m → X) {S : Set X} (hS : MeasurableSet S)
    (h : ∀ i j, Y i ∈ S → Y j ∈ S → i = j) : empirical Y S ≤ (m : ℝ≥0∞)⁻¹ := by
  rw [empirical, Measure.map_apply (measurable_of_finite Y) hS, smul_apply, smul_eq_mul]
  have hsub : (Y ⁻¹' S).Subsingleton := fun i hi j hj => h i j hi hj
  have hcount : Measure.count (Y ⁻¹' S) ≤ 1 := by
    rcases hsub.eq_empty_or_singleton with h0 | ⟨i, hi⟩
    · rw [h0]
      simp
    · rw [hi, Measure.count_singleton]
  calc (m : ℝ≥0∞)⁻¹ * Measure.count (Y ⁻¹' S) ≤ (m : ℝ≥0∞)⁻¹ * 1 := by gcongr
    _ = (m : ℝ≥0∞)⁻¹ := mul_one _

end MixCore

section Separated

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [NormedSpace ℝ E] in
/-- **No ball holds more than one point of two well-separated lists.** Let `a` be a list of `N`
points and `b` a list of `m` points, any two of the `N + m` points more than `2 * ρ₀` apart. Mix
a pick from `a` with a pick from `b`, with weight `q` on `b`. If `q * N ≤ (1 - q) * m`, no closed
ball of radius `ρ₀` has more than `(1 - q) / N` of the mass. -/
theorem mix_empirical_closedBall_le {N m : ℕ} (hN : 0 < N) (hm : 0 < m) (a : Fin N → E)
    (b : Fin m → E) {ρ₀ q : ℝ} (haa : ∀ i j, i ≠ j → 2 * ρ₀ < dist (a i) (a j))
    (hbb : ∀ i j, i ≠ j → 2 * ρ₀ < dist (b i) (b j)) (hab : ∀ i j, 2 * ρ₀ < dist (a i) (b j))
    (hqm : q * N ≤ (1 - q) * m) (x : E) :
    mix q (empirical a) (empirical b) (closedBall x ρ₀) ≤ ENNReal.ofReal ((1 - q) / N) := by
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hclose : ∀ {u v : E}, u ∈ closedBall x ρ₀ → v ∈ closedBall x ρ₀ → dist u v ≤ 2 * ρ₀ := by
    intro u v hu hv
    calc dist u v ≤ dist u x + dist x v := dist_triangle _ _ _
      _ ≤ ρ₀ + ρ₀ := add_le_add (mem_closedBall.1 hu) (by
          rw [dist_comm]
          exact mem_closedBall.1 hv)
      _ = 2 * ρ₀ := by ring
  simp only [mix, add_apply, smul_apply, smul_eq_mul]
  by_cases hA : ∃ i, a i ∈ closedBall x ρ₀
  · obtain ⟨i₀, hi₀⟩ := hA
    have hb0 : empirical b (closedBall x ρ₀) = 0 :=
      empirical_apply_eq_zero b measurableSet_closedBall
        fun j hj => absurd (hclose hi₀ hj) (not_le.2 (hab i₀ j))
    have ha1 : empirical a (closedBall x ρ₀) ≤ (N : ℝ≥0∞)⁻¹ :=
      empirical_apply_le_inv a measurableSet_closedBall fun i j hi hj => by
        by_contra hne
        exact absurd (hclose hi hj) (not_le.2 (haa i j hne))
    rw [hb0, mul_zero, add_zero]
    calc ENNReal.ofReal (1 - q) * empirical a (closedBall x ρ₀)
        ≤ ENNReal.ofReal (1 - q) * (N : ℝ≥0∞)⁻¹ := by gcongr
      _ = ENNReal.ofReal ((1 - q) / N) := by
          rw [ENNReal.ofReal_div_of_pos hNR, ENNReal.ofReal_natCast, div_eq_mul_inv]
  · simp only [not_exists] at hA
    have ha0 : empirical a (closedBall x ρ₀) = 0 :=
      empirical_apply_eq_zero a measurableSet_closedBall hA
    have hb1 : empirical b (closedBall x ρ₀) ≤ (m : ℝ≥0∞)⁻¹ :=
      empirical_apply_le_inv b measurableSet_closedBall fun i j hi hj => by
        by_contra hne
        exact absurd (hclose hi hj) (not_le.2 (hbb i j hne))
    rw [ha0, mul_zero, zero_add]
    calc ENNReal.ofReal q * empirical b (closedBall x ρ₀)
        ≤ ENNReal.ofReal q * (m : ℝ≥0∞)⁻¹ := by gcongr
      _ = ENNReal.ofReal (q / m) := by
          rw [ENNReal.ofReal_div_of_pos hmR, ENNReal.ofReal_natCast, div_eq_mul_inv]
      _ ≤ ENNReal.ofReal ((1 - q) / N) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [div_le_div_iff₀ hmR hNR]
          linarith

omit [NormedSpace ℝ E] in
/-- **With stray mass allowed, no test does without a margin, for data in a region with room.**
Take the class of sets covered by `N ≥ 1` balls of radius `r`, and a region `K` that holds `N + m`
points, any two of them more than `2 * (r + ε₁)` apart: the `N` points `a` and the `m` points `b`.
Let `(δ + g) * (N + m) ≤ m`. Suppose a test on `n`-samples, with acceptance set `A`,

* accepts with probability at least `1 - α` every distribution on `K` that satisfies the
  hypothesis at distance `ε₀` with stray mass `δ`, and
* accepts with probability at most `β` every distribution on `K` that leaves mass at least
  `δ + g` farther than `ε₁` from every set of the class.

Then `n ≥ (1 - δ - g) / g * log ((1 - α) / β)` and
`n ≥ (δ + g) * (1 - δ - g) / g ^ 2 * log ((1 - α) ^ 2 / β)`. The condition on the region does not
involve the margin `g` except through `δ + g`, so both bounds grow without limit as `g` goes to
zero. -/
theorem no_confirmation_stray_separated {K : Set E} {N m : ℕ} (hN : 0 < N) (hm : 0 < m)
    {r ε₀ ε₁ δ g α β : ℝ} (hr : 0 ≤ r) (hε₁ : 0 ≤ ε₁) (a : Fin N → E) (b : Fin m → E)
    (haK : ∀ i, a i ∈ K) (hbK : ∀ j, b j ∈ K)
    (haa : ∀ i j, i ≠ j → 2 * (r + ε₁) < dist (a i) (a j))
    (hbb : ∀ i j, i ≠ j → 2 * (r + ε₁) < dist (b i) (b j))
    (hab : ∀ i j, 2 * (r + ε₁) < dist (a i) (b j))
    (hδ : 0 ≤ δ) (hg : 0 < g) (hδg : (δ + g) * (N + m) ≤ m) (hα : α < 1) (hβ : 0 < β) {n : ℕ}
    (A : Set (Fin n → E))
    (hacc : ∀ μ : Measure E, IsProbabilityMeasure μ → OnSet μ K →
      Hypothesis (coveredSets N r) μ ε₀ δ → 1 - α ≤ (iid μ n).real A)
    (hrej : ∀ ν : Measure E, IsProbabilityMeasure ν → OnSet ν K →
      FarFromAll ν N r ε₁ (δ + g) → (iid ν n).real A ≤ β) :
    (1 - δ - g) / g * Real.log ((1 - α) / β) ≤ n ∧
      (δ + g) * (1 - δ - g) / g ^ 2 * Real.log ((1 - α) ^ 2 / β) ≤ n := by
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hδg1 : δ + g < 1 := by
    by_contra hcon
    have : (1 : ℝ) ≤ δ + g := not_lt.1 hcon
    nlinarith
  have hPa := empirical_isProbabilityMeasure hN a
  have hPb := empirical_isProbabilityMeasure hm b
  have haKon : OnSet (empirical a) K :=
    measure_mono_null (compl_subset_compl.2 (range_subset_iff.2 haK)) (onSet_empirical a)
  have hbKon : OnSet (empirical b) K :=
    measure_mono_null (compl_subset_compl.2 (range_subset_iff.2 hbK)) (onSet_empirical b)
  -- the distribution on the edge of the hypothesis
  set μ₀ : Measure E := mix δ (empirical a) (empirical b) with hμ₀
  have hμ₀prob : IsProbabilityMeasure μ₀ := mix_isProbabilityMeasure hδ (by linarith) _ _
  have hnull : Hypothesis (coveredSets N r) μ₀ ε₀ δ := by
    refine ⟨range a, ⟨a, fun _ hx => ?_⟩, ?_⟩
    · obtain ⟨j, rfl⟩ := hx
      exact mem_iUnion.2 ⟨j, mem_closedBall_self hr⟩
    · have hzero : empirical a (cthickening ε₀ (range a))ᶜ = 0 :=
        measure_mono_null (compl_subset_compl.2 (self_subset_cthickening _)) (onSet_empirical a)
      calc μ₀ (cthickening ε₀ (range a))ᶜ
          = ENNReal.ofReal (1 - δ) * empirical a (cthickening ε₀ (range a))ᶜ +
              ENNReal.ofReal δ * empirical b (cthickening ε₀ (range a))ᶜ := by
            simp only [hμ₀, mix, add_apply, smul_apply, smul_eq_mul]
        _ = ENNReal.ofReal δ * empirical b (cthickening ε₀ (range a))ᶜ := by
            rw [hzero, mul_zero, zero_add]
        _ ≤ ENNReal.ofReal δ * 1 := by gcongr; exact prob_le_one
        _ = ENNReal.ofReal δ := mul_one _
  -- the same pair with a further `g` of the mass on the second list
  set ν : Measure E := mix (δ + g) (empirical a) (empirical b) with hν
  have hνprob : IsProbabilityMeasure ν :=
    mix_isProbabilityMeasure (by linarith) (by linarith) _ _
  have hfar : FarFromAll ν N r ε₁ (δ + g) := by
    intro M hM
    have hqm : (δ + g) * N ≤ (1 - (δ + g)) * m := by nlinarith
    have hball : ∀ x, ν (closedBall x (r + ε₁)) ≤ ENNReal.ofReal ((1 - (δ + g)) / N) :=
      fun x => mix_empirical_closedBall_le hN hm a b haa hbb hab hqm x
    have h1 : ν (cthickening ε₁ M) ≤ ENNReal.ofReal (1 - (δ + g)) := by
      refine (measure_cthickening_le_of_ball_le hM hr hε₁ hball).trans_eq ?_
      rw [← ENNReal.ofReal_natCast N, ← ENNReal.ofReal_mul (Nat.cast_nonneg N)]
      congr 1
      field_simp
    have hmeas : MeasurableSet (cthickening ε₁ M) := isClosed_cthickening.measurableSet
    have e : ENNReal.ofReal (δ + g) = 1 - ENNReal.ofReal (1 - (δ + g)) := by
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by linarith)]
      congr 1
      ring
    rw [prob_compl_eq_one_sub hmeas, e]
    exact tsub_le_tsub_left h1 1
  exact sample_size_ge_of_mix (empirical a) (empirical b) hδ hg hδg1 hα hβ A
    (hacc μ₀ hμ₀prob (haKon.mix hbKon δ) hnull) (hrej ν hνprob (haKon.mix hbKon (δ + g)) hfar)

/-- **The same for a ball that is wide enough.** Let the space have dimension at least one. If
`(2 * N - 1) * (r + ε₁) < R`, the closed ball of radius `R` holds `2 * N` points on a line through
its centre, any two of them more than `2 * (r + ε₁)` apart. So the two bounds of
`no_confirmation_stray_separated` hold for a test that is promised only data in that ball, when
`δ + g ≤ 1 / 2`. -/
theorem no_confirmation_stray_wide_ball [Nontrivial E] {N : ℕ} (hN : 0 < N)
    {r ε₀ ε₁ δ g α β R : ℝ} (hr : 0 ≤ r) (hε₁ : 0 ≤ ε₁) (hR : (2 * N - 1) * (r + ε₁) < R)
    (hδ : 0 ≤ δ) (hg : 0 < g) (hδg : δ + g ≤ 1 / 2) (hα : α < 1) (hβ : 0 < β) {n : ℕ}
    (A : Set (Fin n → E))
    (hacc : ∀ μ : Measure E, IsProbabilityMeasure μ → OnSet μ (closedBall 0 R) →
      Hypothesis (coveredSets N r) μ ε₀ δ → 1 - α ≤ (iid μ n).real A)
    (hrej : ∀ ν : Measure E, IsProbabilityMeasure ν → OnSet ν (closedBall 0 R) →
      FarFromAll ν N r ε₁ (δ + g) → (iid ν n).real A ≤ β) :
    (1 - δ - g) / g * Real.log ((1 - α) / β) ≤ n ∧
      (δ + g) * (1 - δ - g) / g ^ 2 * Real.log ((1 - α) ^ 2 / β) ≤ n := by
  obtain ⟨v, hv⟩ := exists_norm_eq E zero_le_one
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hT : (0 : ℝ) < 2 * N - 1 := by linarith
  have hR0 : 0 < R := lt_of_le_of_lt (mul_nonneg hT.le (add_nonneg hr hε₁)) hR
  -- `2 * N` points on a line, at spacing `h`
  set h : ℝ := 2 * R / (2 * N - 1) with hh
  have hh0 : 0 < h := by rw [hh]; positivity
  have hsp : 2 * (r + ε₁) < h := by
    rw [hh, lt_div_iff₀ hT]
    linarith
  have hhT : h * (2 * N - 1) = 2 * R := by
    rw [hh, div_mul_cancel₀ _ hT.ne']
  let p : ℕ → E := fun k => ((k : ℝ) * h - R) • v
  have hdist : ∀ k l : ℕ, k ≠ l → 2 * (r + ε₁) < dist (p k) (p l) := by
    intro k l hkl
    have h1 : dist (p k) (p l) = |(k : ℝ) - l| * h := by
      simp only [p]
      rw [dist_eq_norm, ← sub_smul, norm_smul, hv, mul_one, Real.norm_eq_abs]
      have : (k : ℝ) * h - R - ((l : ℝ) * h - R) = ((k : ℝ) - l) * h := by ring
      rw [this, abs_mul, abs_of_pos hh0]
    have h2 : (1 : ℝ) ≤ |(k : ℝ) - l| := by
      have h3 : (1 : ℤ) ≤ |(k : ℤ) - l| := Int.one_le_abs (sub_ne_zero.2 (by exact_mod_cast hkl))
      have h4 : ((|(k : ℤ) - l| : ℤ) : ℝ) = |(k : ℝ) - l| := by push_cast; rfl
      rw [← h4]
      exact_mod_cast h3
    rw [h1]
    nlinarith
  have hmem : ∀ k : ℕ, k < 2 * N → p k ∈ closedBall (0 : E) R := by
    intro k hk
    have hk' : (k : ℝ) ≤ 2 * N - 1 := by
      have : k + 1 ≤ 2 * N := hk
      have : ((k + 1 : ℕ) : ℝ) ≤ ((2 * N : ℕ) : ℝ) := by exact_mod_cast this
      push_cast at this
      linarith
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    rw [mem_closedBall, dist_zero_right]
    simp only [p]
    rw [norm_smul, hv, mul_one, Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith
  refine no_confirmation_stray_separated (K := closedBall (0 : E) R) hN hN hr hε₁
    (fun i : Fin N => p i) (fun j : Fin N => p (N + j))
    (fun i => hmem i (by omega)) (fun j => hmem (N + j) (by omega))
    (fun i j hij => hdist i j (fun h => hij (Fin.ext h)))
    (fun i j hij => hdist (N + i) (N + j) (fun h => hij (Fin.ext (by omega))))
    (fun i j => hdist i (N + j) (by omega)) hδ hg ?_ hα hβ A hacc hrej
  nlinarith

/-- **The same for a test that is promised nothing.** A test that is right about every
distribution is right about every distribution on a ball, and a wide ball has room for the
points. So for the class of all sets covered by `N ≥ 1` balls, in a space of dimension at least
one, the two bounds of `no_confirmation_stray_separated` hold whenever `δ + g ≤ 1 / 2`. Compare
`no_confirmation_stray_covered` and `no_confirmation_stray_sq_covered`, which hold for a class
inside the covered class as well. -/
theorem no_confirmation_stray_whole_space [Nontrivial E] {N : ℕ} (hN : 0 < N)
    {r ε₀ ε₁ δ g α β : ℝ} (hr : 0 ≤ r) (hε₁ : 0 ≤ ε₁) (hδ : 0 ≤ δ) (hg : 0 < g)
    (hδg : δ + g ≤ 1 / 2) (hα : α < 1) (hβ : 0 < β) {n : ℕ} (A : Set (Fin n → E))
    (hacc : ∀ μ : Measure E, IsProbabilityMeasure μ → Hypothesis (coveredSets N r) μ ε₀ δ →
      1 - α ≤ (iid μ n).real A)
    (hrej : ∀ ν : Measure E, IsProbabilityMeasure ν → FarFromAll ν N r ε₁ (δ + g) →
      (iid ν n).real A ≤ β) :
    (1 - δ - g) / g * Real.log ((1 - α) / β) ≤ n ∧
      (δ + g) * (1 - δ - g) / g ^ 2 * Real.log ((1 - α) ^ 2 / β) ≤ n :=
  no_confirmation_stray_wide_ball hN hr hε₁ (R := (2 * N - 1) * (r + ε₁) + 1) (by linarith) hδ hg
    hδg hα hβ A (fun μ hμ _ h => hacc μ hμ h) (fun ν hν _ h => hrej ν hν h)

end Separated

section Orthonormal

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [MeasurableSpace F]
  [BorelSpace F]

/-- **The same for a ball in a space of many dimensions.** Let the distance come from an inner
product, and let `v` be `N` orthonormal vectors. If `2 * (r + ε₁) ^ 2 < R ^ 2`, the `2 * N`
points `R • v i` and `-(R • v i)` lie in the closed ball of radius `R`, and any two of them are
more than `2 * (r + ε₁)` apart. So the two bounds of `no_confirmation_stray_separated` hold for a
test that is promised only data in that ball, when `δ + g ≤ 1 / 2`. -/
theorem no_confirmation_stray_orthonormal {N : ℕ} (hN : 0 < N) {v : Fin N → F}
    (hv : Orthonormal ℝ v) {r ε₀ ε₁ δ g α β R : ℝ} (hr : 0 ≤ r) (hε₁ : 0 ≤ ε₁) (hR0 : 0 < R)
    (hR : 2 * (r + ε₁) ^ 2 < R ^ 2)
    (hδ : 0 ≤ δ) (hg : 0 < g) (hδg : δ + g ≤ 1 / 2) (hα : α < 1) (hβ : 0 < β) {n : ℕ}
    (A : Set (Fin n → F))
    (hacc : ∀ μ : Measure F, IsProbabilityMeasure μ → OnSet μ (closedBall 0 R) →
      Hypothesis (coveredSets N r) μ ε₀ δ → 1 - α ≤ (iid μ n).real A)
    (hrej : ∀ ν : Measure F, IsProbabilityMeasure ν → OnSet ν (closedBall 0 R) →
      FarFromAll ν N r ε₁ (δ + g) → (iid ν n).real A ≤ β) :
    (1 - δ - g) / g * Real.log ((1 - α) / β) ≤ n ∧
      (δ + g) * (1 - δ - g) / g ^ 2 * Real.log ((1 - α) ^ 2 / β) ≤ n := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hnorm : ∀ i, ‖R • v i‖ = R := fun i => by
    rw [norm_smul, hv.1 i, mul_one, Real.norm_eq_abs, abs_of_pos hR0]
  -- two points of norm `R` whose inner product is not positive are far apart
  have key : ∀ x y : F, ‖x‖ = R → ‖y‖ = R → inner ℝ x y ≤ 0 → 2 * (r + ε₁) < dist x y := by
    intro x y hx hy hxy
    have h1 : dist x y ^ 2 = ‖x‖ ^ 2 - 2 * inner ℝ x y + ‖y‖ ^ 2 := by
      rw [dist_eq_norm, norm_sub_sq_real]
    have h2 : (2 * (r + ε₁)) ^ 2 < dist x y ^ 2 := by
      rw [h1, hx, hy]
      nlinarith
    exact lt_of_pow_lt_pow_left₀ 2 dist_nonneg h2
  have hinner : ∀ i j, i ≠ j → inner ℝ (v i) (v j) = 0 := fun i j hij => hv.2 hij
  have hself : ∀ i, inner ℝ (v i) (v i) = (1 : ℝ) := fun i => by
    rw [real_inner_self_eq_norm_sq, hv.1 i, one_pow]
  have hmem : ∀ x : F, ‖x‖ = R → x ∈ closedBall (0 : F) R := fun x hx => by
    rw [mem_closedBall, dist_zero_right, hx]
  refine no_confirmation_stray_separated (K := closedBall (0 : F) R) hN hN hr hε₁
    (fun i => R • v i) (fun j => -(R • v j))
    (fun i => hmem _ (hnorm i)) (fun j => hmem _ (by rw [norm_neg, hnorm j]))
    (fun i j hij => key _ _ (hnorm i) (hnorm j) (by
      rw [real_inner_smul_left, real_inner_smul_right, hinner i j hij]; simp))
    (fun i j hij => key _ _ (by rw [norm_neg, hnorm i]) (by rw [norm_neg, hnorm j]) (by
      rw [inner_neg_neg, real_inner_smul_left, real_inner_smul_right, hinner i j hij]; simp))
    (fun i j => key _ _ (hnorm i) (by rw [norm_neg, hnorm j]) (by
      rw [inner_neg_right, real_inner_smul_left, real_inner_smul_right]
      by_cases hij : i = j
      · subst hij
        rw [hself i]
        nlinarith
      · rw [hinner i j hij]; simp)) hδ hg ?_ hα hβ A hacc hrej
  nlinarith

end Orthonormal

end ManifoldHypothesis

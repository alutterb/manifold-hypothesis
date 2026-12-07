module

public import ManifoldHypothesis.Tolerant

/-!
# With stray mass allowed, telling two cases apart costs the square of their closeness

`no_confirmation_stray` in `Tolerant.lean` shows that a test which must accept stray mass `δ` and
reject stray mass `δ + g` needs a number of samples of order `1 / g`. This file improves the
order to `δ / g ^ 2`.

The reason is counting. The two distributions compared differ only in how much of their mass is
stray, `δ` against `δ + 2 * g`. A sample tells them apart only through how many of its draws are
stray. That number varies from sample to sample by about the square root of `n * δ`, and the two
cases differ in it by `2 * g * n`, so the difference shows only when `n` is of order `δ / g ^ 2`.

1. `SqDominated ν μ c`: for every measurable `f` with values between 0 and 1, the square of the
   `ν`-mean of `f` is at most `c` times the `μ`-mean of `f ^ 2`.
2. `sqDominated_mix`: two mixtures of the same pair of distributions, with weights `q` and `q'`
   on the second, satisfy this with `c = 1 + (q - q') ^ 2 / (q' * (1 - q'))`.
3. `SqDominated.iid`: the property passes to samples of size `n`, with constant `c ^ n`.
4. `sample_size_ge_of_sqDominated`: so a test that accepts `μ` with probability at least `1 - α`
   and `ν` with probability at most `β` has `log ((1 - α) ^ 2 / β) ≤ n * (c - 1)`. The set of
   samples on which the test accepts need not be measurable, because every set lies in a
   measurable one that has the same probability under both distributions.
5. `no_confirmation_stray_sq`: applied to the two distributions of `no_confirmation_stray`, this
   gives `n ≥ (δ + 2 * g) * (1 - δ - 2 * g) / (4 * g ^ 2) * log ((1 - α) ^ 2 / β)`.
6. `no_confirmation_stray_sq_on`: the same bound with the data confined to a region, from which
   item 5 follows by taking the whole space.
-/

@[expose] public section

open Set Metric MeasureTheory
open scoped ENNReal NNReal

namespace ManifoldHypothesis

section SecondMoment

variable {X : Type*} [MeasurableSpace X]

/-- `ν` is dominated by `μ` in mean square, with constant `c`: for every measurable function `g`
with values between 0 and 1, the square of the `ν`-mean of `g` is at most `c` times the `μ`-mean
of `g ^ 2`. -/
def SqDominated (ν μ : Measure X) (c : ℝ) : Prop :=
  ∀ g : X → ℝ, Measurable g → (∀ x, 0 ≤ g x) → (∀ x, g x ≤ 1) →
    (∫ x, g x ∂ν) ^ 2 ≤ c * ∫ x, g x ^ 2 ∂μ

/-- A measurable function with values between 0 and 1 is integrable for a finite measure. -/
theorem integrable_of_mem_Icc {μ : Measure X} [IsFiniteMeasure μ] {g : X → ℝ} (hg : Measurable g)
    (h0 : ∀ x, 0 ≤ g x) (h1 : ∀ x, g x ≤ 1) : Integrable g μ :=
  Integrable.of_bound hg.aestronglyMeasurable 1 (ae_of_all _ fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (h0 x)]
    exact h1 x)

/-- The square of a mean is at most the mean of the square. -/
theorem sq_integral_le (P : Measure X) [IsProbabilityMeasure P] {g : X → ℝ} (hg : Measurable g)
    (h0 : ∀ x, 0 ≤ g x) (h1 : ∀ x, g x ≤ 1) : (∫ x, g x ∂P) ^ 2 ≤ ∫ x, g x ^ 2 ∂P := by
  have hmem : MemLp g 2 P := MemLp.of_bound hg.aestronglyMeasurable 1 (ae_of_all _ fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (h0 x)]
    exact h1 x)
  have h := ProbabilityTheory.variance_nonneg g P
  rw [ProbabilityTheory.variance_eq_sub hmem] at h
  simpa using sub_nonneg.1 h

/-- The mean of a function under a mixture. -/
theorem integral_mix {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {P Q : Measure X} {g : X → ℝ}
    (hP : Integrable g P) (hQ : Integrable g Q) :
    ∫ x, g x ∂(mix t P Q) = (1 - t) * ∫ x, g x ∂P + t * ∫ x, g x ∂Q := by
  rw [mix, integral_add_measure (hP.smul_measure ENNReal.ofReal_ne_top)
    (hQ.smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal ht0, smul_eq_mul, smul_eq_mul]

/-- **Two mixtures of the same pair.** The mixture with weight `q` on `Q` is dominated in mean
square by the mixture with weight `q'`, with constant `1 + (q - q') ^ 2 / (q' * (1 - q'))`. -/
theorem sqDominated_mix (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {q q' : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hq'0 : 0 < q') (hq'1 : q' < 1) :
    SqDominated (mix q P Q) (mix q' P Q) (1 + (q - q') ^ 2 / (q' * (1 - q'))) := by
  intro g hg h0 h1
  have hg2 : Measurable fun x => g x ^ 2 := hg.pow_const 2
  have h20 : ∀ x, 0 ≤ g x ^ 2 := fun x => sq_nonneg _
  have h21 : ∀ x, g x ^ 2 ≤ 1 := fun x => pow_le_one₀ (h0 x) (h1 x)
  rw [integral_mix hq0 hq1 (integrable_of_mem_Icc hg h0 h1) (integrable_of_mem_Icc hg h0 h1),
    integral_mix hq'0.le hq'1.le (integrable_of_mem_Icc hg2 h20 h21)
      (integrable_of_mem_Icc hg2 h20 h21)]
  have ha := sq_integral_le P hg h0 h1
  have hb := sq_integral_le Q hg h0 h1
  set a := ∫ x, g x ∂P
  set b := ∫ x, g x ∂Q
  set a2 := ∫ x, g x ^ 2 ∂P
  set b2 := ∫ x, g x ^ 2 ∂Q
  have hp' : 0 < 1 - q' := by linarith
  have hc : 0 ≤ 1 + (q - q') ^ 2 / (q' * (1 - q')) := by positivity
  have key : ((1 - q) * a + q * b) ^ 2 ≤
      (1 + (q - q') ^ 2 / (q' * (1 - q'))) * ((1 - q') * a ^ 2 + q' * b ^ 2) := by
    rw [← sub_nonneg]
    have h : (1 + (q - q') ^ 2 / (q' * (1 - q'))) * ((1 - q') * a ^ 2 + q' * b ^ 2) -
        ((1 - q) * a + q * b) ^ 2 = ((1 - q) * q' * b - q * (1 - q') * a) ^ 2 / (q' * (1 - q')) := by
      field_simp
      ring
    rw [h]
    positivity
  refine key.trans (mul_le_mul_of_nonneg_left ?_ hc)
  gcongr

/-- **Mean-square domination passes to samples.** If `ν` is dominated by `μ` in mean square with
constant `c`, the law of `n` draws from `ν` is dominated by the law of `n` draws from `μ` with
constant `c ^ n`. -/
theorem SqDominated.iid {ν μ : Measure X} [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] {c : ℝ}
    (hc : 0 ≤ c) (h : SqDominated ν μ c) (n : ℕ) :
    SqDominated (ManifoldHypothesis.iid ν n) (ManifoldHypothesis.iid μ n) (c ^ n) := by
  induction n with
  | zero =>
    intro g hg h0 h1
    have hν : ManifoldHypothesis.iid ν 0 = Measure.dirac (isEmptyElim : Fin 0 → X) :=
      Measure.pi_of_empty _ _
    have hμ : ManifoldHypothesis.iid μ 0 = Measure.dirac (isEmptyElim : Fin 0 → X) :=
      Measure.pi_of_empty _ _
    rw [hν, hμ, integral_dirac' _ _ hg.stronglyMeasurable,
      integral_dirac' _ _ (hg.pow_const 2).stronglyMeasurable]
    simp
  | succ n ih =>
    intro g hg h0 h1
    set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => X) 0 with he
    have hνe := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => ν) 0).symm e
    have hμe := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) 0).symm e
    -- the function on the pair (first draw, the other draws)
    set F : X × (Fin n → X) → ℝ := fun p => g (e.symm p) with hF
    have hFm : Measurable F := hg.comp e.symm.measurable
    have hF0 : ∀ p, 0 ≤ F p := fun p => h0 _
    have hF1 : ∀ p, F p ≤ 1 := fun p => h1 _
    have hF2m : Measurable fun p => F p ^ 2 := hFm.pow_const 2
    have hF20 : ∀ p, 0 ≤ F p ^ 2 := fun p => sq_nonneg _
    have hF21 : ∀ p, F p ^ 2 ≤ 1 := fun p => pow_le_one₀ (hF0 p) (hF1 p)
    have h1' : ∫ z, g z ∂(ManifoldHypothesis.iid ν (n + 1)) =
        ∫ x, ∫ y, F (x, y) ∂(ManifoldHypothesis.iid ν n) ∂ν := by
      rw [← hνe.integral_comp' g, integral_prod _ (integrable_of_mem_Icc hFm hF0 hF1)]
    have h2' : ∫ z, g z ^ 2 ∂(ManifoldHypothesis.iid μ (n + 1)) =
        ∫ x, ∫ y, F (x, y) ^ 2 ∂(ManifoldHypothesis.iid μ n) ∂μ := by
      rw [← hμe.integral_comp' fun z => g z ^ 2,
        integral_prod _ (integrable_of_mem_Icc hF2m hF20 hF21)]
    rw [h1', h2']
    -- the mean over the other draws, as a function of the first
    set G : X → ℝ := fun x => ∫ y, F (x, y) ∂(ManifoldHypothesis.iid ν n) with hG
    set H : X → ℝ := fun x => ∫ y, F (x, y) ^ 2 ∂(ManifoldHypothesis.iid μ n) with hH
    have hGm : Measurable G := hFm.stronglyMeasurable.integral_prod_right'.measurable
    have hHm : Measurable H := hF2m.stronglyMeasurable.integral_prod_right'.measurable
    have hsec : ∀ x, Measurable fun y : Fin n → X => F (x, y) := fun x =>
      hFm.comp (measurable_const.prodMk measurable_id)
    have hG0 : ∀ x, 0 ≤ G x := fun x => integral_nonneg fun y => hF0 _
    have hG1 : ∀ x, G x ≤ 1 := fun x => by
      calc G x ≤ ∫ _y, (1 : ℝ) ∂(ManifoldHypothesis.iid ν n) :=
            integral_mono (integrable_of_mem_Icc (hsec x) (fun y => hF0 _) (fun y => hF1 _))
              (integrable_const 1) fun y => hF1 _
        _ = 1 := by simp
    have hH0 : ∀ x, 0 ≤ H x := fun x => integral_nonneg fun y => hF20 _
    have hH1 : ∀ x, H x ≤ 1 := fun x => by
      calc H x ≤ ∫ _y, (1 : ℝ) ∂(ManifoldHypothesis.iid μ n) :=
            integral_mono (integrable_of_mem_Icc ((hsec x).pow_const 2) (fun y => hF20 _)
              (fun y => hF21 _)) (integrable_const 1) fun y => hF21 _
        _ = 1 := by simp
    -- one draw, then the induction hypothesis for the rest
    have hstep := h G hGm hG0 hG1
    have hih : ∀ x, G x ^ 2 ≤ c ^ n * H x := fun x =>
      ih (fun y => F (x, y)) (hsec x) (fun y => hF0 _) (fun y => hF1 _)
    have hmono : ∫ x, G x ^ 2 ∂μ ≤ ∫ x, c ^ n * H x ∂μ :=
      integral_mono (integrable_of_mem_Icc (hGm.pow_const 2) (fun x => sq_nonneg _)
        (fun x => pow_le_one₀ (hG0 x) (hG1 x)))
        ((integrable_of_mem_Icc hHm hH0 hH1).const_mul _) hih
    calc (∫ x, G x ∂ν) ^ 2 ≤ c * ∫ x, G x ^ 2 ∂μ := hstep
      _ ≤ c * ∫ x, c ^ n * H x ∂μ := mul_le_mul_of_nonneg_left hmono hc
      _ = c ^ (n + 1) * ∫ x, H x ∂μ := by
          rw [integral_const_mul]
          ring

/-- For a set of samples: the square of its `ν`-probability is at most `c ^ n` times its
`μ`-probability. -/
theorem SqDominated.sq_iid_real_le {ν μ : Measure X} [IsProbabilityMeasure ν]
    [IsProbabilityMeasure μ] {c : ℝ} (hc : 0 ≤ c) (h : SqDominated ν μ c) {n : ℕ}
    {A : Set (Fin n → X)} (hA : MeasurableSet A) :
    (ManifoldHypothesis.iid ν n).real A ^ 2 ≤ c ^ n * (ManifoldHypothesis.iid μ n).real A := by
  have h1 := h.iid hc n (A.indicator 1) (measurable_const.indicator hA)
    (fun x => indicator_nonneg (fun _ _ => zero_le_one) x)
    (fun x => indicator_le_self' (fun _ _ => zero_le_one) x)
  have h2 : (fun x => (A.indicator (1 : (Fin n → X) → ℝ) x) ^ 2) = A.indicator 1 := by
    funext x
    by_cases hx : x ∈ A <;> simp [hx]
  rw [h2, integral_indicator_one hA, integral_indicator_one hA] at h1
  exact h1

/-- **How many samples it takes to tell `ν` from `μ`, from the mean square.** Let `μ` be dominated
by `ν` in mean square with constant `c > 1`. If a test accepts under `μ` with probability at least
`1 - α` and under `ν` with probability at most `β`, then
`log ((1 - α) ^ 2 / β) ≤ n * (c - 1)`. The acceptance set `A` may be any set of samples: the proof
replaces it by a measurable set `T` that contains it and has the same probability under both
distributions. -/
theorem sample_size_ge_of_sqDominated {μ ν : Measure X} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {c α β : ℝ} (hc : 1 ≤ c) (hα : α < 1) (hβ : 0 < β)
    (h : SqDominated μ ν c) {n : ℕ} (A : Set (Fin n → X))
    (hμA : 1 - α ≤ (ManifoldHypothesis.iid μ n).real A)
    (hνA : (ManifoldHypothesis.iid ν n).real A ≤ β) :
    Real.log ((1 - α) ^ 2 / β) ≤ n * (c - 1) := by
  have hc0 : 0 < c := by linarith
  obtain ⟨T, -, hT, hTμ, hTν⟩ := exists_measurable_superset₂
    (ManifoldHypothesis.iid μ n) (ManifoldHypothesis.iid ν n) A
  have hμT : 1 - α ≤ (ManifoldHypothesis.iid μ n).real T := by
    rwa [measureReal_def, hTμ, ← measureReal_def]
  have hνT : (ManifoldHypothesis.iid ν n).real T ≤ β := by
    rwa [measureReal_def, hTν, ← measureReal_def]
  have h1 := h.sq_iid_real_le hc0.le hT
  have h2 : (1 - α) ^ 2 ≤ c ^ n * β := by
    calc (1 - α) ^ 2 ≤ (ManifoldHypothesis.iid μ n).real T ^ 2 :=
          pow_le_pow_left₀ (by linarith) hμT 2
      _ ≤ c ^ n * (ManifoldHypothesis.iid ν n).real T := h1
      _ ≤ c ^ n * β := mul_le_mul_of_nonneg_left hνT (pow_nonneg hc0.le n)
  have h3 : (1 - α) ^ 2 / β ≤ c ^ n := by
    rw [div_le_iff₀ hβ]
    exact h2
  have h4 : 0 < (1 - α) ^ 2 / β := by
    have : 0 < 1 - α := by linarith
    positivity
  calc Real.log ((1 - α) ^ 2 / β) ≤ Real.log (c ^ n) := Real.log_le_log h4 h3
    _ = n * Real.log c := by rw [Real.log_pow]
    _ ≤ n * (c - 1) :=
        mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hc0) (Nat.cast_nonneg n)

end SecondMoment

section NoConfirmationSq

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E] [MeasurableSpace E] [BorelSpace E]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E] in
/-- **The bound of `no_confirmation_stray_sq`, with the data confined to a region.** Let `K` be a
measurable set, the region the data are promised to lie in. Let `ρ` be a distribution on `K` that
leaves at least `1 - g` of its mass farther than `ε₁` from every member of the class `𝓜`, and let
`x₀` be a point of `K` that lies on a member of `𝓜`. Suppose a test on `n`-samples, with
acceptance set `A`,

* accepts with probability at least `1 - α` every distribution on `K` that satisfies the
  hypothesis for `𝓜` at distance `ε₀` with stray mass `δ`, and
* accepts with probability at most `β` every distribution on `K` that leaves mass at least
  `δ + g` farther than `ε₁` from every member of `𝓜`.

Then `n ≥ (δ + 2 * g) * (1 - δ - 2 * g) / (4 * g ^ 2) * log ((1 - α) ^ 2 / β)`.

The two distributions are those of `no_confirmation_stray_on`: the point `x₀` and the
distribution `ρ`, mixed with weight `δ` on `ρ` for one and `δ + 2 * g` for the other. A sample
tells them apart only through how many of its draws come from `ρ`, and the two counts differ by
less than their own spread until `n` is of order `δ / g ^ 2` (`SqDominated.iid`). -/
theorem no_confirmation_stray_sq_on {𝓜 : Set (Set E)} {K : Set E} (hK : MeasurableSet K)
    {ρ : Measure E} [IsProbabilityMeasure ρ] (hρK : OnSet ρ K) {ε₀ ε₁ δ g α β : ℝ}
    (hρfar : ∀ M ∈ 𝓜, ENNReal.ofReal (1 - g) ≤ ρ (cthickening ε₁ M)ᶜ)
    {M₀ : Set E} (hM₀ : M₀ ∈ 𝓜) {x₀ : E} (hx₀ : x₀ ∈ M₀) (hx₀K : x₀ ∈ K)
    (hδ : 0 ≤ δ) (hg : 0 < g) (hδg : δ + 2 * g < 1) (hα : α < 1) (hβ : 0 < β) {n : ℕ}
    (A : Set (Fin n → E))
    (hacc : ∀ μ : Measure E, IsProbabilityMeasure μ → OnSet μ K → Hypothesis 𝓜 μ ε₀ δ →
      1 - α ≤ (iid μ n).real A)
    (hrej : ∀ ν : Measure E, IsProbabilityMeasure ν → OnSet ν K →
      (∀ M ∈ 𝓜, ENNReal.ofReal (δ + g) ≤ ν (cthickening ε₁ M)ᶜ) → (iid ν n).real A ≤ β) :
    (δ + 2 * g) * (1 - δ - 2 * g) / (4 * g ^ 2) * Real.log ((1 - α) ^ 2 / β) ≤ n := by
  -- the distribution on the edge of the hypothesis
  set μ₀ : Measure E := mix δ (Measure.dirac x₀) ρ with hμ₀
  have hμ₀prob : IsProbabilityMeasure μ₀ := mix_isProbabilityMeasure hδ (by linarith) _ _
  have hμ₀K : OnSet μ₀ K := (onSet_dirac hK hx₀K).mix hρK δ
  have hnull : Hypothesis 𝓜 μ₀ ε₀ δ := by
    refine ⟨M₀, hM₀, ?_⟩
    have hmeas : MeasurableSet (cthickening ε₀ M₀)ᶜ := isClosed_cthickening.measurableSet.compl
    have hdirac : Measure.dirac x₀ (cthickening ε₀ M₀)ᶜ = 0 := by
      rw [Measure.dirac_apply' _ hmeas]
      simp [self_subset_cthickening M₀ hx₀]
    calc μ₀ (cthickening ε₀ M₀)ᶜ
        = ENNReal.ofReal (1 - δ) * Measure.dirac x₀ (cthickening ε₀ M₀)ᶜ +
            ENNReal.ofReal δ * ρ (cthickening ε₀ M₀)ᶜ := by
          simp only [hμ₀, mix, add_apply, smul_apply, smul_eq_mul]
      _ = ENNReal.ofReal δ * ρ (cthickening ε₀ M₀)ᶜ := by rw [hdirac, mul_zero, zero_add]
      _ ≤ ENNReal.ofReal δ * 1 := by gcongr; exact prob_le_one
      _ = ENNReal.ofReal δ := mul_one _
  -- the same pair with a further `2 * g` of the mass on the spread part
  set ν : Measure E := mix (δ + 2 * g) (Measure.dirac x₀) ρ with hν
  have hνprob : IsProbabilityMeasure ν :=
    mix_isProbabilityMeasure (by linarith) (by linarith) _ _
  have hνK : OnSet ν K := (onSet_dirac hK hx₀K).mix hρK (δ + 2 * g)
  have hfar : ∀ M ∈ 𝓜, ENNReal.ofReal (δ + g) ≤ ν (cthickening ε₁ M)ᶜ := by
    intro M hM
    refine le_trans ?_ ((mul_le_mul_right (hρfar M hM) _).trans (le_mix' (δ + 2 * g) _ ρ _))
    rw [← ENNReal.ofReal_mul (by linarith)]
    refine ENNReal.ofReal_le_ofReal ?_
    nlinarith
  have hdom := sqDominated_mix (Measure.dirac x₀) ρ hδ (by linarith : δ ≤ 1)
    (by linarith : 0 < δ + 2 * g) hδg
  have hpos : 0 < (δ + 2 * g) * (1 - (δ + 2 * g)) := mul_pos (by linarith) (by linarith)
  have hc1 : 1 ≤ 1 + (δ - (δ + 2 * g)) ^ 2 / ((δ + 2 * g) * (1 - (δ + 2 * g))) := by
    have : 0 ≤ (δ - (δ + 2 * g)) ^ 2 / ((δ + 2 * g) * (1 - (δ + 2 * g))) := by positivity
    linarith
  have h5 := sample_size_ge_of_sqDominated hc1 hα hβ hdom A (hacc μ₀ hμ₀prob hμ₀K hnull)
    (hrej ν hνprob hνK hfar)
  have h6 : (n : ℝ) * (1 + (δ - (δ + 2 * g)) ^ 2 / ((δ + 2 * g) * (1 - (δ + 2 * g))) - 1) =
      n * (4 * g ^ 2) / ((δ + 2 * g) * (1 - δ - 2 * g)) := by
    have e1 : (δ - (δ + 2 * g)) ^ 2 = 4 * g ^ 2 := by ring
    have e2 : 1 - (δ + 2 * g) = 1 - δ - 2 * g := by ring
    rw [e1, e2]
    ring
  have hpos' : 0 < (δ + 2 * g) * (1 - δ - 2 * g) := mul_pos (by linarith) (by linarith)
  rw [h6, le_div_iff₀ hpos'] at h5
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith

/-- **With stray mass allowed, the cost grows with the square of the closeness.** Let `𝓜` be a
class of sets, each covered by `N` balls of radius `r`, with a nonempty member. Suppose a test on
`n`-samples, with acceptance set `A`,

* accepts with probability at least `1 - α` every distribution that satisfies the hypothesis for
  `𝓜` at distance `ε₀` with stray mass `δ`, and
* accepts with probability at most `β` every distribution that leaves mass at least `δ + g`
  farther than `ε₁` from every member of `𝓜`.

Then `n ≥ (δ + 2 * g) * (1 - δ - 2 * g) / (4 * g ^ 2) * log ((1 - α) ^ 2 / β)`. For a fixed
`δ > 0` this grows like `1 / g ^ 2` as the extra margin `g` goes to zero, where
`no_confirmation_stray` grows like `1 / g`.

The two distributions are those of `no_confirmation_stray`: a point of a member of `𝓜` and a
distribution spread over a large ball, mixed with weight `δ` on the spread part for one and
`δ + 2 * g` for the other. A sample tells them apart only through how many of its draws are
stray, and the two counts differ by less than their own spread until `n` is of order
`δ / g ^ 2` (`SqDominated.iid`). This is `no_confirmation_stray_sq_on` with the whole space for
the region. -/
theorem no_confirmation_stray_sq (vol : Measure E) [vol.IsAddHaarMeasure] {𝓜 : Set (Set E)}
    (N : ℕ) {r ε₀ ε₁ δ g α β : ℝ} (h𝓜 : 𝓜 ⊆ coveredSets N r) (hne : ∃ M ∈ 𝓜, M.Nonempty)
    (hr : 0 ≤ r) (hε₁ : 0 ≤ ε₁) (hδ : 0 ≤ δ) (hg : 0 < g) (hδg : δ + 2 * g < 1) (hα : α < 1)
    (hβ : 0 < β) {n : ℕ} (A : Set (Fin n → E))
    (hacc : ∀ μ : Measure E, IsProbabilityMeasure μ → Hypothesis 𝓜 μ ε₀ δ →
      1 - α ≤ (iid μ n).real A)
    (hrej : ∀ ν : Measure E, IsProbabilityMeasure ν →
      (∀ M ∈ 𝓜, ENNReal.ofReal (δ + g) ≤ ν (cthickening ε₁ M)ᶜ) → (iid ν n).real A ≤ β) :
    (δ + 2 * g) * (1 - δ - 2 * g) / (4 * g ^ 2) * Real.log ((1 - α) ^ 2 / β) ≤ n := by
  obtain ⟨ρ, hρprob, hρfar⟩ := exists_spread vol N h𝓜 hne hr hε₁ hg (by linarith)
  obtain ⟨M₀, hM₀, x₀, hx₀⟩ := hne
  exact no_confirmation_stray_sq_on MeasurableSet.univ (by simp [OnSet]) hρfar hM₀ hx₀
    (mem_univ x₀) hδ hg hδg hα hβ A (fun μ hμ _ h => hacc μ hμ h) (fun ν hν _ h => hrej ν hν h)

/-- `no_confirmation_stray_sq` for the class of sets covered by `N ≥ 1` balls of radius `r`. -/
theorem no_confirmation_stray_sq_covered (vol : Measure E) [vol.IsAddHaarMeasure] {N : ℕ}
    (hN : 0 < N) {r ε₀ ε₁ δ g α β : ℝ} (hr : 0 ≤ r) (hε₁ : 0 ≤ ε₁) (hδ : 0 ≤ δ) (hg : 0 < g)
    (hδg : δ + 2 * g < 1) (hα : α < 1) (hβ : 0 < β) {n : ℕ} (A : Set (Fin n → E))
    (hacc : ∀ μ : Measure E, IsProbabilityMeasure μ → Hypothesis (coveredSets N r) μ ε₀ δ →
      1 - α ≤ (iid μ n).real A)
    (hrej : ∀ ν : Measure E, IsProbabilityMeasure ν → FarFromAll ν N r ε₁ (δ + g) →
      (iid ν n).real A ≤ β) :
    (δ + 2 * g) * (1 - δ - 2 * g) / (4 * g ^ 2) * Real.log ((1 - α) ^ 2 / β) ≤ n := by
  refine no_confirmation_stray_sq vol N subset_rfl ?_ hr hε₁ hδ hg hδg hα hβ A hacc hrej
  refine ⟨{0}, ⟨fun _ => 0, fun x hx => mem_iUnion.2 ⟨⟨0, hN⟩, ?_⟩⟩, singleton_nonempty 0⟩
  rw [mem_singleton_iff.1 hx]
  exact mem_closedBall_self hr

end NoConfirmationSq

end ManifoldHypothesis

module

public import ManifoldHypothesis.Spread

/-!
# Testing the bounded hypothesis from a sample

A sample is `n` independent draws from an unknown distribution `μ`. Its law is the product measure
`iid μ n`. A test is the set `A` of samples on which it answers "the hypothesis holds", so
`iid μ n A` is the probability that the test accepts.

**A test that works.** The covering test accepts a sample when `N` closed balls of radius `r + ε`
cover it (`coverAccept`).

1. `covering_test_accepts`: if all of the mass is within `ε` of some set covered by `N` balls of
   radius `r`, the test accepts with probability 1.
2. `covering_test_rejects`: if every such set leaves mass at least `η` farther than `r + 2 * ε`
   away (`FarFromAll`), the test accepts with probability at most `n ^ N * (1 - η) ^ (n - N)`.
3. `covering_test_rejects_of_sample_size`: that is at most `β` once
   `n - N ≥ (N * log n + log (1 / β)) / η`. The surrounding dimension does not appear.

This test is for the reading with no stray mass. `Tolerant.lean` has the test that lets part of
the sample stray, for the reading in which a fraction `δ` of the mass may lie far from the set.

**What no test can do.**

4. `iid_real_ge`: if `ν` gives every set at least `1 - η` times the mass `μ` gives it, then every
   set of `n`-samples has `ν`-probability at least `(1 - η) ^ n` times its `μ`-probability.
5. `exists_alternative`: next to every distribution `μ` there is such a `ν` that fails the
   bounded hypothesis by a stray mass of `η / 2`.
6. `no_confirmation`: so a test that accepts `μ` with probability at least `1 - α`, and accepts
   every distribution that fails by `η / 2` with probability at most `β`, needs
   `n ≥ (1 - η) / η * log ((1 - α) / β)` samples.
7. `no_confirmation_of_subset`: the same bound for a test of any class whose members are all
   covered by `N` balls of radius `r`.

`iid_exists_forall_mem_le` is the simpler bound for a finite list of candidate sets.
-/

@[expose] public section

open Set Metric MeasureTheory
open scoped ENNReal NNReal

namespace ManifoldHypothesis

/-! ### Samples -/

section Product

variable {X : Type*} [MeasurableSpace X]

/-- The law of a sample of `n` independent draws from `μ`. -/
noncomputable abbrev iid (μ : Measure X) (n : ℕ) : Measure (Fin n → X) :=
  Measure.pi fun _ => μ

/-- The chance that all `n` draws land in `T` is the mass of `T` to the power `n`. -/
theorem iid_forall_mem (μ : Measure X) [SigmaFinite μ] (n : ℕ) (T : Set X) :
    iid μ n {x | ∀ i, x i ∈ T} = μ T ^ n := by
  have hset : {x : Fin n → X | ∀ i, x i ∈ T} = Set.pi univ fun _ => T := by
    ext x; simp
  rw [hset, Measure.pi_pi]
  simp

/-- **A finite list of candidates.** If each of `K` regions has mass at most `q`, the chance that
`n` independent draws all land in one and the same region is at most `K * q ^ n`. -/
theorem iid_exists_forall_mem_le (μ : Measure X) [SigmaFinite μ] {K n : ℕ} (T : Fin K → Set X)
    {q : ℝ≥0∞} (h : ∀ k, μ (T k) ≤ q) :
    iid μ n {x | ∃ k, ∀ i, x i ∈ T k} ≤ K * q ^ n := by
  have hset : {x : Fin n → X | ∃ k, ∀ i, x i ∈ T k} = ⋃ k, {x | ∀ i, x i ∈ T k} := by
    ext x; simp
  rw [hset]
  calc iid μ n (⋃ k, {x | ∀ i, x i ∈ T k})
      ≤ ∑ k, iid μ n {x | ∀ i, x i ∈ T k} := measure_iUnion_fintype_le _ _
    _ ≤ ∑ _k : Fin K, q ^ n := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [iid_forall_mem]
        exact pow_le_pow_left' (h k) n
    _ = K * q ^ n := by simp

/-- If `ν` dominates `c` times `μ`, the law of an `n`-sample from `ν` dominates `c ^ n` times the
law of an `n`-sample from `μ`. -/
theorem pow_smul_iid_le {μ ν : Measure X} [SigmaFinite μ] [SigmaFinite ν] {c : ℝ≥0}
    (h : c • μ ≤ ν) (n : ℕ) : c ^ n • iid μ n ≤ iid ν n := by
  unfold iid
  rw [← pi_smul_const]
  exact pi_mono fun _ => h

/-- The same for one set of samples. The set need not be measurable. -/
theorem pow_mul_iid_le {μ ν : Measure X} [SigmaFinite μ] [SigmaFinite ν] {c : ℝ≥0}
    (h : c • μ ≤ ν) (n : ℕ) (A : Set (Fin n → X)) :
    (c : ℝ≥0∞) ^ n * iid μ n A ≤ iid ν n A := by
  have h2 := pow_smul_iid_le h n A
  rwa [smul_apply, ENNReal.smul_def, smul_eq_mul, ENNReal.coe_pow] at h2

/-- The same for a test that accepts the sample `x` with probability `φ x`. -/
theorem pow_mul_lintegral_iid_le {μ ν : Measure X} [SigmaFinite μ] [SigmaFinite ν] {c : ℝ≥0}
    (h : c • μ ≤ ν) (n : ℕ) (φ : (Fin n → X) → ℝ≥0∞) :
    (c : ℝ≥0∞) ^ n * ∫⁻ x, φ x ∂(iid μ n) ≤ ∫⁻ x, φ x ∂(iid ν n) := by
  have h2 := lintegral_mono' (pow_smul_iid_le h n) (le_refl φ)
  rwa [lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul, ENNReal.coe_pow] at h2

/-- **Too few samples cannot tell `ν` from `μ`.** Let `ν` give every set at least `1 - η` times
the mass `μ` gives it. Then every set `A` of `n`-samples has `ν`-probability at least
`(1 - η) ^ n` times its `μ`-probability. The set `A` is arbitrary: this holds for the acceptance
set of any test. -/
theorem iid_real_ge {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {η : ℝ}
    (hη : η ≤ 1) (hν : ∀ s, ENNReal.ofReal (1 - η) * μ s ≤ ν s) (n : ℕ) (A : Set (Fin n → X)) :
    (1 - η) ^ n * (iid μ n).real A ≤ (iid ν n).real A := by
  have hc : (Real.toNNReal (1 - η)) • μ ≤ ν := by
    refine Measure.le_iff'.2 fun s => ?_
    rw [smul_apply, ENNReal.smul_def, smul_eq_mul]
    exact hν s
  have h := pow_mul_iid_le hc n A
  have h2 := ENNReal.toReal_mono (measure_ne_top _ _) h
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.coe_toReal,
    Real.coe_toNNReal _ (by linarith)] at h2
  exact h2

end Product

/-! ### Sample sizes -/

section Arithmetic

/-- `n ≥ log (K / β) / η` samples make `K * (1 - η) ^ n` at most `β`. -/
theorem card_mul_one_sub_pow_le {K n : ℕ} {η β : ℝ} (hK : 0 < K) (hη0 : 0 < η) (hη1 : η ≤ 1)
    (hβ : 0 < β) (hn : Real.log (K / β) / η ≤ n) : (K : ℝ) * (1 - η) ^ n ≤ β := by
  have hK' : (0 : ℝ) < K := Nat.cast_pos.2 hK
  have h1 : (1 - η) ^ n ≤ Real.exp (-(η * n)) := by
    calc (1 - η) ^ n ≤ Real.exp (-η) ^ n :=
          pow_le_pow_left₀ (by linarith) (Real.one_sub_le_exp_neg η) n
      _ = Real.exp (-(η * n)) := by rw [← Real.exp_nat_mul]; ring_nf
  have h2 : Real.log (K / β) ≤ η * n := by
    rw [div_le_iff₀ hη0] at hn; linarith
  have h3 : Real.exp (-(η * n)) ≤ β / K := by
    have h4 : Real.exp (-(η * n)) ≤ Real.exp (-Real.log (K / β)) :=
      Real.exp_le_exp.2 (by linarith)
    have h5 : Real.exp (-Real.log (K / β)) = β / K := by
      rw [Real.exp_neg, Real.exp_log (div_pos hK' hβ), inv_div]
    linarith
  calc (K : ℝ) * (1 - η) ^ n ≤ K * (β / K) := by gcongr; exact h1.trans h3
    _ = β := by field_simp

/-- `n - N ≥ (N * log n + log (1 / β)) / η` samples make `n ^ N * (1 - η) ^ (n - N)` at most
`β`. -/
theorem pow_mul_one_sub_pow_le {N n : ℕ} {η β : ℝ} (hn : 0 < n) (hN : N ≤ n) (hη0 : 0 < η)
    (hη1 : η ≤ 1) (hβ : 0 < β)
    (h : (N * Real.log n + Real.log (1 / β)) / η ≤ (n : ℝ) - N) :
    (n : ℝ) ^ N * (1 - η) ^ (n - N) ≤ β := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have h1 : (1 - η) ^ (n - N) ≤ Real.exp (-(η * ((n : ℝ) - N))) := by
    calc (1 - η) ^ (n - N) ≤ Real.exp (-η) ^ (n - N) :=
          pow_le_pow_left₀ (by linarith) (Real.one_sub_le_exp_neg η) _
      _ = Real.exp (-(η * ((n : ℝ) - N))) := by
          rw [← Real.exp_nat_mul, Nat.cast_sub hN]; ring_nf
  have h2 : (n : ℝ) ^ N = Real.exp (N * Real.log n) := by
    rw [Real.exp_nat_mul, Real.exp_log hn']
  have h3 : N * Real.log n + Real.log (1 / β) ≤ η * ((n : ℝ) - N) := by
    rw [div_le_iff₀ hη0] at h; linarith
  calc (n : ℝ) ^ N * (1 - η) ^ (n - N)
      ≤ Real.exp (N * Real.log n) * Real.exp (-(η * ((n : ℝ) - N))) := by
        rw [h2]; gcongr
    _ = Real.exp (N * Real.log n - η * ((n : ℝ) - N)) := by
        rw [← Real.exp_add]; ring_nf
    _ ≤ Real.exp (-Real.log (1 / β)) := Real.exp_le_exp.2 (by linarith)
    _ = β := by
        rw [Real.exp_neg, Real.exp_log (by positivity), one_div, inv_inv]

/-- If `(1 - η) ^ n * (1 - α) ≤ β`, then `n` is at least `(1 - η) / η * log ((1 - α) / β)`. -/
theorem le_of_one_sub_pow_mul_le {n : ℕ} {η α β : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (hα : α < 1)
    (hβ : 0 < β) (h : (1 - η) ^ n * (1 - α) ≤ β) :
    (1 - η) / η * Real.log ((1 - α) / β) ≤ n := by
  have h1η : 0 < 1 - η := by linarith
  have h1α : 0 < 1 - α := by linarith
  have hlog : Real.log ((1 - α) / β) ≤ n * Real.log (1 / (1 - η)) := by
    have h1 : (1 - α) / β ≤ (1 / (1 - η)) ^ n := by
      rw [div_le_iff₀ hβ, one_div, inv_pow]
      rw [← div_eq_inv_mul, le_div_iff₀ (pow_pos h1η n)]
      linarith
    calc Real.log ((1 - α) / β) ≤ Real.log ((1 / (1 - η)) ^ n) :=
          Real.log_le_log (div_pos h1α hβ) h1
      _ = n * Real.log (1 / (1 - η)) := Real.log_pow _ _
  have hle : Real.log (1 / (1 - η)) ≤ η / (1 - η) := by
    have := Real.log_le_sub_one_of_pos (one_div_pos.2 h1η)
    have h2 : 1 / (1 - η) - 1 = η / (1 - η) := by field_simp; ring
    linarith
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  calc (1 - η) / η * Real.log ((1 - α) / β)
      ≤ (1 - η) / η * (n * (η / (1 - η))) := by
        gcongr
        exact hlog.trans (mul_le_mul_of_nonneg_left hle hn0)
    _ = n := by field_simp

end Arithmetic

section TwoPoint

variable {X : Type*} [MeasurableSpace X]

/-- **How many samples it takes to tell `ν` from `μ`.** Let `ν` give every set at least `1 - η`
times the mass `μ` gives it. If a test accepts under `μ` with probability at least `1 - α` and
under `ν` with probability at most `β`, its sample size is at least
`(1 - η) / η * log ((1 - α) / β)`. -/
theorem sample_size_ge {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {η α β : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (hα : α < 1) (hβ : 0 < β)
    (hν : ∀ s, ENNReal.ofReal (1 - η) * μ s ≤ ν s) {n : ℕ} (A : Set (Fin n → X))
    (hμA : 1 - α ≤ (iid μ n).real A) (hνA : (iid ν n).real A ≤ β) :
    (1 - η) / η * Real.log ((1 - α) / β) ≤ n := by
  refine le_of_one_sub_pow_mul_le hη0 hη1 hα hβ ?_
  have h := iid_real_ge hη1.le hν n A
  have hpow : 0 ≤ (1 - η) ^ n := pow_nonneg (by linarith) n
  calc (1 - η) ^ n * (1 - α) ≤ (1 - η) ^ n * (iid μ n).real A :=
        mul_le_mul_of_nonneg_left hμA hpow
    _ ≤ (iid ν n).real A := h
    _ ≤ β := hνA

end TwoPoint

/-! ### The covering test -/

section Compression

variable {X : Type*} [PseudoMetricSpace X]

/-- The covering test: accept a sample of `n` points when `N` closed balls of radius `ρ` cover
it. -/
def coverAccept (N : ℕ) (ρ : ℝ) (n : ℕ) : Set (Fin n → X) :=
  {x | CoveredBy (range x) N ρ}

/-- **With no more samples than balls, the covering test accepts everything.** Put one ball on
each sample point. -/
theorem coverAccept_eq_univ_of_le [Nonempty X] {N n : ℕ} (h : n ≤ N) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    coverAccept (X := X) N ρ n = univ := by
  classical
  refine eq_univ_of_forall fun x => ?_
  have hcard : (Finset.univ.image x).card ≤ N :=
    (Finset.card_image_le.trans (by simp)).trans h
  have := coveredBy_of_card_le (Finset.univ.image x) hρ hcard
  simpa [coverAccept] using this

/-- If `N` balls of radius `ρ` cover a nonempty sample, then `N` balls of radius `2 * ρ` centred
at sample points cover it. Move each ball's centre to a sample point inside that ball. -/
theorem exists_sample_centres {N n : ℕ} (hn : 0 < n) {ρ : ℝ} {x : Fin n → X}
    (h : CoveredBy (range x) N ρ) :
    ∃ s : Fin N → Fin n, ∀ i, ∃ j, dist (x i) (x (s j)) ≤ 2 * ρ := by
  obtain ⟨c, hc⟩ := h
  have hcov : ∀ i, ∃ j, dist (x i) (c j) ≤ ρ := fun i => by
    simpa using hc (mem_range_self i)
  -- For each ball, a sample point inside it if there is one.
  have hsel : ∀ j, ∃ i₀ : Fin n, (∃ i, dist (x i) (c j) ≤ ρ) → dist (x i₀) (c j) ≤ ρ := by
    intro j
    by_cases hex : ∃ i, dist (x i) (c j) ≤ ρ
    · obtain ⟨i₀, hi₀⟩ := hex
      exact ⟨i₀, fun _ => hi₀⟩
    · exact ⟨⟨0, hn⟩, fun h => absurd h hex⟩
  choose s hs using hsel
  refine ⟨s, fun i => ?_⟩
  obtain ⟨j, hj⟩ := hcov i
  refine ⟨j, ?_⟩
  have h2 := hs j ⟨i, hj⟩
  calc dist (x i) (x (s j)) ≤ dist (x i) (c j) + dist (c j) (x (s j)) := dist_triangle _ _ _
    _ ≤ ρ + ρ := by
        gcongr
        rw [dist_comm]; exact h2
    _ = 2 * ρ := by ring

variable [MeasurableSpace X] [OpensMeasurableSpace X] [SecondCountableTopology X]

/-- Fix the positions `s` of the centres in the sample. If every `N` balls of radius `ρ` hold mass
at most `q`, the chance that every draw is within `ρ` of a draw at one of those positions is at
most `q ^ (n - N)`.

The draws at the chosen positions fix `N` balls. Each of the at least `n - N` other draws is
independent of them and lands in those balls with probability at most `q`. -/
theorem iid_near_selected_le (μ : Measure X) [IsProbabilityMeasure μ] {N n : ℕ} {ρ : ℝ}
    {q : ℝ≥0∞} (hq : q ≤ 1) (h : ∀ c : Fin N → X, μ (⋃ j, closedBall (c j) ρ) ≤ q)
    (s : Fin N → Fin n) :
    iid μ n {x | ∀ i, ∃ j, dist (x i) (x (s j)) ≤ ρ} ≤ q ^ (n - N) := by
  classical
  let p : Fin n → Prop := fun i => ∃ j, s j = i
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n => X) p
  -- In split coordinates: every draw off the chosen positions is near a draw at a chosen one.
  let T : Set ((∀ _ : {i // p i}, X) × (∀ _ : {i // ¬ p i}, X)) :=
    {yz | ∀ i : {i // ¬ p i}, ∃ j, dist (yz.2 i) (yz.1 ⟨s j, j, rfl⟩) ≤ ρ}
  have hT : MeasurableSet T := by
    have hTeq : T = ⋂ i : {i // ¬ p i}, ⋃ j : Fin N,
        {yz | dist (yz.2 i) (yz.1 ⟨s j, j, rfl⟩) ≤ ρ} := by
      ext yz; simp [T]
    rw [hTeq]
    refine MeasurableSet.iInter fun i => MeasurableSet.iUnion fun j => ?_
    exact measurableSet_le
      (((measurable_pi_apply i).comp measurable_snd).dist
        ((measurable_pi_apply _).comp measurable_fst)) measurable_const
  have hsub : {x : Fin n → X | ∀ i, ∃ j, dist (x i) (x (s j)) ≤ ρ} ⊆ e ⁻¹' T := by
    intro x hx i
    exact hx i
  have hmp := measurePreserving_piEquivPiSubtypeProd (fun _ : Fin n => μ) p
  calc iid μ n {x | ∀ i, ∃ j, dist (x i) (x (s j)) ≤ ρ}
      ≤ iid μ n (e ⁻¹' T) := measure_mono hsub
    _ = ((Measure.pi fun _ : {i // p i} => μ).prod (Measure.pi fun _ : {i // ¬ p i} => μ)) T :=
        hmp.measure_preimage_equiv T
    _ ≤ ∫⁻ y, (Measure.pi fun _ : {i // ¬ p i} => μ) (Prod.mk y ⁻¹' T)
          ∂(Measure.pi fun _ : {i // p i} => μ) := Measure.prod_apply_le hT
    _ ≤ ∫⁻ _y, q ^ (n - N) ∂(Measure.pi fun _ : {i // p i} => μ) := by
        refine lintegral_mono fun y => ?_
        have hslice : Prod.mk y ⁻¹' T =
            Set.pi univ fun _ : {i // ¬ p i} => ⋃ j, closedBall (y ⟨s j, j, rfl⟩) ρ := by
          ext z; simp [T, mem_closedBall]
        rw [hslice, Measure.pi_pi]
        simp only [Finset.prod_const, Finset.card_univ]
        have hcard : n - N ≤ Fintype.card {i // ¬ p i} := by
          have h1 : Fintype.card {i // p i} ≤ N := by
            have h3 : Fintype.card {i // p i} ≤ Fintype.card (Fin N) :=
              Fintype.card_le_of_surjective (fun j : Fin N => (⟨s j, j, rfl⟩ : {i // p i}))
                (fun ⟨i, j, hj⟩ => ⟨j, Subtype.ext hj⟩)
            simpa using h3
          have h2 := Fintype.card_subtype_compl p
          simp only [Fintype.card_fin] at h2
          omega
        calc μ (⋃ j, closedBall (y ⟨s j, j, rfl⟩) ρ) ^ Fintype.card {i // ¬ p i}
            ≤ q ^ Fintype.card {i // ¬ p i} := pow_le_pow_left' (h _) _
          _ ≤ q ^ (n - N) := pow_le_pow_right_of_le_one' hq hcard
    _ = q ^ (n - N) := by simp

/-- **The covering test rejects a spread-out distribution.** If every `N` balls of radius `2 * ρ`
hold mass at most `q`, the chance that `N` balls of radius `ρ` cover a sample of `n` draws is at
most `n ^ N * q ^ (n - N)`.

There are `n ^ N` ways to choose the positions of the centres, and `iid_near_selected_le` bounds
each. -/
theorem iid_coverAccept_le (μ : Measure X) [IsProbabilityMeasure μ] {N n : ℕ} (hn : 0 < n)
    {ρ : ℝ} {q : ℝ≥0∞} (hq : q ≤ 1)
    (h : ∀ c : Fin N → X, μ (⋃ j, closedBall (c j) (2 * ρ)) ≤ q) :
    iid μ n (coverAccept N ρ n) ≤ (n : ℝ≥0∞) ^ N * q ^ (n - N) := by
  have hsub : coverAccept N ρ n ⊆
      ⋃ s : Fin N → Fin n, {x : Fin n → X | ∀ i, ∃ j, dist (x i) (x (s j)) ≤ 2 * ρ} := by
    intro x hx
    obtain ⟨s, hs⟩ := exists_sample_centres hn hx
    exact mem_iUnion.2 ⟨s, hs⟩
  calc iid μ n (coverAccept N ρ n)
      ≤ iid μ n (⋃ s : Fin N → Fin n, {x | ∀ i, ∃ j, dist (x i) (x (s j)) ≤ 2 * ρ}) :=
        measure_mono hsub
    _ ≤ ∑ s : Fin N → Fin n, iid μ n {x | ∀ i, ∃ j, dist (x i) (x (s j)) ≤ 2 * ρ} :=
        measure_iUnion_fintype_le _ _
    _ ≤ ∑ _s : Fin N → Fin n, q ^ (n - N) :=
        Finset.sum_le_sum fun s _ => iid_near_selected_le μ hq h s
    _ = (n : ℝ≥0∞) ^ N * q ^ (n - N) := by simp

omit [OpensMeasurableSpace X] [SecondCountableTopology X] in
/-- **The covering test accepts when the mass is near a member of the class.** Let `M` be covered
by `N` balls of radius `r`. The chance that the covering test with radius `r + ε` accepts is at
least the mass within `ε` of `M`, to the power `n`. -/
theorem iid_coverAccept_ge (μ : Measure X) [SigmaFinite μ] {N : ℕ} (n : ℕ) {r ε : ℝ} {M : Set X}
    (hM : CoveredBy M N r) (hr : 0 ≤ r) (hε : 0 ≤ ε) :
    μ (cthickening ε M) ^ n ≤ iid μ n (coverAccept N (r + ε) n) := by
  rw [← iid_forall_mem]
  refine measure_mono fun x hx => ?_
  exact (hM.cthickening hr hε).mono (range_subset_iff.2 hx)

end Compression

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [NormedSpace ℝ E] in
/-- **The covering test never rejects a distribution that satisfies the hypothesis exactly.**
If some set covered by `N` balls of radius `r` has all of the mass of `μ` within `ε` of it, the
covering test with radius `r + ε` accepts a sample of any size with probability 1. -/
theorem covering_test_accepts {μ : Measure E} [IsProbabilityMeasure μ] {N : ℕ} (n : ℕ) {r ε : ℝ}
    (hr : 0 ≤ r) (hε : 0 ≤ ε) (h : Hypothesis (coveredSets N r) μ ε 0) :
    iid μ n (coverAccept N (r + ε) n) = 1 := by
  obtain ⟨M, hM, hnear⟩ := h
  have h0 : μ (cthickening ε M)ᶜ = 0 := by
    rw [NearSet, ENNReal.ofReal_zero] at hnear
    exact le_antisymm hnear zero_le
  have h1 : μ (cthickening ε M) = 1 :=
    (prob_compl_eq_zero_iff isClosed_cthickening.measurableSet).1 h0
  refine le_antisymm prob_le_one ?_
  have h2 := iid_coverAccept_ge μ n hM hr hε
  rwa [h1, one_pow] at h2

variable [SecondCountableTopology E]

/-- **The covering test rejects a distribution that fails the hypothesis at a larger distance.**
Suppose every set covered by `N` balls of radius `r` leaves mass at least `η` farther than
`r + 2 * ε` from it (`FarFromAll`). Then the covering test with radius `r + ε` accepts a sample of
`n` draws with probability at most `n ^ N * (1 - η) ^ (n - N)`. -/
theorem covering_test_rejects {μ : Measure E} [IsProbabilityMeasure μ] {N n : ℕ} (hn : 0 < n)
    {r ε η : ℝ} (hr : 0 ≤ r) (hε : 0 ≤ ε) (h : FarFromAll μ N r (r + 2 * ε) η) :
    iid μ n (coverAccept N (r + ε) n) ≤ (n : ℝ≥0∞) ^ N * (1 - ENNReal.ofReal η) ^ (n - N) := by
  refine iid_coverAccept_le μ hn tsub_le_self fun c => ?_
  set M : Set E := ⋃ j, closedBall (c j) r with hMdef
  have hfar : ENNReal.ofReal η ≤ μ (cthickening (r + 2 * ε) M)ᶜ := h M ⟨c, subset_rfl⟩
  have hsub : (⋃ j, closedBall (c j) (2 * (r + ε))) ⊆ cthickening (r + 2 * ε) M := by
    refine iUnion_subset fun j => ?_
    have heq : 2 * (r + ε) = (r + 2 * ε) + r := by ring
    rw [heq, ← cthickening_closedBall (by positivity) hr]
    exact cthickening_subset_of_subset _ (subset_iUnion (fun j => closedBall (c j) r) j)
  have hmeas : MeasurableSet (cthickening (r + 2 * ε) M) := isClosed_cthickening.measurableSet
  calc μ (⋃ j, closedBall (c j) (2 * (r + ε))) ≤ μ (cthickening (r + 2 * ε) M) :=
        measure_mono hsub
    _ = 1 - μ (cthickening (r + 2 * ε) M)ᶜ := by
        rw [prob_compl_eq_one_sub hmeas]
        exact (ENNReal.sub_sub_cancel ENNReal.one_ne_top prob_le_one).symm
    _ ≤ 1 - ENNReal.ofReal η := tsub_le_tsub_left hfar 1

/-- **How many samples the covering test needs.** Under the assumption of
`covering_test_rejects`, the test accepts with probability at most `β` as soon as
`n - N ≥ (N * log n + log (1 / β)) / η`. The dimension of the surrounding space does not
appear. -/
theorem covering_test_rejects_of_sample_size {μ : Measure E} [IsProbabilityMeasure μ] {N n : ℕ}
    (hn : 0 < n) (hN : N ≤ n) {r ε η β : ℝ} (hr : 0 ≤ r) (hε : 0 ≤ ε) (hη0 : 0 < η)
    (hη1 : η ≤ 1) (hβ : 0 < β) (h : FarFromAll μ N r (r + 2 * ε) η)
    (hsize : (N * Real.log n + Real.log (1 / β)) / η ≤ (n : ℝ) - N) :
    (iid μ n).real (coverAccept N (r + ε) n) ≤ β := by
  have h1 := covering_test_rejects hn hr hε h
  have h2 := pow_mul_one_sub_pow_le hn hN hη0 hη1 hβ hsize
  have h3 : (n : ℝ≥0∞) ^ N * (1 - ENNReal.ofReal η) ^ (n - N) =
      ENNReal.ofReal ((n : ℝ) ^ N * (1 - η) ^ (n - N)) := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (Nat.cast_nonneg n),
      ENNReal.ofReal_natCast, ENNReal.ofReal_pow (by linarith),
      ENNReal.ofReal_sub _ hη0.le, ENNReal.ofReal_one]
  rw [h3] at h1
  exact ENNReal.toReal_le_of_le_ofReal hβ.le (h1.trans (ENNReal.ofReal_le_ofReal h2))

end Normed

/-! ### What no test can do -/

section Mixture

variable {X : Type*} [MeasurableSpace X]

/-- The mixture that draws from `ρ` with probability `η` and from `μ` otherwise. -/
noncomputable def mix (η : ℝ) (μ ρ : Measure X) : Measure X :=
  ENNReal.ofReal (1 - η) • μ + ENNReal.ofReal η • ρ

/-- A mixture of two probability distributions is a probability distribution. -/
theorem mix_isProbabilityMeasure {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (μ ρ : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ρ] : IsProbabilityMeasure (mix η μ ρ) := by
  refine ⟨?_⟩
  simp only [mix, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (by linarith) hη0]
  simp

/-- The mixture gives every set at least `1 - η` times the mass `μ` gives it. -/
theorem le_mix (η : ℝ) (μ ρ : Measure X) (s : Set X) :
    ENNReal.ofReal (1 - η) * μ s ≤ mix η μ ρ s := by
  simp only [mix, add_apply, smul_apply, smul_eq_mul]
  exact le_self_add

/-- The mixture gives every set at least `η` times the mass `ρ` gives it. -/
theorem le_mix' (η : ℝ) (μ ρ : Measure X) (s : Set X) :
    ENNReal.ofReal η * ρ s ≤ mix η μ ρ s := by
  simp only [mix, add_apply, smul_apply, smul_eq_mul]
  exact le_add_self

/-- A mixture of two distributions that sit on `K` sits on `K`. -/
theorem OnSet.mix {μ ρ : Measure X} {K : Set X} (hμ : OnSet μ K) (hρ : OnSet ρ K) (η : ℝ) :
    OnSet (ManifoldHypothesis.mix η μ ρ) K := by
  unfold OnSet at *
  simp [ManifoldHypothesis.mix, hμ, hρ]

/-- The point mass at a point of a measurable set `K` sits on `K`. -/
theorem onSet_dirac {K : Set X} (hK : MeasurableSet K) {x : X} (hx : x ∈ K) :
    OnSet (Measure.dirac x) K := by
  unfold OnSet
  rw [Measure.dirac_apply' _ hK.compl]
  simp [hx]

end Mixture

section Alternative

variable {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E]

/-- **Mixing in a spread-out distribution breaks the hypothesis.** Let `ρ` be a probability
distribution such that no ball of radius `r + ε` holds `ρ`-mass more than `b`, with
`N * b ≤ 1 / 2`. Then for any `μ`, the mixture that draws from `ρ` with probability `η` leaves
mass at least `η / 2` farther than `ε` from every set covered by `N` balls of radius `r`. -/
theorem mix_far (μ : Measure E) {ρ : Measure E} [IsProbabilityMeasure ρ] {η : ℝ} (hη0 : 0 ≤ η)
    {N : ℕ} {r ε : ℝ} {b : ℝ≥0∞} (hr : 0 ≤ r) (hε : 0 ≤ ε)
    (hb : ∀ x, ρ (closedBall x (r + ε)) ≤ b) (hNb : N * b ≤ 1 / 2) {M : Set E}
    (hM : CoveredBy M N r) : ENNReal.ofReal (η / 2) ≤ mix η μ ρ (cthickening ε M)ᶜ := by
  have h1 : ρ (cthickening ε M) ≤ 1 / 2 :=
    (measure_cthickening_le_of_ball_le hM hr hε hb).trans hNb
  have h2 : (1 : ℝ≥0∞) / 2 ≤ ρ (cthickening ε M)ᶜ := by
    have h3 : (1 : ℝ≥0∞) ≤ 1 / 2 + ρ (cthickening ε M)ᶜ := by
      calc (1 : ℝ≥0∞) = ρ univ := measure_univ.symm
        _ ≤ ρ (cthickening ε M) + ρ (cthickening ε M)ᶜ := measure_univ_le_add_compl _
        _ ≤ 1 / 2 + ρ (cthickening ε M)ᶜ := by gcongr
    have h4 : (1 : ℝ≥0∞) / 2 + 1 / 2 ≤ 1 / 2 + ρ (cthickening ε M)ᶜ := by
      rwa [ENNReal.add_halves]
    exact (ENNReal.add_le_add_iff_left (by simp)).1 h4
  calc ENNReal.ofReal (η / 2) = ENNReal.ofReal η * (1 / 2) := by
        rw [div_eq_mul_inv, ENNReal.ofReal_mul hη0, ENNReal.ofReal_inv_of_pos (by norm_num)]
        simp
    _ ≤ ENNReal.ofReal η * ρ (cthickening ε M)ᶜ := by gcongr
    _ ≤ mix η μ ρ (cthickening ε M)ᶜ := le_mix' η μ ρ _

end Alternative

section AlternativeDensity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- `mix_far` for a distribution `ρ` whose density is at most `c`: if
`N * c * (r + ε) ^ D * (volume of the unit ball) ≤ 1 / 2`, the mixture leaves mass at least
`η / 2` farther than `ε` from every set covered by `N` balls of radius `r`. -/
theorem mix_far_of_density (vol : Measure E) [vol.IsAddHaarMeasure] (μ : Measure E)
    {ρ : Measure E} [IsProbabilityMeasure ρ] {c : ℝ≥0∞} (hρ : ρ ≤ c • vol) {η : ℝ}
    (hη0 : 0 ≤ η) {N : ℕ} {r ε : ℝ} (hr : 0 ≤ r) (hε : 0 ≤ ε)
    (h : N * (c * (ENNReal.ofReal ((r + ε) ^ Module.finrank ℝ E) * vol (ball (0 : E) 1))) ≤ 1 / 2)
    {M : Set E} (hM : CoveredBy M N r) :
    ENNReal.ofReal (η / 2) ≤ mix η μ ρ (cthickening ε M)ᶜ := by
  rw [← Measure.addHaar_closedBall vol _ (add_nonneg hr hε)] at h
  exact mix_far μ hη0 hr hε (fun x => measure_closedBall_le_of_density vol hρ x (r + ε)) h hM

end AlternativeDensity

section NoConfirmation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E] [MeasurableSpace E] [BorelSpace E]

/-- **Next to every distribution there is one that fails the hypothesis and looks almost the
same.** Let `μ` be any probability distribution on a space of dimension at least 1, and let
`0 ≤ η ≤ 1`. There is a probability distribution `ν` such that

* every set covered by `N` balls of radius `r` leaves `ν`-mass at least `η / 2` farther than `ε`
  from it (`FarFromAll ν N r ε (η / 2)`), and
* `ν` gives every set at least `1 - η` times the mass `μ` gives it.

`ν` draws from `μ` with probability `1 - η` and, with probability `η`, from the uniform
distribution on a ball so large that `N` balls of radius `r + ε` hold at most half of it. -/
theorem exists_alternative (vol : Measure E) [vol.IsAddHaarMeasure] (μ : Measure E)
    [IsProbabilityMeasure μ] (N : ℕ) {r ε η : ℝ} (hr : 0 ≤ r) (hε : 0 ≤ ε) (hη0 : 0 ≤ η)
    (hη1 : η ≤ 1) :
    ∃ ν : Measure E, IsProbabilityMeasure ν ∧ FarFromAll ν N r ε (η / 2) ∧
      ∀ s, ENNReal.ofReal (1 - η) * μ s ≤ ν s := by
  have hρ : 0 ≤ r + ε := add_nonneg hr hε
  -- A ball so large that `N` balls of radius `r + ε` hold at most half of its uniform mass.
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  set R : ℝ := (2 * N + 1) * (r + ε) + 1 with hR
  have hRpos : 0 < R := by positivity
  have := uniformBall_isProbabilityMeasure vol hRpos
  have hD : 0 < Module.finrank ℝ E := Module.finrank_pos
  have hratio0 : 0 ≤ (r + ε) / R := div_nonneg hρ hRpos.le
  have hratio1 : (r + ε) / R ≤ 1 := by
    rw [div_le_one hRpos, hR]
    nlinarith [mul_nonneg hN0 hρ]
  have hNb : (N : ℝ≥0∞) * ENNReal.ofReal (((r + ε) / R) ^ Module.finrank ℝ E) ≤ 1 / 2 := by
    have hreal : (N : ℝ) * ((r + ε) / R) ^ Module.finrank ℝ E ≤ 1 / 2 := by
      have hpow : ((r + ε) / R) ^ Module.finrank ℝ E ≤ (r + ε) / R := by
        calc ((r + ε) / R) ^ Module.finrank ℝ E ≤ ((r + ε) / R) ^ 1 :=
              pow_le_pow_of_le_one hratio0 hratio1 hD
          _ = (r + ε) / R := pow_one _
      calc (N : ℝ) * ((r + ε) / R) ^ Module.finrank ℝ E ≤ N * ((r + ε) / R) := by gcongr
        _ = (N * (r + ε)) / R := by ring
        _ ≤ 1 / 2 := by
            rw [div_le_iff₀ hRpos, hR]
            nlinarith [mul_nonneg hN0 hρ]
    calc (N : ℝ≥0∞) * ENNReal.ofReal (((r + ε) / R) ^ Module.finrank ℝ E)
        = ENNReal.ofReal (N * ((r + ε) / R) ^ Module.finrank ℝ E) := by
          rw [ENNReal.ofReal_mul (Nat.cast_nonneg N), ENNReal.ofReal_natCast]
      _ ≤ ENNReal.ofReal (1 / 2) := ENNReal.ofReal_le_ofReal hreal
      _ = 1 / 2 := by
          rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]
          simp
  refine ⟨mix η μ (uniformBall vol R), mix_isProbabilityMeasure hη0 hη1 _ _, ?_, le_mix η μ _⟩
  intro M hM
  exact mix_far μ hη0 hr hε (fun x => uniformBall_closedBall_le vol hRpos hρ x) hNb hM

/-- **No test confirms the bounded hypothesis from few samples.** Let `μ` be any probability
distribution, for instance one that satisfies the hypothesis exactly. Suppose a test on
`n`-samples, with acceptance set `A`,

* accepts under `μ` with probability at least `1 - α`, and
* accepts with probability at most `β` under every distribution `ν` for which every set covered
  by `N` balls of radius `r` leaves mass at least `η / 2` farther than `ε` away
  (`FarFromAll ν N r ε (η / 2)`).

Then `n ≥ (1 - η) / η * log ((1 - α) / β)`. -/
theorem no_confirmation (vol : Measure E) [vol.IsAddHaarMeasure] (μ : Measure E)
    [IsProbabilityMeasure μ] (N : ℕ) {r ε η α β : ℝ} (hr : 0 ≤ r) (hε : 0 ≤ ε) (hη0 : 0 < η)
    (hη1 : η < 1) (hα : α < 1) (hβ : 0 < β) {n : ℕ} (A : Set (Fin n → E))
    (hμA : 1 - α ≤ (iid μ n).real A)
    (hrej : ∀ ν : Measure E, IsProbabilityMeasure ν → FarFromAll ν N r ε (η / 2) →
      (iid ν n).real A ≤ β) :
    (1 - η) / η * Real.log ((1 - α) / β) ≤ n := by
  obtain ⟨ν, hνprob, hfar, hdom⟩ := exists_alternative vol μ N hr hε hη0.le hη1.le
  exact sample_size_ge hη0 hη1 hα hβ hdom A hμA (hrej ν hνprob hfar)

/-- **The same bound for every smaller class.** Let `𝓜` be any class of sets, each covered by
`N` balls of radius `r`: for instance a class of manifolds with such covers. A test that accepts
some `μ` with probability at least `1 - α`, and accepts with probability at most `β` every
distribution that leaves mass at least `η / 2` farther than `ε` from every member of `𝓜`, needs
`n ≥ (1 - η) / η * log ((1 - α) / β)`. A distribution that is far from every set covered by `N`
balls is far from every member of `𝓜`, so such a test meets the conditions of
`no_confirmation`. -/
theorem no_confirmation_of_subset (vol : Measure E) [vol.IsAddHaarMeasure] (μ : Measure E)
    [IsProbabilityMeasure μ] {𝓜 : Set (Set E)} (N : ℕ) {r ε η α β : ℝ}
    (h𝓜 : 𝓜 ⊆ coveredSets N r) (hr : 0 ≤ r) (hε : 0 ≤ ε) (hη0 : 0 < η) (hη1 : η < 1)
    (hα : α < 1) (hβ : 0 < β) {n : ℕ} (A : Set (Fin n → E)) (hμA : 1 - α ≤ (iid μ n).real A)
    (hrej : ∀ ν : Measure E, IsProbabilityMeasure ν →
      (∀ M ∈ 𝓜, ENNReal.ofReal (η / 2) ≤ ν (cthickening ε M)ᶜ) → (iid ν n).real A ≤ β) :
    (1 - η) / η * Real.log ((1 - α) / β) ≤ n :=
  no_confirmation vol μ N hr hε hη0 hη1 hα hβ A hμA fun ν hν hfar =>
    hrej ν hν fun M hM => hfar M (h𝓜 hM)

end NoConfirmation

end ManifoldHypothesis

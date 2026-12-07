module

public import ManifoldHypothesis.Bounded

/-!
# Two distributions that fail the bounded hypothesis

`Bounded.lean` shows that a distribution with a bounded density puts little mass near a set
covered by `N` balls. This file works the bound out for two distributions with nothing
low-dimensional about them.

1. `uniformBall_cthickening_le`: the uniform distribution on a ball of radius `R` in dimension `D`
   puts mass at most `N * ((r + ε) / R) ^ D` within `ε` of a set covered by `N` balls of
   radius `r`.
2. `stdGaussian_cthickening_le`: the standard Gaussian in dimension `D` puts mass at most
   `N * (r + ε) ^ D / (√2 ^ D * Γ(D / 2 + 1))` there. In an even dimension `D = 2 * k` this is
   `N * (r + ε) ^ (2 * k) / (2 ^ k * k!)` (`stdGaussian_cthickening_le_even`).
3. `stdGaussian_sixteen`: in 16 dimensions, a million balls of radius 1 hold less than a tenth of
   the mass of the standard Gaussian.

The file also proves the two facts about products of measures that the Gaussian bound needs and
that `Testing.lean` uses again: `pi_mono` and `pi_smul_const`.
-/

@[expose] public section

open Set Metric MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace ManifoldHypothesis

section Product

variable {X : Type*} [MeasurableSpace X]

/-- If each factor is dominated by the matching factor, the product measure is dominated by the
product measure. -/
theorem pi_mono : ∀ {n : ℕ} {μ ν : Fin n → Measure X} [∀ i, SigmaFinite (μ i)]
    [∀ i, SigmaFinite (ν i)], (∀ i, μ i ≤ ν i) → Measure.pi μ ≤ Measure.pi ν
  | 0, μ, ν, _, _, _ => by
    rw [Measure.pi_of_empty μ, Measure.pi_of_empty ν]
  | n + 1, μ, ν, _, _, h => by
    have hμ := (measurePreserving_piFinSuccAbove μ 0).symm
    have hν := (measurePreserving_piFinSuccAbove ν 0).symm
    rw [← hμ.map_eq, ← hν.map_eq]
    exact Measure.map_mono (Measure.prod_mono (h 0) (pi_mono fun j => h _))
      (MeasurableEquiv.measurable _)

/-- Scaling each of `n` equal factors by `c` scales the product measure by `c ^ n`. -/
theorem pi_smul_const {n : ℕ} (c : ℝ≥0) (μ : Measure X) [SigmaFinite μ] :
    Measure.pi (fun _ : Fin n => c • μ) = c ^ n • Measure.pi (fun _ : Fin n => μ) := by
  refine Measure.pi_eq fun s _ => ?_
  simp only [smul_apply, Measure.pi_pi, Measure.nnreal_smul_coe_apply,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [ENNReal.smul_def, smul_eq_mul, ENNReal.coe_pow]

end Product

section Uniform

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The uniform distribution on the closed ball of radius `R` about the origin: volume restricted
to the ball, divided by the volume of the ball. -/
noncomputable def uniformBall (vol : Measure E) (R : ℝ) : Measure E :=
  (vol (closedBall 0 R))⁻¹ • vol.restrict (closedBall 0 R)

omit [BorelSpace E] in
/-- It is a probability distribution. -/
theorem uniformBall_isProbabilityMeasure (vol : Measure E) [vol.IsAddHaarMeasure] {R : ℝ}
    (hR : 0 < R) : IsProbabilityMeasure (uniformBall vol R) := by
  refine ⟨?_⟩
  have h0 : vol (closedBall (0 : E) R) ≠ 0 := (measure_closedBall_pos vol 0 hR).ne'
  have htop : vol (closedBall (0 : E) R) ≠ ∞ := measure_closedBall_lt_top.ne
  simp [uniformBall, ENNReal.inv_mul_cancel h0 htop]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
/-- Its density is at most one over the volume of the ball. -/
theorem uniformBall_le (vol : Measure E) (R : ℝ) :
    uniformBall vol R ≤ (vol (closedBall 0 R))⁻¹ • vol := by
  unfold uniformBall
  gcongr
  exact Measure.restrict_le_self

/-- **The uniform distribution on a ball.** Let `M` be covered by `N` balls of radius `r`. The
uniform distribution on a ball of radius `R`, in a space of dimension `D`, puts mass at most
`N * ((r + ε) / R) ^ D` within `ε` of `M`. -/
theorem uniformBall_cthickening_le (vol : Measure E) [vol.IsAddHaarMeasure] {R : ℝ} (hR : 0 < R)
    {M : Set E} {N : ℕ} {r ε : ℝ} (hM : CoveredBy M N r) (hr : 0 ≤ r) (hε : 0 ≤ ε) :
    uniformBall vol R (cthickening ε M) ≤
      N * ENNReal.ofReal (((r + ε) / R) ^ Module.finrank ℝ E) := by
  refine (measure_cthickening_le_of_density' vol (uniformBall_le vol R) hM hr hε).trans_eq ?_
  congr 1
  set D := Module.finrank ℝ E
  set w := vol (ball (0 : E) 1)
  have hw0 : w ≠ 0 := (measure_ball_pos vol 0 one_pos).ne'
  have hwtop : w ≠ ∞ := measure_ball_lt_top.ne
  have hRD : ENNReal.ofReal (R ^ D) ≠ 0 := (ENNReal.ofReal_pos.2 (pow_pos hR D)).ne'
  rw [Measure.addHaar_closedBall vol _ hR.le,
    ENNReal.mul_inv (Or.inl hRD) (Or.inl ENNReal.ofReal_ne_top)]
  calc (ENNReal.ofReal (R ^ D))⁻¹ * w⁻¹ * (ENNReal.ofReal ((r + ε) ^ D) * w)
      = (ENNReal.ofReal (R ^ D))⁻¹ * ENNReal.ofReal ((r + ε) ^ D) * (w⁻¹ * w) := by ring
    _ = (ENNReal.ofReal (R ^ D))⁻¹ * ENNReal.ofReal ((r + ε) ^ D) := by
        rw [ENNReal.inv_mul_cancel hw0 hwtop, mul_one]
    _ = ENNReal.ofReal (((r + ε) / R) ^ D) := by
        rw [div_pow, ENNReal.ofReal_div_of_pos (pow_pos hR D), div_eq_mul_inv, mul_comm]

/-- No closed ball of radius `ρ` holds more than `(ρ / R) ^ D` of the uniform distribution on a
ball of radius `R`. -/
theorem uniformBall_closedBall_le (vol : Measure E) [vol.IsAddHaarMeasure] {R : ℝ} (hR : 0 < R)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (x : E) :
    uniformBall vol R (closedBall x ρ) ≤ ENNReal.ofReal ((ρ / R) ^ Module.finrank ℝ E) := by
  have hcov : CoveredBy (closedBall x ρ) 1 ρ := ⟨fun _ => x, fun y hy => mem_iUnion.2 ⟨0, hy⟩⟩
  have h := uniformBall_cthickening_le vol hR hcov hρ le_rfl
  rw [cthickening_zero, isClosed_closedBall.closure_eq, add_zero, Nat.cast_one, one_mul] at h
  exact h

end Uniform

section Gaussian

open Real in
/-- The density of the standard Gaussian on the line is at most `1 / √(2π)`. -/
theorem gaussianReal_le :
    gaussianReal 0 1 ≤ (Real.toNNReal (√(2 * π))⁻¹) • (volume : Measure ℝ) := by
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero]
  have h : ∀ x : ℝ, gaussianPDF 0 1 x ≤ ENNReal.ofReal (√(2 * π))⁻¹ := by
    intro x
    refine ENNReal.ofReal_le_ofReal ?_
    rw [gaussianPDFReal]
    have h1 : Real.exp (-(x - 0) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ))) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have h2 := sq_nonneg (x - 0)
      simp only [NNReal.coe_one, mul_one]
      linarith
    have h3 : (0 : ℝ) ≤ (√(2 * π * ((1 : ℝ≥0) : ℝ)))⁻¹ := by positivity
    calc (√(2 * π * ((1 : ℝ≥0) : ℝ)))⁻¹ * Real.exp (-(x - 0) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ)))
        ≤ (√(2 * π * ((1 : ℝ≥0) : ℝ)))⁻¹ * 1 := mul_le_mul_of_nonneg_left h1 h3
      _ = (√(2 * π))⁻¹ := by simp
  calc (volume : Measure ℝ).withDensity (gaussianPDF 0 1)
      ≤ (volume : Measure ℝ).withDensity (fun _ => ENNReal.ofReal (√(2 * π))⁻¹) :=
        withDensity_mono (Filter.Eventually.of_forall h)
    _ = ENNReal.ofReal (√(2 * π))⁻¹ • (volume : Measure ℝ) := withDensity_const _
    _ = (Real.toNNReal (√(2 * π))⁻¹) • (volume : Measure ℝ) := rfl

open Real in
/-- **The density of the standard Gaussian in dimension `D` is at most `(2π) ^ (-D / 2)`.** The
standard Gaussian gives every set at most `(1 / √(2π)) ^ D` times its volume. -/
theorem stdGaussian_le (D : ℕ) :
    stdGaussian (EuclideanSpace ℝ (Fin D)) ≤
      ENNReal.ofReal ((√(2 * π))⁻¹ ^ D) • (volume : Measure (EuclideanSpace ℝ (Fin D))) := by
  have hm : Measurable (WithLp.toLp 2 : (Fin D → ℝ) → EuclideanSpace ℝ (Fin D)) :=
    (PiLp.volume_preserving_toLp (Fin D)).measurable
  have h : stdGaussian (EuclideanSpace ℝ (Fin D)) ≤
      (Real.toNNReal (√(2 * π))⁻¹) ^ D • (volume : Measure (EuclideanSpace ℝ (Fin D))) := by
    rw [← map_pi_eq_stdGaussian, ← (PiLp.volume_preserving_toLp (Fin D)).map_eq,
      ← Measure.map_smul _ hm.aemeasurable]
    refine Measure.map_mono ?_ hm
    rw [volume_pi, ← pi_smul_const]
    exact pi_mono fun _ => gaussianReal_le
  have hc : ((Real.toNNReal (√(2 * π))⁻¹ ^ D : ℝ≥0) : ℝ≥0∞) =
      ENNReal.ofReal ((√(2 * π))⁻¹ ^ D) := by
    rw [ENNReal.coe_pow, ENNReal.ofReal_pow (by positivity)]
    rfl
  rw [← hc]
  exact h

open Real in
/-- **The standard Gaussian.** Let `M` be covered by `N` balls of radius `r`. The standard
Gaussian in dimension `D ≥ 1` puts mass at most `N * (r + ε) ^ D / (√2 ^ D * Γ(D / 2 + 1))`
within `ε` of `M`. Here `Γ` is the Gamma function, and `Γ(k + 1) = k!`. -/
theorem stdGaussian_cthickening_le {D : ℕ} [NeZero D] {M : Set (EuclideanSpace ℝ (Fin D))}
    {N : ℕ} {r ε : ℝ} (hM : CoveredBy M N r) (hr : 0 ≤ r) (hε : 0 ≤ ε) :
    stdGaussian (EuclideanSpace ℝ (Fin D)) (cthickening ε M) ≤
      N * ENNReal.ofReal ((r + ε) ^ D / (√2 ^ D * Gamma (D / 2 + 1))) := by
  refine (measure_cthickening_le_of_density volume (stdGaussian_le D) hM hr hε).trans_eq ?_
  congr 1
  have hρ : 0 ≤ r + ε := add_nonneg hr hε
  have hG : 0 < Gamma ((D : ℝ) / 2 + 1) := Gamma_pos_of_pos (by positivity)
  rw [EuclideanSpace.volume_closedBall, Fintype.card_fin, ← ENNReal.ofReal_pow hρ,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have h2π : √(2 * π) = √2 * √π := Real.sqrt_mul (by norm_num) π
  rw [h2π, mul_inv, mul_pow, inv_pow, inv_pow]
  have h1 : (√π) ^ D ≠ 0 := by positivity
  have h2 : (√2 : ℝ) ^ D ≠ 0 := by positivity
  field_simp

open Real in
/-- The same bound in an even dimension `2 * k`: `N * (r + ε) ^ (2 * k) / (2 ^ k * k!)`. -/
theorem stdGaussian_cthickening_le_even {k : ℕ} [NeZero (2 * k)]
    {M : Set (EuclideanSpace ℝ (Fin (2 * k)))} {N : ℕ} {r ε : ℝ} (hM : CoveredBy M N r)
    (hr : 0 ≤ r) (hε : 0 ≤ ε) :
    stdGaussian (EuclideanSpace ℝ (Fin (2 * k))) (cthickening ε M) ≤
      N * ENNReal.ofReal ((r + ε) ^ (2 * k) / (2 ^ k * k.factorial)) := by
  refine (stdGaussian_cthickening_le hM hr hε).trans_eq ?_
  congr 3
  have h1 : (√2 : ℝ) ^ (2 * k) = 2 ^ k := by
    rw [pow_mul, Real.sq_sqrt (by norm_num)]
  have h2 : (((2 * k : ℕ) : ℝ)) / 2 + 1 = (k : ℝ) + 1 := by
    push_cast
    ring
  rw [h1, h2, Real.Gamma_nat_eq_factorial]

/-- **A worked case.** In 16 dimensions, any set covered by a million balls of radius `r`, taken
together with everything within `ε` of it, holds less than a tenth of the mass of the standard
Gaussian, whenever `r + ε ≤ 1`. -/
theorem stdGaussian_sixteen {M : Set (EuclideanSpace ℝ (Fin 16))} {r ε : ℝ}
    (hM : CoveredBy M 1000000 r) (hr : 0 ≤ r) (hε : 0 ≤ ε) (hrε : r + ε ≤ 1) :
    stdGaussian (EuclideanSpace ℝ (Fin 16)) (cthickening ε M) ≤ ENNReal.ofReal (1 / 10) := by
  have h := stdGaussian_cthickening_le_even (k := 8) hM hr hε
  refine h.trans ?_
  have hpow : (r + ε) ^ (2 * 8) ≤ 1 := pow_le_one₀ (add_nonneg hr hε) hrε
  have hfact : ((Nat.factorial 8 : ℕ) : ℝ) = 40320 := by norm_num [Nat.factorial]
  have hbound : (1000000 : ℝ) * ((r + ε) ^ (2 * 8) / (2 ^ 8 * (Nat.factorial 8 : ℕ))) ≤ 1 / 10 := by
    rw [hfact]
    have : (r + ε) ^ (2 * 8) / (2 ^ 8 * 40320) ≤ 1 / (2 ^ 8 * 40320) := by
      gcongr
    calc (1000000 : ℝ) * ((r + ε) ^ (2 * 8) / (2 ^ 8 * 40320))
        ≤ 1000000 * (1 / (2 ^ 8 * 40320)) := by gcongr
      _ ≤ 1 / 10 := by norm_num
  calc ((1000000 : ℕ) : ℝ≥0∞) * ENNReal.ofReal ((r + ε) ^ (2 * 8) / (2 ^ 8 * (Nat.factorial 8 : ℕ)))
      = ENNReal.ofReal (1000000 * ((r + ε) ^ (2 * 8) / (2 ^ 8 * (Nat.factorial 8 : ℕ)))) := by
        rw [ENNReal.ofReal_mul (by norm_num)]
        congr 1
        norm_num
    _ ≤ ENNReal.ofReal (1 / 10) := ENNReal.ofReal_le_ofReal hbound

end Gaussian

end ManifoldHypothesis

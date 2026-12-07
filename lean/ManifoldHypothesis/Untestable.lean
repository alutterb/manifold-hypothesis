module

public import ManifoldHypothesis.Unbounded
public import ManifoldHypothesis.Testing

/-!
# No test of the exact reading when nothing is bounded

The exact reading with no bound says: the distribution sits on some smooth curve. It is true of
some distributions and false of others (`not_onSet_iUnion_image`). This file shows that no sample,
however large, helps to tell which.

**No test can refute it.** A test rejects on a set `R` of samples.

1. `exists_empirical_iid_ge`: draw a list of `m` points from `ν`, then draw `n` points from the
   list. For some list, every event `R` has at least `((m + 1 - n) / m) ^ n` times the chance it
   has for `n` direct draws from `ν`. The reason is that `n` draws from a long list rarely pick
   the same entry twice, and when they do not, they are `n` direct draws.
   `exists_empirical_iid_real_ge` says the same with the factor `1 - n ^ 2 / m`.
2. `reject_le_of_empirical`: so a test that rejects with probability at most `α` whenever the
   data come from a finite list rejects with probability at most `α` on any data at all.
3. `no_refutation_exact`: a finite list of points lies on a smooth curve
   (`exists_graphCurve_through_finite`). So a test that rejects with probability at most `α`
   whenever the distribution sits on a smooth curve rejects every distribution with probability
   at most `α`.

**No test can confirm it.**

4. `no_confirmation_exact`: if a test accepts some distribution with probability at least
   `1 - α`, then for every `α' > α` it accepts, with probability at least `1 - α'`, a distribution
   that sits on no set of volume zero, and so on no manifold of lower dimension.
-/

@[expose] public section

open Set MeasureTheory
open scoped ENNReal NNReal

namespace ManifoldHypothesis

/-! ### Drawing from a finite list -/

section Empirical

variable {X : Type*} [MeasurableSpace X]

/-- The distribution of an entry picked uniformly at random from a list `Y` of `m` points. Each
entry has chance `1 / m`. -/
noncomputable def empirical {m : ℕ} (Y : Fin m → X) : Measure X :=
  ((m : ℝ≥0∞)⁻¹ • (Measure.count : Measure (Fin m))).map Y

/-- Picking uniformly from `m` indices is a probability distribution. -/
theorem uniform_isProbabilityMeasure {m : ℕ} (hm : 0 < m) :
    IsProbabilityMeasure ((m : ℝ≥0∞)⁻¹ • (Measure.count : Measure (Fin m))) := by
  refine ⟨?_⟩
  have hm0 : (m : ℝ≥0∞) ≠ 0 := by exact_mod_cast hm.ne'
  rw [smul_apply, Measure.count_univ, smul_eq_mul]
  simp [ENNReal.inv_mul_cancel hm0]

theorem empirical_isProbabilityMeasure {m : ℕ} (hm : 0 < m) (Y : Fin m → X) :
    IsProbabilityMeasure (empirical Y) := by
  have := uniform_isProbabilityMeasure hm
  unfold empirical
  infer_instance

/-- The distribution of a pick from a list sits on the set of its entries. -/
theorem onSet_empirical [MeasurableSingletonClass X] {m : ℕ} (Y : Fin m → X) :
    OnSet (empirical Y) (range Y) := by
  have hmeas : MeasurableSet (range Y)ᶜ := (finite_range Y).measurableSet.compl
  rw [OnSet, empirical, Measure.map_apply (measurable_of_finite Y) hmeas]
  have : Y ⁻¹' (range Y)ᶜ = ∅ := by
    ext j; simp
  rw [this, measure_empty]

/-- Reading `n` entries of a list of `m` independent draws at `n` different places gives `n`
independent draws. -/
theorem iid_map_comp_of_injective (ν : Measure X) [IsProbabilityMeasure ν] {n m : ℕ}
    {f : Fin n → Fin m} (hf : Function.Injective f) :
    (iid ν m).map (fun Y : Fin m → X => Y ∘ f) = iid ν n := by
  have hmeas : Measurable fun Y : Fin m → X => Y ∘ f :=
    Measurable.of_eval fun i => measurable_pi_apply (f i)
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
  have hpre : (fun Y : Fin m → X => Y ∘ f) ⁻¹' (Set.pi univ s) =
      Set.pi univ (Function.extend f s fun _ => univ) := by
    ext Y
    simp only [mem_preimage, mem_univ_pi, Function.comp_apply]
    constructor
    · intro H j
      by_cases hj : ∃ i, f i = j
      · obtain ⟨i, rfl⟩ := hj
        rw [hf.extend_apply]
        exact H i
      · rw [Function.extend_apply' _ _ _ hj]
        trivial
    · intro H i
      have := H (f i)
      rwa [hf.extend_apply] at this
  rw [hpre, Measure.pi_pi]
  classical
  have hsub : ∏ j, ν (Function.extend f s (fun _ => univ) j) =
      ∏ j ∈ Finset.univ.image f, ν (Function.extend f s (fun _ => univ) j) := by
    refine (Finset.prod_subset (Finset.subset_univ _) fun j _ hj => ?_).symm
    have hj' : ¬ ∃ i, f i = j := by
      rintro ⟨i, rfl⟩
      exact hj (Finset.mem_image_of_mem f (Finset.mem_univ i))
    rw [Function.extend_apply' _ _ _ hj', measure_univ]
  rw [hsub, Finset.prod_image fun i _ j _ h => hf h]
  exact Finset.prod_congr rfl fun i _ => by rw [hf.extend_apply]

/-- The chance of each way of picking `n` indices out of `m`. -/
theorem iid_uniform_singleton {n m : ℕ} (hm : 0 < m) (f : Fin n → Fin m) :
    iid ((m : ℝ≥0∞)⁻¹ • (Measure.count : Measure (Fin m))) n {f} = (m : ℝ≥0∞)⁻¹ ^ n := by
  have := uniform_isProbabilityMeasure hm
  rw [iid, Measure.pi_singleton]
  simp

/-- **Draws from a long list look like direct draws.** Let `ν` be a probability distribution and
`R` an event about `n` points. There is a list `Y` of `m` points such that `n` independent picks
from `Y` land in `R` with chance at least `((m + 1 - n) / m) ^ n` times the chance that `n`
independent draws from `ν` do. -/
theorem exists_empirical_iid_ge (ν : Measure X) [IsProbabilityMeasure ν] {n m : ℕ} (hm : 0 < m)
    {R : Set (Fin n → X)} (hR : MeasurableSet R) :
    ∃ Y : Fin m → X,
      ((m + 1 - n : ℕ) : ℝ≥0∞) ^ n * (m : ℝ≥0∞)⁻¹ ^ n * iid ν n R ≤ iid (empirical Y) n R := by
  classical
  set c : ℝ≥0∞ := (m : ℝ≥0∞)⁻¹ ^ n with hc
  set unif : Measure (Fin m) := (m : ℝ≥0∞)⁻¹ • (Measure.count : Measure (Fin m)) with hunif
  have hunifP : IsProbabilityMeasure unif := uniform_isProbabilityMeasure hm
  have hctop : c ≠ ∞ := ENNReal.pow_ne_top (ENNReal.inv_ne_top.2 (by exact_mod_cast hm.ne'))
  -- the chance for a fixed list, written as a sum over the ways of picking
  have hcomp : ∀ f : Fin n → Fin m, Measurable fun Y : Fin m → X => Y ∘ f := fun f =>
    Measurable.of_eval fun i => measurable_pi_apply (f i)
  have hformula : ∀ Y : Fin m → X,
      iid (empirical Y) n R = ∑ f : Fin n → Fin m, c * (R.indicator 1 (Y ∘ f) : ℝ≥0∞) := by
    intro Y
    have hY : Measurable Y := measurable_of_finite Y
    have hpi : iid (empirical Y) n = (iid unif n).map fun f : Fin n → Fin m => Y ∘ f := by
      have := Measure.pi_map_pi (μ := fun _ : Fin n => unif) (f := fun _ : Fin n => Y)
        fun _ => hY.aemeasurable
      exact this.symm
    rw [hpi, Measure.map_apply (measurable_of_finite _) hR,
      ← lintegral_indicator_one (MeasurableSet.of_discrete), lintegral_fintype]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [iid_uniform_singleton hm, mul_comm]
    rfl
  -- its average over lists drawn from `ν`
  have hterm : ∀ f : Fin n → Fin m,
      ∫⁻ Y, c * (R.indicator 1 (Y ∘ f) : ℝ≥0∞) ∂(iid ν m) =
        c * iid ν m ((fun Y : Fin m → X => Y ∘ f) ⁻¹' R) := by
    intro f
    have hset : MeasurableSet ((fun Y : Fin m → X => Y ∘ f) ⁻¹' R) := hcomp f hR
    have hind : (fun Y : Fin m → X => (R.indicator 1 (Y ∘ f) : ℝ≥0∞)) =
        ((fun Y : Fin m → X => Y ∘ f) ⁻¹' R).indicator 1 := by
      ext Y
      simp [Set.indicator]
    rw [lintegral_const_mul' _ _ hctop, hind, lintegral_indicator_one hset]
  have hint : ∫⁻ Y, iid (empirical Y) n R ∂(iid ν m) =
      ∑ f : Fin n → Fin m, c * iid ν m ((fun Y : Fin m → X => Y ∘ f) ⁻¹' R) := by
    simp_rw [hformula]
    rw [lintegral_finsetSum]
    · exact Finset.sum_congr rfl fun f _ => hterm f
    · intro f _
      refine Measurable.const_mul ?_ c
      exact (measurable_one.indicator hR).comp (hcomp f)
  -- the ways that pick `n` different entries each contribute the chance under `ν`
  have hinj : ∀ f : Fin n → Fin m, Function.Injective f →
      iid ν m ((fun Y : Fin m → X => Y ∘ f) ⁻¹' R) = iid ν n R := by
    intro f hf
    rw [← Measure.map_apply (hcomp f) hR, iid_map_comp_of_injective ν hf]
  have hcount : (m + 1 - n) ^ n ≤
      (Finset.univ.filter fun f : Fin n → Fin m => Function.Injective f).card := by
    have h1 : (Finset.univ.filter fun f : Fin n → Fin m => Function.Injective f).card =
        Fintype.card (Fin n ↪ Fin m) := by
      rw [← Fintype.card_subtype]
      exact Fintype.card_congr (Equiv.subtypeInjectiveEquivEmbedding (Fin n) (Fin m))
    rw [h1, Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
    exact Nat.pow_sub_le_descFactorial m n
  have hlower : ((m + 1 - n : ℕ) : ℝ≥0∞) ^ n * c * iid ν n R ≤
      ∫⁻ Y, iid (empirical Y) n R ∂(iid ν m) := by
    rw [hint]
    calc ((m + 1 - n : ℕ) : ℝ≥0∞) ^ n * c * iid ν n R
        ≤ ((Finset.univ.filter fun f : Fin n → Fin m => Function.Injective f).card : ℝ≥0∞) *
            (c * iid ν n R) := by
          rw [mul_assoc]
          gcongr
          exact_mod_cast hcount
      _ = ∑ f ∈ Finset.univ.filter fun f : Fin n → Fin m => Function.Injective f,
            c * iid ν m ((fun Y : Fin m → X => Y ∘ f) ⁻¹' R) := by
          rw [Finset.sum_congr rfl fun f hf => by rw [hinj f (Finset.mem_filter.1 hf).2]]
          simp
      _ ≤ ∑ f : Fin n → Fin m, c * iid ν m ((fun Y : Fin m → X => Y ∘ f) ⁻¹' R) :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  -- some list does at least as well as the average
  have hfin : ∫⁻ Y, iid (empirical Y) n R ∂(iid ν m) ≠ ∞ := by
    rw [hint]
    exact ENNReal.sum_ne_top.2 fun f _ => ENNReal.mul_ne_top hctop (measure_ne_top _ _)
  obtain ⟨Y, hY⟩ := exists_lintegral_le hfin
  exact ⟨Y, hlower.trans hY⟩

/-- **The same in real numbers, with a simpler factor.** For a list of `m ≥ n` points, the
factor `((m + 1 - n) / m) ^ n` is at least `1 - n ^ 2 / m`. So for some list of `m` points, `n`
picks from it land in `R` with at least `1 - n ^ 2 / m` times the probability that `n` draws from
`ν` do. -/
theorem exists_empirical_iid_real_ge (ν : Measure X) [IsProbabilityMeasure ν] {n m : ℕ}
    (hm : 0 < m) (hnm : n ≤ m) {R : Set (Fin n → X)} (hR : MeasurableSet R) :
    ∃ Y : Fin m → X,
      (1 - (n : ℝ) ^ 2 / m) * (iid ν n).real R ≤ (iid (empirical Y) n).real R := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  obtain ⟨Y, hY⟩ := exists_empirical_iid_ge ν hm hR
  have := empirical_isProbabilityMeasure hm Y
  refine ⟨Y, ?_⟩
  have hreal : ((m + 1 - n : ℕ) : ℝ) ^ n * ((m : ℝ)⁻¹) ^ n * (iid ν n).real R ≤
      (iid (empirical Y) n).real R := by
    have h1 := ENNReal.toReal_mono (measure_ne_top _ _) hY
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_pow,
      ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_natCast] at h1
    exact h1
  -- `((m + 1 - n) / m) ^ n ≥ 1 - n ^ 2 / m`
  have hbern : 1 - (n : ℝ) ^ 2 / m ≤ ((m + 1 - n : ℕ) : ℝ) ^ n * ((m : ℝ)⁻¹) ^ n := by
    have hcast : ((m + 1 - n : ℕ) : ℝ) = (m : ℝ) + 1 - n := by
      rw [Nat.cast_sub (hnm.trans (Nat.le_succ m))]
      push_cast
      ring
    have hge : 1 - (n : ℝ) / m ≤ ((m + 1 - n : ℕ) : ℝ) * (m : ℝ)⁻¹ := by
      rw [hcast]
      field_simp
      linarith
    have hnm' : (n : ℝ) / m ≤ 1 := by
      rw [div_le_one hmR]
      exact_mod_cast hnm
    have h0 : 0 ≤ 1 - (n : ℝ) / m := by linarith
    calc 1 - (n : ℝ) ^ 2 / m = 1 + (n : ℝ) * (-((n : ℝ) / m)) := by ring
      _ ≤ (1 + -((n : ℝ) / m)) ^ n := one_add_mul_le_pow (by linarith) n
      _ = (1 - (n : ℝ) / m) ^ n := by ring_nf
      _ ≤ (((m + 1 - n : ℕ) : ℝ) * (m : ℝ)⁻¹) ^ n := pow_le_pow_left₀ h0 hge n
      _ = ((m + 1 - n : ℕ) : ℝ) ^ n * ((m : ℝ)⁻¹) ^ n := mul_pow _ _ _
  exact (mul_le_mul_of_nonneg_right hbern measureReal_nonneg).trans hreal

/-- **No power against anything.** Let `R` be the set of samples on which a test rejects. If the
test rejects with probability at most `α` whenever the data are picks from a finite list, then it
rejects with probability at most `α` whatever the distribution of the data. -/
theorem reject_le_of_empirical {n : ℕ} {R : Set (Fin n → X)} (hR : MeasurableSet R) {α : ℝ}
    (h : ∀ (m : ℕ) (Y : Fin m → X), 0 < m → (iid (empirical Y) n).real R ≤ α)
    (ν : Measure X) [IsProbabilityMeasure ν] : (iid ν n).real R ≤ α := by
  set p : ℝ := (iid ν n).real R with hp
  have hp1 : p ≤ 1 := measureReal_le_one
  by_contra hlt
  have hlt' : α < p := not_le.1 hlt
  -- a list long enough that picking an entry twice is rarer than the gap
  obtain ⟨k, hk⟩ := exists_nat_gt ((n : ℝ) ^ 2 / (p - α))
  set m : ℕ := max k (n + 1) with hm
  have hmpos : 0 < m := lt_of_lt_of_le (Nat.succ_pos n) (le_max_right _ _)
  have hmn : n ≤ m := (Nat.le_succ n).trans (le_max_right _ _)
  have hmR : (0 : ℝ) < m := by exact_mod_cast hmpos
  have hkm : ((n : ℝ) ^ 2 / (p - α)) < m :=
    hk.trans_le (by exact_mod_cast le_max_left k (n + 1))
  obtain ⟨Y, hY⟩ := exists_empirical_iid_real_ge ν hmpos hmn hR
  have hgap : 0 < p - α := by linarith
  have hsmall : (n : ℝ) ^ 2 / m < p - α := by
    rw [div_lt_iff₀ hmR]
    rw [div_lt_iff₀ hgap] at hkm
    linarith
  have hchain : (1 - (n : ℝ) ^ 2 / m) * p ≤ α := hY.trans (h m Y hmpos)
  have hn2 : 0 ≤ (n : ℝ) ^ 2 / m := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hp1 hn2]

end Empirical

/-! ### The exact reading with nothing bounded -/

section Exact

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **No test can refute the exact reading when nothing is bounded.** Let `R` be the set of
samples of size `n` on which a test rejects. Suppose the test rejects with probability at most `α`
whenever the distribution sits on a smooth curve. Then it rejects with probability at most `α`
for every distribution, at every sample size. -/
theorem no_refutation_exact [Nontrivial E] {n : ℕ} {R : Set (Fin n → E)} (hR : MeasurableSet R)
    {α : ℝ}
    (h : ∀ μ : Measure E, IsProbabilityMeasure μ →
      (∃ γ : ℝ → E, IsGraphCurve γ ∧ OnSet μ (range γ)) → (iid μ n).real R ≤ α)
    (ν : Measure E) [IsProbabilityMeasure ν] : (iid ν n).real R ≤ α := by
  refine reject_le_of_empirical hR (fun m Y hm => ?_) ν
  obtain ⟨γ, hγ, hsub⟩ := exists_graphCurve_through_finite (finite_range Y)
  refine h (empirical Y) (empirical_isProbabilityMeasure hm Y) ⟨γ, hγ, ?_⟩
  exact measure_mono_null (compl_subset_compl.2 hsub) (onSet_empirical Y)

omit [BorelSpace E] in
/-- **No test can confirm the exact reading.** Let `A` be the set of samples of size `n` on which
a test accepts, and suppose it accepts some distribution `μ` with probability at least `1 - α`.
Then for every `α' > α` there is a distribution `ν` that sits on no set of volume zero, and that
the test accepts with probability at least `1 - α'`. A set that is locally of lower dimension has
volume zero (`measure_eq_zero_of_locallyLowerDim`), so `ν` sits on no such set. -/
theorem no_confirmation_exact (vol : Measure E) [vol.IsAddHaarMeasure] (μ : Measure E)
    [IsProbabilityMeasure μ] (n : ℕ) (A : Set (Fin n → E)) {α α' : ℝ} (hα : α < α')
    (hμA : 1 - α ≤ (iid μ n).real A) :
    ∃ ν : Measure E, IsProbabilityMeasure ν ∧ (∀ M : Set E, vol M = 0 → ¬ OnSet ν M) ∧
      1 - α' ≤ (iid ν n).real A := by
  set t : ℝ := α' - α with ht
  have ht0 : 0 < t := by linarith
  set η : ℝ := min 1 (t / (n + 1)) with hη
  have hn1 : (0 : ℝ) < n + 1 := by positivity
  have hη0 : 0 < η := lt_min one_pos (div_pos ht0 hn1)
  have hη1 : η ≤ 1 := min_le_left _ _
  have hηt : η ≤ t / (n + 1) := min_le_right _ _
  have hρ := uniformBall_isProbabilityMeasure vol (R := 1) one_pos
  have hν := mix_isProbabilityMeasure hη0.le hη1 μ (uniformBall vol 1)
  refine ⟨mix η μ (uniformBall vol 1), hν, fun M hM hon => ?_, ?_⟩
  · -- the uniform part has no mass on `M`, so it has all its mass off `M`
    have hρM : uniformBall vol 1 M = 0 :=
      nonpos_iff_eq_zero.1 ((uniformBall_le vol 1 M).trans (by simp [hM]))
    have hρc : (1 : ℝ≥0∞) ≤ uniformBall vol 1 Mᶜ := by
      calc (1 : ℝ≥0∞) = uniformBall vol 1 univ := measure_univ.symm
        _ ≤ uniformBall vol 1 M + uniformBall vol 1 Mᶜ := measure_univ_le_add_compl _
        _ = uniformBall vol 1 Mᶜ := by rw [hρM, zero_add]
    have hpos : 0 < mix η μ (uniformBall vol 1) Mᶜ :=
      lt_of_lt_of_le (by simpa using hη0)
        ((mul_le_mul_right hρc (ENNReal.ofReal η)).trans (le_mix' η μ _ Mᶜ))
    exact hpos.ne' hon
  · have hge := iid_real_ge hη1 (le_mix η μ (uniformBall vol 1)) n A
    set p : ℝ := (iid μ n).real A with hp
    have hp0 : 0 ≤ p := measureReal_nonneg
    have hp1 : p ≤ 1 := measureReal_le_one
    have hbern : 1 + (n : ℝ) * (-η) ≤ (1 + -η) ^ n := one_add_mul_le_pow (by linarith) n
    have hnη : (n : ℝ) * η ≤ t * (n / (n + 1)) := by
      calc (n : ℝ) * η ≤ n * (t / (n + 1)) := by gcongr
        _ = t * (n / (n + 1)) := by ring
    have hfrac : (n : ℝ) / (n + 1) ≤ 1 := by
      rw [div_le_one hn1]
      linarith
    have h1 : (1 - (n : ℝ) * η) * p ≤ (1 - η) ^ n * p := by
      refine mul_le_mul_of_nonneg_right ?_ hp0
      calc 1 - (n : ℝ) * η = 1 + (n : ℝ) * (-η) := by ring
        _ ≤ (1 + -η) ^ n := hbern
        _ = (1 - η) ^ n := by ring_nf
    have hnη0 : 0 ≤ (n : ℝ) * η := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hfrac ht0.le, mul_le_mul_of_nonneg_left hp1 hnη0]

end Exact

end ManifoldHypothesis

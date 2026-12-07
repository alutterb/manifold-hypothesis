module

public import ManifoldHypothesis.Testing

/-!
# Testing the bounded hypothesis when some of the mass may stray

The covering test of `Testing.lean` accepts a sample only when `N` balls cover all of it. It is
the right test for the reading with no stray mass. When a fraction `δ` of the mass may lie far
from the set, a fraction of the sample will too, and that test rejects
(`exists_hypothesis_coverAccept_le`).

**A test that allows for it.** The tolerant covering test accepts a sample when `N` closed balls
of radius `r + ε` cover all of it but at most `k` points (`tolerantAccept`).

1. `pi_count_ge_le`: Hoeffding's inequality for the number of independent draws that land in a
   set. This is the one tool the covering test did not need.
2. `tolerant_test_accepts`: if the hypothesis holds with stray mass `δ` and `k ≥ n * δ`, the test
   rejects with probability at most `exp (-2 * (k - n * δ) ^ 2 / n)`.
3. `tolerant_test_rejects`: if every set covered by `N` balls of radius `r` leaves mass at least
   `η` farther than `r + 2 * ε` away, and `k ≤ (n - N) * η`, the test accepts with probability at
   most `n ^ N * exp (-2 * ((n - N) * η - k) ^ 2 / (n - N))`.
4. `tolerant_test_accepts_of_sample_size` and `tolerant_test_rejects_of_sample_size`: both errors
   are at most `β` once `2 * a ^ 2 * n ≥ N * log n + log (1 / β)`, where `a` is the room left
   between `δ`, the fraction `k / n` and `η`.

**What no test can do.**

5. `no_confirmation_stray`: a test that accepts every distribution satisfying the hypothesis with
   stray mass `δ`, and rejects every distribution that leaves mass `δ + g` away from every member
   of the class, needs `n ≥ (1 - δ - 2 * g) / (2 * g) * log ((1 - α) / β)` samples. The bound
   grows without limit as `g` goes to zero, so no test confirms the hypothesis exactly, whatever
   stray mass is allowed. `SecondMoment.lean` has a bound that grows faster, like `1 / g ^ 2`.
-/

@[expose] public section

open Set Metric MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace ManifoldHypothesis

/-! ### Counting the draws that land in a set -/

section Count

variable {X : Type*} [MeasurableSpace X]

/-- **Hoeffding's inequality for a count.** Let `B` be a set of mass `p`. Draw one point for each
of `m` indices, independently. The chance that `m * p + t` or more of the points land in `B` is at
most `exp (-2 * t ^ 2 / m)`. -/
theorem pi_count_ge_le {ι : Type*} [Fintype ι] (μ : Measure X) [IsProbabilityMeasure μ]
    {B : Set X} (hB : MeasurableSet B) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi fun _ : ι => μ).real
      {z | (Fintype.card ι : ℝ) * μ.real B + t ≤ (({i | z i ∈ B} : Set ι).ncard : ℝ)} ≤
      Real.exp (-2 * t ^ 2 / Fintype.card ι) := by
  classical
  let f : X → ℝ := B.indicator fun _ => 1
  have hf : Measurable f := measurable_const.indicator hB
  have hfI : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1 := by
    intro x
    by_cases hx : x ∈ B <;> simp [f, hx]
  have hint : ∫ x, f x ∂μ = μ.real B := by
    simp [f, integral_indicator_const _ hB]
  -- A centred indicator is sub-Gaussian with parameter 1/4 (Hoeffding's lemma).
  have hsub : HasSubgaussianMGF (fun x => f x - μ.real B) ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2) μ := by
    have h := hasSubgaussianMGF_of_mem_Icc (μ := μ) hf.aemeasurable (ae_of_all _ hfI)
    simpa [hint] using h
  have hsub' : ∀ i : ι, HasSubgaussianMGF (fun z : ι → X => f (z i) - μ.real B)
      ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2) (Measure.pi fun _ : ι => μ) := by
    intro i
    have hmap : (Measure.pi fun _ : ι => μ).map (Function.eval i) = μ :=
      (measurePreserving_eval (fun _ : ι => μ) i).map_eq
    exact HasSubgaussianMGF.of_map (μ := Measure.pi fun _ : ι => μ)
      (Y := Function.eval i) (measurable_pi_apply i).aemeasurable (by rwa [hmap])
  have hindep : iIndepFun (fun (i : ι) (z : ι → X) => f (z i) - μ.real B)
      (Measure.pi fun _ : ι => μ) :=
    iIndepFun_pi (X := fun (_ : ι) (x : X) => f x - μ.real B)
      fun _ => (hf.sub_const _).aemeasurable
  have hH := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hindep
    (c := fun _ => (‖(1 : ℝ) - 0‖₊ / 2) ^ 2) (s := Finset.univ) (fun i _ => hsub' i) ht
  have hset : {z : ι → X | (Fintype.card ι : ℝ) * μ.real B + t ≤
      (({i | z i ∈ B} : Set ι).ncard : ℝ)} = {z | t ≤ ∑ i, (f (z i) - μ.real B)} := by
    ext z
    have hsum : ∑ i, f (z i) = (({i | z i ∈ B} : Set ι).ncard : ℝ) := by
      rw [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred]
      simp [f, Set.indicator_apply]
    have hsum' : ∑ i, (f (z i) - μ.real B) =
        (({i | z i ∈ B} : Set ι).ncard : ℝ) - Fintype.card ι * μ.real B := by
      rw [Finset.sum_sub_distrib, hsum]
      simp
    change _ ≤ _ ↔ _ ≤ _
    rw [hsum']
    constructor <;> intro h <;> linarith
  rw [hset]
  refine hH.trans (le_of_eq ?_)
  congr 1
  simp
  ring

end Count

/-! ### The tolerant covering test -/

section Tolerant

variable {X : Type*} [PseudoMetricSpace X]

/-- The tolerant covering test: accept a sample of `n` points when `N` closed balls of radius `ρ`
cover all of it but at most `k` points. -/
def tolerantAccept (N : ℕ) (ρ : ℝ) (k n : ℕ) : Set (Fin n → X) :=
  {x | ∃ c : Fin N → X, ({i | x i ∉ ⋃ j, closedBall (c j) ρ} : Set (Fin n)).ncard ≤ k}

/-- With no point allowed to stray, it is the covering test. -/
theorem tolerantAccept_zero (N : ℕ) (ρ : ℝ) (n : ℕ) :
    tolerantAccept (X := X) N ρ 0 n = coverAccept N ρ n := by
  ext x
  simp only [tolerantAccept, coverAccept, CoveredBy, mem_ofPred_eq, Nat.le_zero,
    Set.ncard_eq_zero (Set.toFinite _)]
  refine exists_congr fun c => ?_
  rw [Set.eq_empty_iff_forall_notMem, range_subset_iff]
  simp

/-- If `N` balls of radius `ρ` cover all but `k` points of a nonempty sample, then `N` balls of
radius `2 * ρ` centred at sample points do so too. Move each ball's centre to a sample point
inside that ball. -/
theorem exists_sample_centres_tolerant {N n k : ℕ} (hn : 0 < n) {ρ : ℝ} {x : Fin n → X}
    (h : x ∈ tolerantAccept N ρ k n) :
    ∃ s : Fin N → Fin n,
      ({i | x i ∉ ⋃ j, closedBall (x (s j)) (2 * ρ)} : Set (Fin n)).ncard ≤ k := by
  obtain ⟨c, hc⟩ := h
  -- For each ball, a sample point inside it if there is one.
  have hsel : ∀ j, ∃ i₀ : Fin n, (∃ i, dist (x i) (c j) ≤ ρ) → dist (x i₀) (c j) ≤ ρ := by
    intro j
    by_cases hex : ∃ i, dist (x i) (c j) ≤ ρ
    · obtain ⟨i₀, hi₀⟩ := hex
      exact ⟨i₀, fun _ => hi₀⟩
    · exact ⟨⟨0, hn⟩, fun h => absurd h hex⟩
  choose s hs using hsel
  refine ⟨s, (Set.ncard_le_ncard ?_ (Set.toFinite _)).trans hc⟩
  intro i hi hmem
  apply hi
  obtain ⟨j, hj⟩ := mem_iUnion.1 hmem
  rw [mem_closedBall] at hj
  refine mem_iUnion.2 ⟨j, mem_closedBall.2 ?_⟩
  have h2 := hs j ⟨i, hj⟩
  calc dist (x i) (x (s j)) ≤ dist (x i) (c j) + dist (c j) (x (s j)) := dist_triangle _ _ _
    _ ≤ ρ + ρ := by
        gcongr
        rw [dist_comm]; exact h2
    _ = 2 * ρ := by ring

/-- The exponent of the Hoeffding bound only improves when there are more draws than counted on
and the count needed is larger than counted on. -/
theorem exp_neg_sq_div_le {m m₀ η k t : ℝ} (hm₀ : 0 < m₀) (hm : m₀ ≤ m) (hη : 0 ≤ η)
    (hk0 : 0 ≤ k) (hk : k ≤ m₀ * η) (ht : m * η - k ≤ t) :
    Real.exp (-2 * t ^ 2 / m) ≤ Real.exp (-2 * (m₀ * η - k) ^ 2 / m₀) := by
  have hmpos : 0 < m := hm₀.trans_le hm
  have ha : 0 ≤ m₀ * η - k := by linarith
  have hd : 0 ≤ m - m₀ := by linarith
  have hb : m₀ * η - k ≤ m * η - k := by nlinarith
  have h1 : (m₀ * η - k) ^ 2 * m ≤ (m * η - k) ^ 2 * m₀ := by
    have hid : (m * η - k) ^ 2 * m₀ - (m₀ * η - k) ^ 2 * m =
        (m - m₀) * (m₀ * η - k) * (m₀ * η + k) + m₀ * ((m - m₀) * η) ^ 2 := by ring
    have h2 : 0 ≤ (m - m₀) * (m₀ * η - k) * (m₀ * η + k) :=
      mul_nonneg (mul_nonneg hd ha) (by nlinarith)
    have h3 : 0 ≤ m₀ * ((m - m₀) * η) ^ 2 := mul_nonneg hm₀.le (sq_nonneg _)
    linarith
  have h4 : (m * η - k) ^ 2 ≤ t ^ 2 := by nlinarith
  have h5 : (m₀ * η - k) ^ 2 / m₀ ≤ t ^ 2 / m := by
    rw [div_le_div_iff₀ hm₀ hmpos]
    nlinarith
  refine Real.exp_le_exp.2 ?_
  have h6 : -2 * t ^ 2 / m = -2 * (t ^ 2 / m) := by ring
  have h7 : -2 * (m₀ * η - k) ^ 2 / m₀ = -2 * ((m₀ * η - k) ^ 2 / m₀) := by ring
  rw [h6, h7]
  linarith

variable [MeasurableSpace X] [OpensMeasurableSpace X] [SecondCountableTopology X]

/-- Fix the positions `s` of the centres in the sample. If every `N` balls of radius `ρ` hold mass
at most `1 - η`, the chance that all draws but at most `k` are within `ρ` of a draw at one of
those positions is at most `exp (-2 * ((n - N) * η - k) ^ 2 / (n - N))`.

The draws at the chosen positions fix `N` balls. Each of the at least `n - N` other draws is
independent of them and lands outside those balls with probability at least `η`, so by Hoeffding's
inequality it is unlikely that only `k` of them do. -/
theorem iid_tolerant_selected_le (μ : Measure X) [IsProbabilityMeasure μ] {N n k : ℕ}
    (hNn : N < n) {ρ η : ℝ} (hη : 0 ≤ η)
    (h : ∀ c : Fin N → X, μ.real (⋃ j, closedBall (c j) ρ) ≤ 1 - η)
    (hk : (k : ℝ) ≤ ((n : ℝ) - N) * η) (s : Fin N → Fin n) :
    iid μ n {x | ({i | x i ∉ ⋃ j, closedBall (x (s j)) ρ} : Set (Fin n)).ncard ≤ k} ≤
      ENNReal.ofReal (Real.exp (-2 * (((n : ℝ) - N) * η - k) ^ 2 / ((n : ℝ) - N))) := by
  classical
  let p : Fin n → Prop := fun i => ∃ j, s j = i
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n => X) p
  -- In split coordinates: the draw at an unchosen position `i` is near a draw at a chosen one.
  let G : {i // ¬ p i} → Set ((∀ _ : {i // p i}, X) × (∀ _ : {i // ¬ p i}, X)) :=
    fun i => {yz | ∃ j, dist (yz.2 i) (yz.1 ⟨s j, j, rfl⟩) ≤ ρ}
  have hG : ∀ i, MeasurableSet (G i) := by
    intro i
    have hGeq : G i = ⋃ j : Fin N, {yz | dist (yz.2 i) (yz.1 ⟨s j, j, rfl⟩) ≤ ρ} := by
      ext yz; simp [G]
    rw [hGeq]
    exact MeasurableSet.iUnion fun j => measurableSet_le
      (((measurable_pi_apply i).comp measurable_snd).dist
        ((measurable_pi_apply _).comp measurable_fst)) measurable_const
  -- All unchosen positions outside some set `S` of at most `k` positions are near a chosen draw.
  let T : Set ((∀ _ : {i // p i}, X) × (∀ _ : {i // ¬ p i}, X)) :=
    ⋃ S : {S : Finset {i // ¬ p i} // S.card ≤ k}, ⋂ i, ⋂ (_ : i ∉ S.1), G i
  have hT : MeasurableSet T :=
    MeasurableSet.iUnion fun S => MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => hG i
  have hsub : {x : Fin n → X | ({i | x i ∉ ⋃ j, closedBall (x (s j)) ρ} : Set (Fin n)).ncard ≤ k}
      ⊆ e ⁻¹' T := by
    intro x hx
    let S : Finset {i // ¬ p i} :=
      Finset.univ.filter fun i => x i ∉ ⋃ j, closedBall (x (s j)) ρ
    have hScard : S.card ≤ k := by
      refine le_trans ?_ hx
      rw [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred]
      refine Finset.card_le_card_of_injOn (fun i => (i : Fin n)) ?_ Subtype.val_injective.injOn
      intro i hi
      simpa [S] using hi
    refine mem_iUnion.2 ⟨⟨S, hScard⟩, mem_iInter.2 fun i => mem_iInter.2 fun hi => ?_⟩
    have hmem : x i ∈ ⋃ j, closedBall (x (s j)) ρ := by
      by_contra hcon
      exact hi (Finset.mem_filter.2 ⟨Finset.mem_univ _, hcon⟩)
    obtain ⟨j, hj⟩ := mem_iUnion.1 hmem
    exact ⟨j, mem_closedBall.1 hj⟩
  have hmp := measurePreserving_piEquivPiSubtypeProd (fun _ : Fin n => μ) p
  -- the number of unchosen positions is at least `n - N`
  have hcard : (n : ℝ) - N ≤ (Fintype.card {i // ¬ p i} : ℝ) := by
    have h1 : Fintype.card {i // p i} ≤ N := by
      have h3 : Fintype.card {i // p i} ≤ Fintype.card (Fin N) :=
        Fintype.card_le_of_surjective (fun j : Fin N => (⟨s j, j, rfl⟩ : {i // p i}))
          (fun ⟨i, j, hj⟩ => ⟨j, Subtype.ext hj⟩)
      simpa using h3
    have h2 := Fintype.card_subtype_compl p
    simp only [Fintype.card_fin] at h2
    have h4 : n ≤ Fintype.card {i // ¬ p i} + N := by omega
    have h5 : (n : ℝ) ≤ (Fintype.card {i // ¬ p i} : ℝ) + N := by exact_mod_cast h4
    linarith
  have hnN : (0 : ℝ) < (n : ℝ) - N := by
    have : (N : ℝ) < n := by exact_mod_cast hNn
    linarith
  calc iid μ n {x | ({i | x i ∉ ⋃ j, closedBall (x (s j)) ρ} : Set (Fin n)).ncard ≤ k}
      ≤ iid μ n (e ⁻¹' T) := measure_mono hsub
    _ = ((Measure.pi fun _ : {i // p i} => μ).prod (Measure.pi fun _ : {i // ¬ p i} => μ)) T :=
        hmp.measure_preimage_equiv T
    _ ≤ ∫⁻ y, (Measure.pi fun _ : {i // ¬ p i} => μ) (Prod.mk y ⁻¹' T)
          ∂(Measure.pi fun _ : {i // p i} => μ) := Measure.prod_apply_le hT
    _ ≤ ∫⁻ _y, ENNReal.ofReal (Real.exp (-2 * (((n : ℝ) - N) * η - k) ^ 2 / ((n : ℝ) - N)))
          ∂(Measure.pi fun _ : {i // p i} => μ) := by
        refine lintegral_mono fun y => ?_
        set U : Set X := ⋃ j, closedBall (y ⟨s j, j, rfl⟩) ρ with hU
        have hUmeas : MeasurableSet U :=
          (isClosed_iUnion_of_finite fun j => isClosed_closedBall).measurableSet
        set m : ℝ := (Fintype.card {i // ¬ p i} : ℝ) with hm
        set t : ℝ := m - k - m * μ.real U with ht
        have hpU : μ.real U ≤ 1 - η := h _
        have hmpos : 0 < m := hnN.trans_le hcard
        have htge : m * η - k ≤ t := by
          rw [ht]
          nlinarith
        have ht0 : 0 ≤ t := by
          have : ((n : ℝ) - N) * η ≤ m * η := mul_le_mul_of_nonneg_right hcard hη
          linarith
        have hslice : Prod.mk y ⁻¹' T ⊆
            {z | m * μ.real U + t ≤ (({i | z i ∈ U} : Set {i // ¬ p i}).ncard : ℝ)} := by
          intro z hz
          obtain ⟨S, hS⟩ := mem_iUnion.1 hz
          have hin : ∀ i, i ∉ S.1 → z i ∈ U := by
            intro i hi
            obtain ⟨j, hj⟩ := mem_iInter.1 (mem_iInter.1 hS i) hi
            exact mem_iUnion.2 ⟨j, mem_closedBall.2 hj⟩
          have hle : (S.1)ᶜ.card ≤ ({i | z i ∈ U} : Set {i // ¬ p i}).ncard := by
            rw [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred]
            refine Finset.card_le_card fun i hi => ?_
            simpa using hin i (Finset.mem_compl.1 hi)
          have hcompl : ((S.1)ᶜ.card : ℝ) = m - S.1.card := by
            rw [Finset.card_compl, Nat.cast_sub (Finset.card_le_univ _)]
          have hSk : (S.1.card : ℝ) ≤ k := by exact_mod_cast S.2
          have hle' : ((S.1)ᶜ.card : ℝ) ≤ (({i | z i ∈ U} : Set {i // ¬ p i}).ncard : ℝ) := by
            exact_mod_cast hle
          change m * μ.real U + t ≤ _
          rw [ht]
          linarith
        have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        calc (Measure.pi fun _ : {i // ¬ p i} => μ) (Prod.mk y ⁻¹' T)
            ≤ (Measure.pi fun _ : {i // ¬ p i} => μ)
                {z | m * μ.real U + t ≤ (({i | z i ∈ U} : Set {i // ¬ p i}).ncard : ℝ)} :=
              measure_mono hslice
          _ = ENNReal.ofReal ((Measure.pi fun _ : {i // ¬ p i} => μ).real
                {z | m * μ.real U + t ≤ (({i | z i ∈ U} : Set {i // ¬ p i}).ncard : ℝ)}) :=
              (ofReal_measureReal).symm
          _ ≤ ENNReal.ofReal (Real.exp (-2 * t ^ 2 / m)) :=
              ENNReal.ofReal_le_ofReal (pi_count_ge_le μ hUmeas ht0)
          _ ≤ ENNReal.ofReal (Real.exp (-2 * (((n : ℝ) - N) * η - k) ^ 2 / ((n : ℝ) - N))) :=
              ENNReal.ofReal_le_ofReal (exp_neg_sq_div_le hnN hcard hη hk0 hk htge)
    _ = ENNReal.ofReal (Real.exp (-2 * (((n : ℝ) - N) * η - k) ^ 2 / ((n : ℝ) - N))) := by simp

/-- **The tolerant test rejects a spread-out distribution.** If every `N` balls of radius `2 * ρ`
hold mass at most `1 - η`, the chance that `N` balls of radius `ρ` cover all but `k` of `n` draws
is at most `n ^ N * exp (-2 * ((n - N) * η - k) ^ 2 / (n - N))`.

There are `n ^ N` ways to choose the positions of the centres, and `iid_tolerant_selected_le`
bounds each. -/
theorem iid_tolerantAccept_le (μ : Measure X) [IsProbabilityMeasure μ] {N n k : ℕ} (hNn : N < n)
    {ρ η : ℝ} (hη : 0 ≤ η) (h : ∀ c : Fin N → X, μ.real (⋃ j, closedBall (c j) (2 * ρ)) ≤ 1 - η)
    (hk : (k : ℝ) ≤ ((n : ℝ) - N) * η) :
    iid μ n (tolerantAccept N ρ k n) ≤ (n : ℝ≥0∞) ^ N *
      ENNReal.ofReal (Real.exp (-2 * (((n : ℝ) - N) * η - k) ^ 2 / ((n : ℝ) - N))) := by
  have hn : 0 < n := (Nat.zero_le N).trans_lt hNn
  have hsub : tolerantAccept N ρ k n ⊆ ⋃ s : Fin N → Fin n,
      {x : Fin n → X | ({i | x i ∉ ⋃ j, closedBall (x (s j)) (2 * ρ)} : Set (Fin n)).ncard ≤ k} := by
    intro x hx
    obtain ⟨s, hs⟩ := exists_sample_centres_tolerant hn hx
    exact mem_iUnion.2 ⟨s, hs⟩
  calc iid μ n (tolerantAccept N ρ k n)
      ≤ iid μ n (⋃ s : Fin N → Fin n, {x : Fin n → X |
          ({i | x i ∉ ⋃ j, closedBall (x (s j)) (2 * ρ)} : Set (Fin n)).ncard ≤ k}) :=
        measure_mono hsub
    _ ≤ ∑ s : Fin N → Fin n, iid μ n {x : Fin n → X |
          ({i | x i ∉ ⋃ j, closedBall (x (s j)) (2 * ρ)} : Set (Fin n)).ncard ≤ k} :=
        measure_iUnion_fintype_le _ _
    _ ≤ ∑ _s : Fin N → Fin n,
          ENNReal.ofReal (Real.exp (-2 * (((n : ℝ) - N) * η - k) ^ 2 / ((n : ℝ) - N))) :=
        Finset.sum_le_sum fun s _ => iid_tolerant_selected_le μ hNn hη h hk s
    _ = (n : ℝ≥0∞) ^ N *
          ENNReal.ofReal (Real.exp (-2 * (((n : ℝ) - N) * η - k) ^ 2 / ((n : ℝ) - N))) := by simp

omit [SecondCountableTopology X] in
/-- **The tolerant test accepts when all but `δ` of the mass is in `N` balls.** If `N` balls of
radius `ρ` hold all but `δ` of the mass and `k ≥ n * δ`, the chance that they miss more than `k`
of `n` draws is at most `exp (-2 * (k - n * δ) ^ 2 / n)`. -/
theorem iid_tolerantAccept_compl_le (μ : Measure X) [IsProbabilityMeasure μ] {N n k : ℕ}
    {ρ δ : ℝ} (c : Fin N → X) (hc : μ.real (⋃ j, closedBall (c j) ρ)ᶜ ≤ δ)
    (hk : (n : ℝ) * δ ≤ k) :
    (iid μ n).real (tolerantAccept N ρ k n)ᶜ ≤ Real.exp (-2 * ((k : ℝ) - n * δ) ^ 2 / n) := by
  set B : Set X := (⋃ j, closedBall (c j) ρ)ᶜ with hB
  have hBmeas : MeasurableSet B :=
    (isClosed_iUnion_of_finite fun j => isClosed_closedBall).measurableSet.compl
  set t : ℝ := (k : ℝ) - n * μ.real B with ht
  have hnonneg : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have htge : (k : ℝ) - n * δ ≤ t := by
    rw [ht]
    nlinarith
  have ht0 : 0 ≤ t := by linarith
  have hsub : (tolerantAccept N ρ k n)ᶜ ⊆
      {x : Fin n → X | (n : ℝ) * μ.real B + t ≤ (({i | x i ∈ B} : Set (Fin n)).ncard : ℝ)} := by
    intro x hx
    have h1 : ¬ ({i | x i ∉ ⋃ j, closedBall (c j) ρ} : Set (Fin n)).ncard ≤ k :=
      fun hle => hx ⟨c, hle⟩
    have h2 : k ≤ ({i | x i ∈ B} : Set (Fin n)).ncard := (not_le.1 h1).le
    have h3 : (k : ℝ) ≤ (({i | x i ∈ B} : Set (Fin n)).ncard : ℝ) := by exact_mod_cast h2
    change (n : ℝ) * μ.real B + t ≤ _
    rw [ht]
    linarith
  have h4 := pi_count_ge_le (ι := Fin n) μ hBmeas ht0
  rw [Fintype.card_fin] at h4
  refine (measureReal_mono hsub).trans (h4.trans (Real.exp_le_exp.2 ?_))
  have h5 : ((k : ℝ) - n * δ) ^ 2 ≤ t ^ 2 := by nlinarith
  have h6 : -2 * t ^ 2 ≤ -2 * ((k : ℝ) - n * δ) ^ 2 := by linarith
  exact div_le_div_of_nonneg_right h6 hnonneg

end Tolerant

/-! ### The test for the hypothesis with stray mass -/

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **The tolerant test accepts a distribution that satisfies the hypothesis with stray mass.**
Suppose some set covered by `N` balls of radius `r` has all but `δ` of the mass of `μ` within `ε`
of it. If the test lets `k ≥ n * δ` sample points stray, it rejects a sample of `n` draws with
probability at most `exp (-2 * (k - n * δ) ^ 2 / n)`. -/
theorem tolerant_test_accepts {μ : Measure E} [IsProbabilityMeasure μ] {N n k : ℕ} {r ε δ : ℝ}
    (hr : 0 ≤ r) (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (h : Hypothesis (coveredSets N r) μ ε δ)
    (hk : (n : ℝ) * δ ≤ k) :
    (iid μ n).real (tolerantAccept N (r + ε) k n)ᶜ ≤
      Real.exp (-2 * ((k : ℝ) - n * δ) ^ 2 / n) := by
  obtain ⟨c, hc⟩ := (hypothesis_coveredSets_iff hr hε).1 h
  exact iid_tolerantAccept_compl_le μ c (ENNReal.toReal_le_of_le_ofReal hδ hc) hk

/-- **How many samples keep the tolerant test from rejecting.** If the room `a` between the
stray mass `δ` and the fraction `k / n` satisfies `2 * a ^ 2 * n ≥ log (1 / β)`, the test rejects
a distribution that satisfies the hypothesis with stray mass `δ` with probability at most `β`. -/
theorem tolerant_test_accepts_of_sample_size {μ : Measure E} [IsProbabilityMeasure μ]
    {N n k : ℕ} (hn : 0 < n) {r ε δ a β : ℝ} (hr : 0 ≤ r) (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (ha : 0 ≤ a) (hβ : 0 < β) (h : Hypothesis (coveredSets N r) μ ε δ)
    (hk : (n : ℝ) * (δ + a) ≤ k) (hsize : Real.log (1 / β) ≤ 2 * a ^ 2 * n) :
    (iid μ n).real (tolerantAccept N (r + ε) k n)ᶜ ≤ β := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hna : 0 ≤ (n : ℝ) * a := mul_nonneg hn0.le ha
  have hgap : (n : ℝ) * a ≤ (k : ℝ) - n * δ := by linarith
  refine (tolerant_test_accepts hr hε hδ h (by linarith)).trans ?_
  have h1 : ((n : ℝ) * a) ^ 2 ≤ ((k : ℝ) - n * δ) ^ 2 := by nlinarith
  have h2 : -2 * ((k : ℝ) - n * δ) ^ 2 / n ≤ -(2 * a ^ 2 * n) := by
    rw [div_le_iff₀ hn0]
    nlinarith
  calc Real.exp (-2 * ((k : ℝ) - n * δ) ^ 2 / n) ≤ Real.exp (-(2 * a ^ 2 * n)) :=
        Real.exp_le_exp.2 h2
    _ ≤ Real.exp (-Real.log (1 / β)) := Real.exp_le_exp.2 (neg_le_neg hsize)
    _ = β := by rw [one_div, Real.log_inv, neg_neg, Real.exp_log hβ]

/-- If `μ` fails by a margin `η` at distance `r + 2 * ε`, any `N` balls of radius `2 * (r + ε)`
hold mass at most `1 - η`. -/
theorem FarFromAll.measureReal_iUnion_closedBall_le {μ : Measure E} [IsProbabilityMeasure μ]
    {N : ℕ} {r ε η : ℝ} (hr : 0 ≤ r) (hε : 0 ≤ ε) (h : FarFromAll μ N r (r + 2 * ε) η)
    (c : Fin N → E) : μ.real (⋃ j, closedBall (c j) (2 * (r + ε))) ≤ 1 - η := by
  set M : Set E := ⋃ j, closedBall (c j) r with hMdef
  have hfar : ENNReal.ofReal η ≤ μ (cthickening (r + 2 * ε) M)ᶜ := h M ⟨c, subset_rfl⟩
  have hsub : (⋃ j, closedBall (c j) (2 * (r + ε))) ⊆ cthickening (r + 2 * ε) M := by
    refine iUnion_subset fun j => ?_
    have heq : 2 * (r + ε) = (r + 2 * ε) + r := by ring
    rw [heq, ← cthickening_closedBall (by positivity) hr]
    exact cthickening_subset_of_subset _ (subset_iUnion (fun j => closedBall (c j) r) j)
  have hmeas : MeasurableSet (cthickening (r + 2 * ε) M) := isClosed_cthickening.measurableSet
  have h1 : η ≤ μ.real (cthickening (r + 2 * ε) M)ᶜ :=
    (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).1 hfar
  have h2 : μ.real (cthickening (r + 2 * ε) M)ᶜ = 1 - μ.real (cthickening (r + 2 * ε) M) := by
    rw [measureReal_compl hmeas]
    simp
  have h3 : μ.real (⋃ j, closedBall (c j) (2 * (r + ε))) ≤ μ.real (cthickening (r + 2 * ε) M) :=
    measureReal_mono hsub
  linarith

variable [SecondCountableTopology E]

/-- **The tolerant test rejects a distribution that fails by a margin.** Suppose every set covered
by `N` balls of radius `r` leaves mass at least `η` farther than `r + 2 * ε` from it
(`FarFromAll`). If the test lets `k ≤ (n - N) * η` sample points stray, it accepts a sample of
`n > N` draws with probability at most `n ^ N * exp (-2 * ((n - N) * η - k) ^ 2 / (n - N))`. -/
theorem tolerant_test_rejects {μ : Measure E} [IsProbabilityMeasure μ] {N n k : ℕ} (hNn : N < n)
    {r ε η : ℝ} (hr : 0 ≤ r) (hε : 0 ≤ ε) (hη : 0 ≤ η) (h : FarFromAll μ N r (r + 2 * ε) η)
    (hk : (k : ℝ) ≤ ((n : ℝ) - N) * η) :
    (iid μ n).real (tolerantAccept N (r + ε) k n) ≤
      (n : ℝ) ^ N * Real.exp (-2 * (((n : ℝ) - N) * η - k) ^ 2 / ((n : ℝ) - N)) := by
  have h1 := iid_tolerantAccept_le μ hNn hη
    (fun c => FarFromAll.measureReal_iUnion_closedBall_le hr hε h c) hk
  have h2 : (n : ℝ≥0∞) ^ N *
      ENNReal.ofReal (Real.exp (-2 * (((n : ℝ) - N) * η - k) ^ 2 / ((n : ℝ) - N))) =
      ENNReal.ofReal
        ((n : ℝ) ^ N * Real.exp (-2 * (((n : ℝ) - N) * η - k) ^ 2 / ((n : ℝ) - N))) := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (Nat.cast_nonneg n),
      ENNReal.ofReal_natCast]
  rw [h2] at h1
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) h1

/-- **How many samples the tolerant test needs to reject.** If the room `a` between the fraction
`k / n` and the margin `η` satisfies `2 * a ^ 2 * n ≥ N * log n + log (1 / β)`, the test accepts a
distribution that fails by the margin `η` with probability at most `β`. The dimension of the
surrounding space does not appear. -/
theorem tolerant_test_rejects_of_sample_size {μ : Measure E} [IsProbabilityMeasure μ]
    {N n k : ℕ} (hNn : N < n) {r ε η a β : ℝ} (hr : 0 ≤ r) (hε : 0 ≤ ε) (hη : 0 ≤ η)
    (ha : 0 ≤ a) (hβ : 0 < β) (h : FarFromAll μ N r (r + 2 * ε) η)
    (hk : (k : ℝ) + n * a ≤ ((n : ℝ) - N) * η)
    (hsize : N * Real.log n + Real.log (1 / β) ≤ 2 * a ^ 2 * n) :
    (iid μ n).real (tolerantAccept N (r + ε) k n) ≤ β := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_le N).trans_lt hNn
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hnN : (0 : ℝ) < (n : ℝ) - N := by
    have : (N : ℝ) < n := by exact_mod_cast hNn
    linarith
  have hna : 0 ≤ (n : ℝ) * a := mul_nonneg hn0.le ha
  have hgap : (n : ℝ) * a ≤ ((n : ℝ) - N) * η - k := by linarith
  refine (tolerant_test_rejects hNn hr hε hη h (by linarith)).trans ?_
  have h1 : ((n : ℝ) * a) ^ 2 ≤ (((n : ℝ) - N) * η - k) ^ 2 := by nlinarith
  have h2 : a ^ 2 * n * ((n : ℝ) - N) ≤ ((n : ℝ) * a) ^ 2 := by
    have : ((n : ℝ) * a) ^ 2 - a ^ 2 * n * ((n : ℝ) - N) = a ^ 2 * n * N := by ring
    nlinarith [mul_nonneg (mul_nonneg (sq_nonneg a) hn0.le) hN0]
  have h3 : -2 * (((n : ℝ) - N) * η - k) ^ 2 / ((n : ℝ) - N) ≤ -(2 * a ^ 2 * n) := by
    rw [div_le_iff₀ hnN]
    nlinarith
  have h4 : (n : ℝ) ^ N = Real.exp (N * Real.log n) := by
    rw [Real.exp_nat_mul, Real.exp_log hn0]
  calc (n : ℝ) ^ N * Real.exp (-2 * (((n : ℝ) - N) * η - k) ^ 2 / ((n : ℝ) - N))
      ≤ (n : ℝ) ^ N * Real.exp (-(2 * a ^ 2 * n)) := by
        gcongr
    _ = Real.exp (N * Real.log n - 2 * a ^ 2 * n) := by
        rw [h4, ← Real.exp_add]
        ring_nf
    _ ≤ Real.exp (-Real.log (1 / β)) := Real.exp_le_exp.2 (by linarith)
    _ = β := by rw [one_div, Real.log_inv, neg_neg, Real.exp_log hβ]

end Normed

/-! ### The covering test under stray mass -/

section CoveringStray

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E] [MeasurableSpace E] [BorelSpace E]

/-- **With stray mass allowed, the covering test is the wrong test.** For every stray mass `δ`
there is a distribution that satisfies the hypothesis with stray mass `δ` and that the covering
test accepts with probability at most `n ^ N * (1 - δ / 2) ^ (n - N)`, which goes to zero as the
sample grows when `δ > 0`. The distribution puts mass `1 - δ` on one point and spreads the rest
over a large ball. -/
theorem exists_hypothesis_coverAccept_le (vol : Measure E) [vol.IsAddHaarMeasure] {N : ℕ}
    (hN : 0 < N) {r ε δ : ℝ} (hr : 0 ≤ r) (hε : 0 ≤ ε) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    ∃ μ : Measure E, IsProbabilityMeasure μ ∧ Hypothesis (coveredSets N r) μ ε δ ∧
      ∀ n : ℕ, 0 < n → iid μ n (coverAccept N (r + ε) n) ≤
        (n : ℝ≥0∞) ^ N * (1 - ENNReal.ofReal (δ / 2)) ^ (n - N) := by
  obtain ⟨ν, hν, hfar, hdom⟩ := exists_alternative vol (Measure.dirac (0 : E)) N hr
    (by positivity : (0 : ℝ) ≤ r + 2 * ε) hδ0 hδ1
  refine ⟨ν, hν, ⟨{0}, ?_, ?_⟩, fun n hn => covering_test_rejects hn hr hε hfar⟩
  · -- one point is covered by `N` balls
    have h := coveredBy_of_card_le ({0} : Finset E) hr (N := N)
      (by rw [Finset.card_singleton]; exact hN)
    rw [Finset.coe_singleton] at h
    exact h
  · -- all but `δ` of the mass is at that point
    have h0 : ENNReal.ofReal (1 - δ) ≤ ν {0} := by simpa using hdom {0}
    have h1 : ν ({0} : Set E)ᶜ ≤ ENNReal.ofReal δ := by
      rw [prob_compl_eq_one_sub (measurableSet_singleton 0)]
      calc 1 - ν {0} ≤ 1 - ENNReal.ofReal (1 - δ) := tsub_le_tsub_left h0 1
        _ = ENNReal.ofReal δ := by
            rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by linarith)]
            congr 1
            ring
    exact (measure_mono (compl_subset_compl.2 (self_subset_cthickening _))).trans h1

end CoveringStray

/-! ### What no test can do when some mass may stray -/

section NoConfirmation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E] [MeasurableSpace E] [BorelSpace E]

/-- **A distribution that the whole class misses.** Let every member of `𝓜` be covered by `N`
balls of radius `r`. For any `g > 0` there is a distribution, uniform on a large enough ball,
that leaves at least `1 - g` of its mass farther than `ε₁` from each member of `𝓜`. -/
theorem exists_spread (vol : Measure E) [vol.IsAddHaarMeasure] {𝓜 : Set (Set E)} (N : ℕ)
    {r ε₁ g : ℝ} (h𝓜 : 𝓜 ⊆ coveredSets N r) (hne : ∃ M ∈ 𝓜, M.Nonempty) (hr : 0 ≤ r)
    (hε₁ : 0 ≤ ε₁) (hg : 0 < g) (hg1 : g ≤ 1) :
    ∃ ρ : Measure E, IsProbabilityMeasure ρ ∧
      ∀ M ∈ 𝓜, ENNReal.ofReal (1 - g) ≤ ρ (cthickening ε₁ M)ᶜ := by
  obtain ⟨M₀, hM₀, x₀, hx₀⟩ := hne
  have hρ : 0 ≤ r + ε₁ := add_nonneg hr hε₁
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  -- A ball so large that `N` balls of radius `r + ε₁` hold at most `g` of its uniform mass.
  set R : ℝ := N * (r + ε₁) / g + 1 with hR
  have hRpos : 0 < R := by positivity
  have := uniformBall_isProbabilityMeasure vol hRpos
  have hD : 0 < Module.finrank ℝ E := Module.finrank_pos
  have hratio0 : 0 ≤ (r + ε₁) / R := div_nonneg hρ hRpos.le
  have hNR : N * (r + ε₁) ≤ g * R := by
    have h1 : g * R = N * (r + ε₁) + g := by
      rw [hR]
      field_simp
    linarith
  have hratio1 : (r + ε₁) / R ≤ 1 := by
    rw [div_le_one hRpos]
    rcases Nat.eq_zero_or_pos N with h0 | hpos
    · -- with no balls the class has only the empty set, which has no point
      exfalso
      obtain ⟨c, hc⟩ := h𝓜 hM₀
      subst h0
      simpa using hc hx₀
    · have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hpos
      have h2 : r + ε₁ ≤ N * (r + ε₁) / g := by
        rw [le_div_iff₀ hg]
        nlinarith
      rw [hR]
      linarith
  have hNb : (N : ℝ≥0∞) * ENNReal.ofReal (((r + ε₁) / R) ^ Module.finrank ℝ E) ≤
      ENNReal.ofReal g := by
    have hreal : (N : ℝ) * ((r + ε₁) / R) ^ Module.finrank ℝ E ≤ g := by
      have hpow : ((r + ε₁) / R) ^ Module.finrank ℝ E ≤ (r + ε₁) / R := by
        calc ((r + ε₁) / R) ^ Module.finrank ℝ E ≤ ((r + ε₁) / R) ^ 1 :=
              pow_le_pow_of_le_one hratio0 hratio1 hD
          _ = (r + ε₁) / R := pow_one _
      calc (N : ℝ) * ((r + ε₁) / R) ^ Module.finrank ℝ E ≤ N * ((r + ε₁) / R) := by gcongr
        _ = (N * (r + ε₁)) / R := by ring
        _ ≤ g := by rwa [div_le_iff₀ hRpos]
    calc (N : ℝ≥0∞) * ENNReal.ofReal (((r + ε₁) / R) ^ Module.finrank ℝ E)
        = ENNReal.ofReal (N * ((r + ε₁) / R) ^ Module.finrank ℝ E) := by
          rw [ENNReal.ofReal_mul (Nat.cast_nonneg N), ENNReal.ofReal_natCast]
      _ ≤ ENNReal.ofReal g := ENNReal.ofReal_le_ofReal hreal
  refine ⟨uniformBall vol R, inferInstance, fun M hM => ?_⟩
  have h1 : uniformBall vol R (cthickening ε₁ M) ≤ ENNReal.ofReal g :=
    (measure_cthickening_le_of_ball_le (h𝓜 hM) hr hε₁
      fun x => uniformBall_closedBall_le vol hRpos hρ x).trans hNb
  have hmeas : MeasurableSet (cthickening ε₁ M) := isClosed_cthickening.measurableSet
  rw [prob_compl_eq_one_sub hmeas, ENNReal.ofReal_sub _ hg.le, ENNReal.ofReal_one]
  exact tsub_le_tsub_left h1 1

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E] in
/-- **The bound of `no_confirmation_stray`, with the data confined to a region.** Let `K` be a
measurable set, the region the data are promised to lie in. Let `ρ` be a distribution on `K` that
leaves at least `1 - g` of its mass farther than `ε₁` from every member of the class `𝓜`, and let
`x₀` be a point of `K` that lies on a member of `𝓜`. Suppose a test on `n`-samples, with
acceptance set `A`,

* accepts with probability at least `1 - α` every distribution on `K` that satisfies the
  hypothesis for `𝓜` at distance `ε₀` with stray mass `δ`, and
* accepts with probability at most `β` every distribution on `K` that leaves mass at least
  `δ + g` farther than `ε₁` from every member of `𝓜`.

Then `n ≥ (1 - δ - 2 * g) / (2 * g) * log ((1 - α) / β)`.

The proof takes a distribution `μ₀` on the edge of the hypothesis: the point `x₀` with mass
`1 - δ`, and mass `δ` spread as `ρ` is. Moving a further `2 * g` of the mass from the point to
`ρ` gives a distribution `ν` that fails by the margin `δ + g`, and a sample tells `ν` from `μ₀`
only if it contains one of the moved draws (`sample_size_ge`). Both sit on `K`. -/
theorem no_confirmation_stray_on {𝓜 : Set (Set E)} {K : Set E} (hK : MeasurableSet K)
    {ρ : Measure E} [IsProbabilityMeasure ρ] (hρK : OnSet ρ K) {ε₀ ε₁ δ g α β : ℝ}
    (hρfar : ∀ M ∈ 𝓜, ENNReal.ofReal (1 - g) ≤ ρ (cthickening ε₁ M)ᶜ)
    {M₀ : Set E} (hM₀ : M₀ ∈ 𝓜) {x₀ : E} (hx₀ : x₀ ∈ M₀) (hx₀K : x₀ ∈ K)
    (hδ : 0 ≤ δ) (hg : 0 < g) (hδg : δ + 2 * g < 1) (hα : α < 1) (hβ : 0 < β) {n : ℕ}
    (A : Set (Fin n → E))
    (hacc : ∀ μ : Measure E, IsProbabilityMeasure μ → OnSet μ K → Hypothesis 𝓜 μ ε₀ δ →
      1 - α ≤ (iid μ n).real A)
    (hrej : ∀ ν : Measure E, IsProbabilityMeasure ν → OnSet ν K →
      (∀ M ∈ 𝓜, ENNReal.ofReal (δ + g) ≤ ν (cthickening ε₁ M)ᶜ) → (iid ν n).real A ≤ β) :
    (1 - δ - 2 * g) / (2 * g) * Real.log ((1 - α) / β) ≤ n := by
  have hδ1 : 0 < 1 - δ := by linarith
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
  -- move a further share `t` of the mass to the spread part
  set t : ℝ := 2 * g / (1 - δ) with ht
  have ht0 : 0 < t := by positivity
  have ht1 : t < 1 := by
    rw [ht, div_lt_one hδ1]
    linarith
  have htδ : t * (1 - δ) = 2 * g := by
    rw [ht, div_mul_cancel₀ _ hδ1.ne']
  set ν : Measure E := mix t μ₀ ρ with hν
  have hνprob : IsProbabilityMeasure ν := mix_isProbabilityMeasure ht0.le ht1.le _ _
  have hνK : OnSet ν K := hμ₀K.mix hρK t
  have hfar : ∀ M ∈ 𝓜, ENNReal.ofReal (δ + g) ≤ ν (cthickening ε₁ M)ᶜ := by
    intro M hM
    have h1 := hρfar M hM
    have h2 : ENNReal.ofReal δ * ENNReal.ofReal (1 - g) ≤ μ₀ (cthickening ε₁ M)ᶜ :=
      (mul_le_mul_right h1 _).trans (le_mix' δ _ ρ _)
    have h3 : ENNReal.ofReal (1 - t) * (ENNReal.ofReal δ * ENNReal.ofReal (1 - g)) +
        ENNReal.ofReal t * ENNReal.ofReal (1 - g) ≤ ν (cthickening ε₁ M)ᶜ := by
      simp only [hν, mix, add_apply, smul_apply, smul_eq_mul]
      gcongr
    refine le_trans ?_ h3
    rw [← ENNReal.ofReal_mul hδ, ← ENNReal.ofReal_mul (by linarith),
      ← ENNReal.ofReal_mul ht0.le,
      ← ENNReal.ofReal_add (mul_nonneg (by linarith) (mul_nonneg hδ (by linarith)))
        (mul_nonneg ht0.le (by linarith))]
    refine ENNReal.ofReal_le_ofReal ?_
    have h4 : (1 - t) * (δ * (1 - g)) + t * (1 - g) = (δ + t * (1 - δ)) * (1 - g) := by ring
    rw [h4, htδ]
    nlinarith
  have h5 := sample_size_ge ht0 ht1 hα hβ (le_mix t μ₀ ρ) A (hacc μ₀ hμ₀prob hμ₀K hnull)
    (hrej ν hνprob hνK hfar)
  have h6 : (1 - t) / t = (1 - δ - 2 * g) / (2 * g) := by
    rw [ht]
    field_simp
  rwa [h6] at h5

/-- **No test confirms the hypothesis exactly, whatever stray mass is allowed.** Let `𝓜` be a
class of sets, each covered by `N` balls of radius `r`, with a nonempty member. Suppose a test on
`n`-samples, with acceptance set `A`,

* accepts with probability at least `1 - α` every distribution that satisfies the hypothesis for
  `𝓜` at distance `ε₀` with stray mass `δ`, and
* accepts with probability at most `β` every distribution that leaves mass at least `δ + g`
  farther than `ε₁` from every member of `𝓜`.

Then `n ≥ (1 - δ - 2 * g) / (2 * g) * log ((1 - α) / β)`. As the extra margin `g` goes to zero the
bound grows without limit.

The proof takes a distribution `μ₀` on the edge of the hypothesis: a point of a member of `𝓜`
with mass `1 - δ`, and mass `δ` spread over a ball so large that the members of `𝓜` catch almost
none of it (`exists_spread`). Moving a further `2 * g` of the mass from the point to the large ball gives a
distribution `ν` that fails by the margin `δ + g`, and a sample tells `ν` from `μ₀` only if it
contains one of the moved draws (`sample_size_ge`). This is `no_confirmation_stray_on` with the
whole space for the region. -/
theorem no_confirmation_stray (vol : Measure E) [vol.IsAddHaarMeasure] {𝓜 : Set (Set E)} (N : ℕ)
    {r ε₀ ε₁ δ g α β : ℝ} (h𝓜 : 𝓜 ⊆ coveredSets N r) (hne : ∃ M ∈ 𝓜, M.Nonempty)
    (hr : 0 ≤ r) (hε₁ : 0 ≤ ε₁) (hδ : 0 ≤ δ) (hg : 0 < g) (hδg : δ + 2 * g < 1) (hα : α < 1)
    (hβ : 0 < β) {n : ℕ} (A : Set (Fin n → E))
    (hacc : ∀ μ : Measure E, IsProbabilityMeasure μ → Hypothesis 𝓜 μ ε₀ δ →
      1 - α ≤ (iid μ n).real A)
    (hrej : ∀ ν : Measure E, IsProbabilityMeasure ν →
      (∀ M ∈ 𝓜, ENNReal.ofReal (δ + g) ≤ ν (cthickening ε₁ M)ᶜ) → (iid ν n).real A ≤ β) :
    (1 - δ - 2 * g) / (2 * g) * Real.log ((1 - α) / β) ≤ n := by
  obtain ⟨ρ, hρprob, hρfar⟩ := exists_spread vol N h𝓜 hne hr hε₁ hg (by linarith)
  obtain ⟨M₀, hM₀, x₀, hx₀⟩ := hne
  exact no_confirmation_stray_on MeasurableSet.univ (by simp [OnSet]) hρfar hM₀ hx₀ (mem_univ x₀)
    hδ hg hδg hα hβ A (fun μ hμ _ h => hacc μ hμ h) (fun ν hν _ h => hrej ν hν h)

/-- `no_confirmation_stray` for the class of sets covered by `N ≥ 1` balls of radius `r`. -/
theorem no_confirmation_stray_covered (vol : Measure E) [vol.IsAddHaarMeasure] {N : ℕ}
    (hN : 0 < N) {r ε₀ ε₁ δ g α β : ℝ} (hr : 0 ≤ r) (hε₁ : 0 ≤ ε₁) (hδ : 0 ≤ δ) (hg : 0 < g)
    (hδg : δ + 2 * g < 1) (hα : α < 1) (hβ : 0 < β) {n : ℕ} (A : Set (Fin n → E))
    (hacc : ∀ μ : Measure E, IsProbabilityMeasure μ → Hypothesis (coveredSets N r) μ ε₀ δ →
      1 - α ≤ (iid μ n).real A)
    (hrej : ∀ ν : Measure E, IsProbabilityMeasure ν → FarFromAll ν N r ε₁ (δ + g) →
      (iid ν n).real A ≤ β) :
    (1 - δ - 2 * g) / (2 * g) * Real.log ((1 - α) / β) ≤ n := by
  refine no_confirmation_stray vol N subset_rfl ?_ hr hε₁ hδ hg hδg hα hβ A hacc hrej
  refine ⟨{0}, ⟨fun _ => 0, fun x hx => mem_iUnion.2 ⟨⟨0, hN⟩, ?_⟩⟩, singleton_nonempty 0⟩
  rw [mem_singleton_iff.1 hx]
  exact mem_closedBall_self hr

end NoConfirmation

end ManifoldHypothesis

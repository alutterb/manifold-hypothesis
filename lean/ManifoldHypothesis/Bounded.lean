module

public import ManifoldHypothesis.Defs

/-!
# A bounded class with a tolerance: the reading that data can contradict

The class here is `coveredSets N r`: every set that `N` closed balls of radius `r` cover.

1. `hypothesis_coveredSets_iff`: for this class the hypothesis says exactly that `N` balls of
   radius `r + ε` hold all but `δ` of the mass.
2. `card_le_of_coveredBy`: a sample can contradict it. Points that are within `ε` of one member
   of the class and more than `2 * (r + ε)` apart from one another number at most `N`.
   `card_sub_le_card_far` counts how many points of a spread-out sample every member must miss.
3. `coveredBy_of_card_le`: the bound has to be small next to the sample. A sample of at most `N`
   points always lies on a member of the class.
4. `measure_cthickening_le_of_ball_le`: a distribution can contradict it. If no ball of radius
   `r + ε` holds mass more than `b`, then at most `N * b` of the mass is within `ε` of any member.
   `not_hypothesis_of_ball_le` and `not_hypothesis_of_density` turn this into a failure of the
   hypothesis, the second for a distribution whose density is at most `c`.
-/

@[expose] public section

open Set Metric MeasureTheory
open scoped ENNReal

namespace ManifoldHypothesis

section Packing

variable {E : Type*} [PseudoMetricSpace E]

/-- **A sample can contradict a bounded class.** Let `M` be covered by `N` balls of radius `r`.
Let `P` be finitely many points, each within `ε` of `M`, any two of them more than `2 * (r + ε)`
apart. Then `P` has at most `N` points.

Each point of `P` lies in one of the `N` balls of radius `r + ε`, and two points in the same ball
are at most `2 * (r + ε)` apart, so no ball holds two of them. -/
theorem card_le_of_coveredBy {M : Set E} {N : ℕ} {r ε : ℝ} (hM : CoveredBy M N r) (hr : 0 ≤ r)
    (hε : 0 ≤ ε) (P : Finset E) (hP : ∀ p ∈ P, p ∈ cthickening ε M)
    (hsep : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → 2 * (r + ε) < dist p q) : P.card ≤ N := by
  obtain ⟨z, hz⟩ := hM.cthickening hr hε
  have h : ∀ p ∈ P, ∃ i, p ∈ closedBall (z i) (r + ε) := fun p hp => mem_iUnion.1 (hz (hP p hp))
  choose f hf using h
  have hinj : Function.Injective (fun p : P => f p.1 p.2) := by
    intro p q hpq
    by_contra hne
    have hne' : (p : E) ≠ q := fun h => hne (Subtype.ext h)
    have h1 := hsep p p.2 q q.2 hne'
    have h2 : dist (p : E) q ≤ (r + ε) + (r + ε) := by
      calc dist (p : E) q ≤ dist (p : E) (z (f p p.2)) + dist (z (f p p.2)) q :=
            dist_triangle _ _ _
        _ ≤ (r + ε) + (r + ε) := by
            gcongr
            · exact mem_closedBall.1 (hf p p.2)
            · have h3 := mem_closedBall.1 (hf q q.2)
              simp only at hpq
              rw [hpq, dist_comm]
              exact h3
    linarith
  simpa using Fintype.card_le_of_injective _ hinj

open Classical in
/-- **How many points every member must miss.** Let `P` be finitely many points, any two of them
more than `2 * (r + ε)` apart. Every set covered by `N` balls of radius `r` leaves at least
`P.card - N` of them farther than `ε` away. -/
theorem card_sub_le_card_far {M : Set E} {N : ℕ} {r ε : ℝ} (hM : CoveredBy M N r) (hr : 0 ≤ r)
    (hε : 0 ≤ ε) (P : Finset E)
    (hsep : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → 2 * (r + ε) < dist p q) :
    P.card - N ≤ (P.filter fun p => p ∉ cthickening ε M).card := by
  have hnear : (P.filter fun p => p ∈ cthickening ε M).card ≤ N := by
    refine card_le_of_coveredBy hM hr hε _ (fun p hp => (Finset.mem_filter.1 hp).2) ?_
    intro p hp q hq hpq
    exact hsep p (Finset.mem_filter.1 hp).1 q (Finset.mem_filter.1 hq).1 hpq
  have hsplit := Finset.card_filter_add_card_filter_not (s := P) (fun p => p ∈ cthickening ε M)
  omega

/-- With more than `N` points, pairwise more than `2 * (r + ε)` apart, no member of the class has
all of them within `ε`. -/
theorem exists_far_of_card_gt {M : Set E} {N : ℕ} {r ε : ℝ} (hM : CoveredBy M N r) (hr : 0 ≤ r)
    (hε : 0 ≤ ε) (P : Finset E)
    (hsep : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → 2 * (r + ε) < dist p q) (hcard : N < P.card) :
    ∃ p ∈ P, p ∉ cthickening ε M := by
  by_contra h
  have hall : ∀ p ∈ P, p ∈ cthickening ε M := fun p hp => by
    by_contra hp'
    exact h ⟨p, hp, hp'⟩
  exact absurd (card_le_of_coveredBy hM hr hε P hall hsep) (not_le.2 hcard)

/-- **The bound has to be small next to the sample.** A sample of at most `N` points is covered by
`N` balls of any radius, so it lies on a member of the class. -/
theorem coveredBy_of_card_le [Nonempty E] (P : Finset E) {N : ℕ} {r : ℝ} (hr : 0 ≤ r)
    (h : P.card ≤ N) : CoveredBy (P : Set E) N r := by
  obtain ⟨c, hc⟩ := coveredBy_finset P hr
  obtain ⟨x₀⟩ := ‹Nonempty E›
  refine ⟨fun i => if hi : (i : ℕ) < P.card then c ⟨i, hi⟩ else x₀, fun x hx => ?_⟩
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hc hx)
  refine mem_iUnion.2 ⟨⟨i, lt_of_lt_of_le i.2 h⟩, ?_⟩
  simpa using hi

end Packing

section Mass

variable {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E]

/-- **A distribution can contradict a bounded class.** Suppose no closed ball of radius `r + ε`
holds `μ`-mass more than `b`. Then for every set `M` covered by `N` balls of radius `r`, the
points within `ε` of `M` have mass at most `N * b`. -/
theorem measure_cthickening_le_of_ball_le {μ : Measure E} {M : Set E} {N : ℕ} {r ε : ℝ}
    {b : ℝ≥0∞} (hM : CoveredBy M N r) (hr : 0 ≤ r) (hε : 0 ≤ ε)
    (hb : ∀ x, μ (closedBall x (r + ε)) ≤ b) : μ (cthickening ε M) ≤ N * b := by
  obtain ⟨z, hz⟩ := hM.cthickening hr hε
  calc μ (cthickening ε M) ≤ μ (⋃ i, closedBall (z i) (r + ε)) := measure_mono hz
    _ ≤ ∑ i, μ (closedBall (z i) (r + ε)) := measure_iUnion_fintype_le μ _
    _ ≤ ∑ _i : Fin N, b := Finset.sum_le_sum fun i _ => hb (z i)
    _ = N * b := by simp

/-- If the mass within `ε` of every member of a class is at most `m`, and `m + δ < 1`, then the
hypothesis fails for that class at distance `ε` and stray mass `δ`. -/
theorem not_hypothesis_of_forall_le {𝓜 : Set (Set E)} {μ : Measure E} [IsProbabilityMeasure μ]
    {ε δ : ℝ} {m : ℝ≥0∞} (hm : ∀ M ∈ 𝓜, μ (cthickening ε M) ≤ m)
    (h : m + ENNReal.ofReal δ < 1) : ¬ Hypothesis 𝓜 μ ε δ := by
  rintro ⟨M, hM, hnear⟩
  have h1 : (1 : ℝ≥0∞) ≤ m + ENNReal.ofReal δ := by
    calc (1 : ℝ≥0∞) = μ univ := measure_univ.symm
      _ ≤ μ (cthickening ε M) + μ (cthickening ε M)ᶜ := measure_univ_le_add_compl _
      _ ≤ m + ENNReal.ofReal δ := add_le_add (hm M hM) hnear
  exact absurd h1 (not_le.2 h)

/-- **The hypothesis fails for a spread-out distribution.** If no closed ball of radius `r + ε`
holds mass more than `b`, and `N * b + δ < 1`, then the probability distribution `μ` does not
satisfy the hypothesis for the class of sets covered by `N` balls of radius `r`. -/
theorem not_hypothesis_of_ball_le {μ : Measure E} [IsProbabilityMeasure μ] {N : ℕ} {r ε δ : ℝ}
    {b : ℝ≥0∞} (hr : 0 ≤ r) (hε : 0 ≤ ε) (hb : ∀ x, μ (closedBall x (r + ε)) ≤ b)
    (h : N * b + ENNReal.ofReal δ < 1) : ¬ Hypothesis (coveredSets N r) μ ε δ :=
  not_hypothesis_of_forall_le
    (fun _ hM => measure_cthickening_le_of_ball_le hM hr hε hb) h

end Mass

section Density

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]

/-- A distribution whose density is at most `c` gives a ball of radius `ρ` mass at most `c` times
the volume of that ball. The hypothesis `μ ≤ c • vol` says that `μ` gives every set at most `c`
times its volume. -/
theorem measure_closedBall_le_of_density (vol : Measure E) [vol.IsAddHaarMeasure] {μ : Measure E}
    {c : ℝ≥0∞} (hμ : μ ≤ c • vol) (x : E) (ρ : ℝ) :
    μ (closedBall x ρ) ≤ c * vol (closedBall (0 : E) ρ) := by
  calc μ (closedBall x ρ) ≤ (c • vol) (closedBall x ρ) := hμ _
    _ = c * vol (closedBall (0 : E) ρ) := by
        rw [smul_apply, smul_eq_mul, Measure.addHaar_closedBall_center]

/-- **The mass a bounded density can put near a bounded set.** Let the density of `μ` be at most
`c`, and let `M` be covered by `N` balls of radius `r`. Then the points within `ε` of `M` have
mass at most `N * c * (volume of a ball of radius r + ε)`. -/
theorem measure_cthickening_le_of_density (vol : Measure E) [vol.IsAddHaarMeasure]
    {μ : Measure E} {c : ℝ≥0∞} (hμ : μ ≤ c • vol) {M : Set E} {N : ℕ} {r ε : ℝ}
    (hM : CoveredBy M N r) (hr : 0 ≤ r) (hε : 0 ≤ ε) :
    μ (cthickening ε M) ≤ N * (c * vol (closedBall (0 : E) (r + ε))) :=
  measure_cthickening_le_of_ball_le hM hr hε fun x =>
    measure_closedBall_le_of_density vol hμ x (r + ε)

/-- **The hypothesis fails for a bounded density.** Let `μ` be a probability distribution whose
density is at most `c`. If `N * c * (volume of a ball of radius r + ε) + δ < 1`, then `μ` does not
satisfy the hypothesis for the class of sets covered by `N` balls of radius `r`. -/
theorem not_hypothesis_of_density (vol : Measure E) [vol.IsAddHaarMeasure] {μ : Measure E}
    [IsProbabilityMeasure μ] {c : ℝ≥0∞} (hμ : μ ≤ c • vol) {N : ℕ} {r ε δ : ℝ} (hr : 0 ≤ r)
    (hε : 0 ≤ ε) (h : N * (c * vol (closedBall (0 : E) (r + ε))) + ENNReal.ofReal δ < 1) :
    ¬ Hypothesis (coveredSets N r) μ ε δ :=
  not_hypothesis_of_ball_le hr hε
    (fun x => measure_closedBall_le_of_density vol hμ x (r + ε)) h

end Density

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]

/-- **What the bounded hypothesis says.** For the class of sets covered by `N` balls of radius
`r`, the hypothesis at distance `ε` and stray mass `δ` holds exactly when some `N` closed balls of
radius `r + ε` hold all but `δ` of the mass. -/
theorem hypothesis_coveredSets_iff {μ : Measure E} {N : ℕ} {r ε δ : ℝ} (hr : 0 ≤ r)
    (hε : 0 ≤ ε) :
    Hypothesis (coveredSets N r) μ ε δ ↔
      ∃ c : Fin N → E, μ (⋃ j, closedBall (c j) (r + ε))ᶜ ≤ ENNReal.ofReal δ := by
  constructor
  · rintro ⟨M, hM, hnear⟩
    obtain ⟨c, hc⟩ := CoveredBy.cthickening hM hr hε
    exact ⟨c, (measure_mono (compl_subset_compl.2 hc)).trans hnear⟩
  · rintro ⟨c, hc⟩
    refine ⟨⋃ j, closedBall (c j) r, ⟨c, subset_rfl⟩, ?_⟩
    refine (measure_mono (compl_subset_compl.2 ?_)).trans hc
    refine iUnion_subset fun j => ?_
    rw [add_comm, ← cthickening_closedBall hε hr]
    exact cthickening_subset_of_subset ε (subset_iUnion (fun j => closedBall (c j) r) j)

variable [FiniteDimensional ℝ E] [BorelSpace E]

/-- The bound of `measure_cthickening_le_of_density` with the volume of the ball written out: a
ball of radius `ρ` in a space of dimension `D` has `ρ ^ D` times the volume of the unit ball. -/
theorem measure_cthickening_le_of_density' (vol : Measure E) [vol.IsAddHaarMeasure]
    {μ : Measure E} {c : ℝ≥0∞} (hμ : μ ≤ c • vol) {M : Set E} {N : ℕ} {r ε : ℝ}
    (hM : CoveredBy M N r) (hr : 0 ≤ r) (hε : 0 ≤ ε) :
    μ (cthickening ε M) ≤
      N * (c * (ENNReal.ofReal ((r + ε) ^ Module.finrank ℝ E) * vol (ball (0 : E) 1))) := by
  have h := measure_cthickening_le_of_density vol hμ hM hr hε
  rwa [Measure.addHaar_closedBall vol _ (add_nonneg hr hε)] at h

end Normed

/-! ### Failing with room to spare -/

section Far

variable {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E]

/-- `μ` fails the bounded hypothesis with room to spare: every set covered by `N` balls of radius
`r` leaves at least `η` of the mass of `μ` farther than `ε` away. -/
def FarFromAll (μ : Measure E) (N : ℕ) (r ε η : ℝ) : Prop :=
  ∀ M, CoveredBy M N r → ENNReal.ofReal η ≤ μ (cthickening ε M)ᶜ

/-- A distribution that fails the hypothesis when stray mass `η` is allowed leaves at least `η`
of its mass away from every member of the class. -/
theorem farFromAll_of_not_hypothesis {μ : Measure E} {N : ℕ} {r ε η : ℝ}
    (h : ¬ Hypothesis (coveredSets N r) μ ε η) : FarFromAll μ N r ε η := by
  intro M hM
  by_contra hlt
  exact h ⟨M, hM, (not_le.1 hlt).le⟩

/-- A distribution that leaves at least `η` of its mass away from every member of the class fails
the hypothesis for every smaller allowance `η' < η`. -/
theorem FarFromAll.not_hypothesis {μ : Measure E} {N : ℕ} {r ε η η' : ℝ}
    (h : FarFromAll μ N r ε η) (hη0 : 0 < η) (hη : η' < η) :
    ¬ Hypothesis (coveredSets N r) μ ε η' := by
  rintro ⟨M, hM, hnear⟩
  have h2 : ENNReal.ofReal η' < ENNReal.ofReal η := (ENNReal.ofReal_lt_ofReal_iff hη0).2 hη
  exact absurd ((h M hM).trans hnear) (not_le.2 h2)

end Far

end ManifoldHypothesis

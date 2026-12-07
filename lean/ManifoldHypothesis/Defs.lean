module

public import Mathlib

/-!
# The terms of the manifold hypothesis

"The data lie on or near a low-dimensional manifold" needs three meanings before it can be true or
false: what the data are, what "on or near" means, and which sets count as the manifold. This file
fixes them.

* The data are a measure `μ` on a space `E`, for instance a probability distribution on `ℝ^D`.
  A finite sample is a finite set of points of `E`.
* `OnSet μ M` is the exact reading: all the mass of `μ` sits on `M`.
* `NearSet μ M ε δ` is the reading with a tolerance: the points farther than `ε` from `M` carry
  mass at most `δ`.
* The manifold is any member of a class `𝓜` of subsets of `E`, and `Hypothesis 𝓜 μ ε δ` says that
  some member of the class has `μ` near it.

Two classes are used. `graphCurves` is a class with no bound on length or bending: smooth curves
that are graphs over a line. `coveredSets N r` is a bounded class: every set that `N` closed balls
of radius `r` cover. A manifold of bounded volume and bending has such a cover, with a number of
balls set by the bounds (a published fact that the write-up cites and this project does not
prove), and a union of sets with covers has one too (`CoveredBy.union`). So whatever is proved
for every member of `coveredSets N r` holds for those manifolds and their unions.

The distance from a point to a set is the infimum of its distances to the points of the set.
`Metric.cthickening ε M` is Mathlib's name for the set of points at distance at most `ε` from `M`.
-/

@[expose] public section

open Set Metric MeasureTheory
open scoped ENNReal

namespace ManifoldHypothesis

section Near

variable {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E]

/-- The exact reading: all the mass of `μ` sits on `M`. -/
def OnSet (μ : Measure E) (M : Set E) : Prop :=
  μ Mᶜ = 0

/-- The reading with a tolerance: the points farther than `ε` from `M` have mass at most `δ`. -/
def NearSet (μ : Measure E) (M : Set E) (ε δ : ℝ) : Prop :=
  μ (cthickening ε M)ᶜ ≤ ENNReal.ofReal δ

/-- The manifold hypothesis for a class `𝓜` of sets, a distance `ε` and a stray mass `δ`: some
member of the class has all but `δ` of the mass of `μ` within `ε` of it. -/
def Hypothesis (𝓜 : Set (Set E)) (μ : Measure E) (ε δ : ℝ) : Prop :=
  ∃ M ∈ 𝓜, NearSet μ M ε δ

/-- Mass that sits on `M` is near `M` for every tolerance. -/
theorem OnSet.nearSet {μ : Measure E} {M : Set E} (h : OnSet μ M) (ε δ : ℝ) :
    NearSet μ M ε δ :=
  (measure_mono (compl_subset_compl.2 (self_subset_cthickening M))).trans (h.le.trans zero_le)

/-- For a closed set, "near at distance zero with no stray mass" says the same as "on". -/
theorem nearSet_zero_zero_iff {μ : Measure E} {M : Set E} (hM : IsClosed M) :
    NearSet μ M 0 0 ↔ OnSet μ M := by
  rw [NearSet, OnSet, cthickening_zero, hM.closure_eq, ENNReal.ofReal_zero, nonpos_iff_eq_zero]

/-- **A small mean squared distance puts most of the mass near.** If the mean of the squared
distance from a `μ`-random point to `M` is at most `ε ^ 2 * δ`, then the points farther than `ε`
from `M` have mass at most `δ`. This is Markov's inequality. The distance is `Metric.infEDist`,
the distance to a set with values in `[0, ∞]`. -/
theorem nearSet_of_meanSq_le [OpensMeasurableSpace E] {μ : Measure E} {M : Set E} {ε δ : ℝ}
    (hε : 0 < ε) (h : ∫⁻ x, infEDist x M ^ 2 ∂μ ≤ ENNReal.ofReal (ε ^ 2 * δ)) :
    NearSet μ M ε δ := by
  have h0 : ENNReal.ofReal ε ^ 2 ≠ 0 := pow_ne_zero 2 (ENNReal.ofReal_pos.2 hε).ne'
  have htop : ENNReal.ofReal ε ^ 2 ≠ ∞ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  have hsub : (cthickening ε M)ᶜ ⊆ {x | ENNReal.ofReal ε ^ 2 ≤ infEDist x M ^ 2} := by
    intro x hx
    have hlt : ENNReal.ofReal ε < infEDist x M := not_le.1 hx
    exact pow_le_pow_left' hlt.le 2
  calc μ (cthickening ε M)ᶜ ≤ μ {x | ENNReal.ofReal ε ^ 2 ≤ infEDist x M ^ 2} := measure_mono hsub
    _ ≤ (∫⁻ x, infEDist x M ^ 2 ∂μ) / ENNReal.ofReal ε ^ 2 :=
        meas_ge_le_lintegral_div (measurable_infEDist.pow_const 2).aemeasurable h0 htop
    _ ≤ ENNReal.ofReal δ := by
        rw [ENNReal.div_le_iff h0 htop]
        refine h.trans (le_of_eq ?_)
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow hε.le, mul_comm]

/-- A larger class, a larger distance and a larger stray mass all make the hypothesis easier. -/
theorem Hypothesis.mono {𝓜 𝓜' : Set (Set E)} {μ : Measure E} {ε ε' δ δ' : ℝ}
    (h : Hypothesis 𝓜 μ ε δ) (h𝓜 : 𝓜 ⊆ 𝓜') (hε : ε ≤ ε') (hδ : δ ≤ δ') :
    Hypothesis 𝓜' μ ε' δ' := by
  obtain ⟨M, hM, hnear⟩ := h
  refine ⟨M, h𝓜 hM, ?_⟩
  exact (measure_mono (compl_subset_compl.2 (cthickening_mono hε M))).trans
    (hnear.trans (ENNReal.ofReal_le_ofReal hδ))

end Near

section Covering

variable {E : Type*} [PseudoMetricSpace E]

/-- `N` closed balls of radius `r` cover `M`. -/
def CoveredBy (M : Set E) (N : ℕ) (r : ℝ) : Prop :=
  ∃ c : Fin N → E, M ⊆ ⋃ i, closedBall (c i) r

/-- The bounded class: every set that `N` closed balls of radius `r` cover. -/
def coveredSets (N : ℕ) (r : ℝ) : Set (Set E) :=
  {M | CoveredBy M N r}

/-- A subset of a covered set is covered by the same balls. -/
theorem CoveredBy.mono {M M' : Set E} {N : ℕ} {r : ℝ} (h : CoveredBy M N r) (hM : M' ⊆ M) :
    CoveredBy M' N r := by
  obtain ⟨c, hc⟩ := h
  exact ⟨c, hM.trans hc⟩

/-- More balls, or larger ones, still cover. So the bounded class grows with `N` and with `r`,
and a set covered by at most `N` balls is covered by `N`. -/
theorem CoveredBy.mono_right [Nonempty E] {M : Set E} {N N' : ℕ} {r r' : ℝ}
    (h : CoveredBy M N r) (hN : N ≤ N') (hr : r ≤ r') : CoveredBy M N' r' := by
  obtain ⟨c, hc⟩ := h
  refine ⟨fun i => if hi : (i : ℕ) < N then c ⟨i, hi⟩ else Classical.arbitrary E, fun x hx => ?_⟩
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hc hx)
  refine mem_iUnion.2 ⟨⟨i, i.2.trans_le hN⟩, ?_⟩
  simpa using closedBall_subset_closedBall hr hi

/-- A union of two pieces is covered by the balls of both, so the counts add. This is how a union
of manifolds enters the bounded class. -/
theorem CoveredBy.union {M₁ M₂ : Set E} {N₁ N₂ : ℕ} {r : ℝ} (h₁ : CoveredBy M₁ N₁ r)
    (h₂ : CoveredBy M₂ N₂ r) : CoveredBy (M₁ ∪ M₂) (N₁ + N₂) r := by
  obtain ⟨c₁, hc₁⟩ := h₁
  obtain ⟨c₂, hc₂⟩ := h₂
  refine ⟨Fin.append c₁ c₂, ?_⟩
  rintro x (hx | hx)
  · obtain ⟨i, hi⟩ := mem_iUnion.1 (hc₁ hx)
    exact mem_iUnion.2 ⟨Fin.castAdd N₂ i, by simpa using hi⟩
  · obtain ⟨i, hi⟩ := mem_iUnion.1 (hc₂ hx)
    exact mem_iUnion.2 ⟨Fin.natAdd N₁ i, by simpa using hi⟩

/-- The points within `ε` of a set covered by `N` balls of radius `r` are covered by the `N` balls
with the same centres and radius `r + ε`. -/
theorem CoveredBy.cthickening {M : Set E} {N : ℕ} {r ε : ℝ} (hM : CoveredBy M N r)
    (hr : 0 ≤ r) (hε : 0 ≤ ε) : CoveredBy (cthickening ε M) N (r + ε) := by
  obtain ⟨c, hc⟩ := hM
  refine ⟨c, ?_⟩
  have h1 : M ⊆ Metric.cthickening r (range c) := by
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hc hx)
    exact closedBall_subset_cthickening (mem_range_self i) r hi
  have h2 : Metric.cthickening ε M ⊆ Metric.cthickening (r + ε) (range c) := by
    refine (cthickening_subset_of_subset ε h1).trans ?_
    rw [add_comm]
    exact cthickening_cthickening_subset hε hr (range c)
  intro x hx
  have h3 := h2 hx
  rw [(finite_range c).isCompact.cthickening_eq_biUnion_closedBall (add_nonneg hr hε)] at h3
  simpa using h3

/-- A finite set of `n` points is covered by `n` balls of any radius: one ball on each point. -/
theorem coveredBy_finset (P : Finset E) {r : ℝ} (hr : 0 ≤ r) :
    CoveredBy (P : Set E) P.card r := by
  refine ⟨fun i => (P.equivFin.symm i : E), fun x hx => mem_iUnion.2 ⟨P.equivFin ⟨x, hx⟩, ?_⟩⟩
  simp [hr]

end Covering

section Curve

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

open scoped ContDiff in
/-- A smooth curve that is a graph over a line. `γ` is real-analytic (so differentiable any
number of times), and some linear function `ℓ` on `E` reads the parameter back off the curve:
`ℓ (γ t) = t` for every `t`. -/
def IsGraphCurve (γ : ℝ → E) : Prop :=
  ContDiff ℝ ω γ ∧ ∃ ℓ : E →L[ℝ] ℝ, ∀ t, ℓ (γ t) = t

/-- The unbounded class: the images of smooth curves that are graphs over a line. Nothing limits
how much of a curve lies in a bounded region, or how sharply it bends. -/
def graphCurves : Set (Set E) :=
  {M | ∃ γ : ℝ → E, IsGraphCurve γ ∧ M = range γ}

/-- Such a curve is differentiable to every order. -/
theorem IsGraphCurve.contDiff {γ : ℝ → E} (h : IsGraphCurve γ) (n : WithTop ℕ∞) :
    ContDiff ℝ n γ :=
  h.1.of_le le_top

/-- Such a curve never passes through the same point twice. -/
theorem IsGraphCurve.injective {γ : ℝ → E} (h : IsGraphCurve γ) : Function.Injective γ := by
  obtain ⟨-, ℓ, hℓ⟩ := h
  exact Function.LeftInverse.injective hℓ

/-- Such a curve is a closed embedding of the line: a homeomorphism onto its image, and the image
is a closed set. So the curve does not come back arbitrarily close to itself and has no loose
end. -/
theorem IsGraphCurve.isClosedEmbedding {γ : ℝ → E} (h : IsGraphCurve γ) :
    Topology.IsClosedEmbedding γ := by
  obtain ⟨hγ, ℓ, hℓ⟩ := h
  exact Function.LeftInverse.isClosedEmbedding hℓ ℓ.continuous hγ.continuous

/-- Two points of such a curve are at least as far apart as their parameters, up to a constant.
The linear function that reads the parameter stretches no distance by more than its norm. -/
theorem IsGraphCurve.exists_mul_abs_le_dist {γ : ℝ → E} (h : IsGraphCurve γ) :
    ∃ c : ℝ, 0 < c ∧ ∀ s t, c * |s - t| ≤ dist (γ s) (γ t) := by
  obtain ⟨-, ℓ, hℓ⟩ := h
  have hℓ0 : 0 < ‖ℓ‖ := by
    rw [norm_pos_iff]
    rintro rfl
    simpa using hℓ 1
  refine ⟨‖ℓ‖⁻¹, inv_pos.2 hℓ0, fun s t => ?_⟩
  have h1 : |s - t| ≤ ‖ℓ‖ * dist (γ s) (γ t) := by
    calc |s - t| = ‖ℓ (γ s - γ t)‖ := by rw [map_sub, hℓ, hℓ, Real.norm_eq_abs]
      _ ≤ ‖ℓ‖ * ‖γ s - γ t‖ := ℓ.le_opNorm _
      _ = ‖ℓ‖ * dist (γ s) (γ t) := by rw [dist_eq_norm]
  rwa [inv_mul_le_iff₀ hℓ0]

/-- The image of such a curve is not compact: the curve runs off to infinity in both
directions. -/
theorem IsGraphCurve.not_isCompact_range {γ : ℝ → E} (h : IsGraphCurve γ) :
    ¬ IsCompact (range γ) := by
  obtain ⟨-, ℓ, hℓ⟩ := h
  intro hK
  have h1 : IsCompact (ℓ '' range γ) := hK.image ℓ.continuous
  have h2 : ℓ '' range γ = univ :=
    eq_univ_of_forall fun t => ⟨γ t, mem_range_self t, hℓ t⟩
  rw [h2] at h1
  exact noncompact_univ ℝ h1

/-- The velocity of such a curve is never zero. -/
theorem IsGraphCurve.deriv_ne_zero {γ : ℝ → E} (h : IsGraphCurve γ) (t : ℝ) :
    deriv γ t ≠ 0 := by
  obtain ⟨hγ, ℓ, hℓ⟩ := h
  intro h0
  have hd : HasDerivAt γ (deriv γ t) t := ((hγ.differentiable (by simp)) t).hasDerivAt
  have h1 : HasDerivAt (fun t => ℓ (γ t)) (ℓ (deriv γ t)) t :=
    ℓ.hasFDerivAt.comp_hasDerivAt t hd
  have h2 : HasDerivAt (fun t => ℓ (γ t)) 1 t := by
    have hid : (fun t => ℓ (γ t)) = id := funext hℓ
    rw [hid]
    exact hasDerivAt_id t
  have h3 := h1.unique h2
  rw [h0, map_zero] at h3
  exact zero_ne_one h3

open scoped ContDiff in
/-- **Such a curve is a straight line in other coordinates.** There are a nonzero vector `u` and a
real-analytic change of coordinates `φ` of the whole space, with real-analytic inverse `ψ`, that
carries the curve exactly onto the line through `u`: a point `x` is on the curve exactly when
`φ x` is a multiple of `u`. So the image of the curve is a one-dimensional submanifold in the
usual sense of a set that a chart straightens, and here one chart serves for the whole space. -/
theorem IsGraphCurve.exists_straightening {γ : ℝ → E} (h : IsGraphCurve γ) :
    ∃ (u : E) (φ ψ : E → E), u ≠ 0 ∧ ContDiff ℝ ω φ ∧ ContDiff ℝ ω ψ ∧ (∀ x, ψ (φ x) = x) ∧
      (∀ y, φ (ψ y) = y) ∧ ∀ x, x ∈ range γ ↔ ∃ t : ℝ, φ x = t • u := by
  obtain ⟨hγ, ℓ, hℓ⟩ := h
  set u : E := γ 1 - γ 0 with hu
  have hℓu : ℓ u = 1 := by rw [hu, map_sub, hℓ, hℓ]; norm_num
  have hu0 : u ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hℓu
    exact zero_ne_one hℓu
  have hγℓ : ContDiff ℝ ω fun x : E => γ (ℓ x) := hγ.comp ℓ.contDiff
  have hℓsmul : ContDiff ℝ ω fun x : E => ℓ x • u := ℓ.contDiff.smul contDiff_const
  refine ⟨u, fun x => x - γ (ℓ x) + ℓ x • u, fun y => y + γ (ℓ y) - ℓ y • u, hu0,
    (contDiff_id.sub hγℓ).add hℓsmul, (contDiff_id.add hγℓ).sub hℓsmul, ?_, ?_, ?_⟩
  · intro x
    have h1 : ℓ (x - γ (ℓ x) + ℓ x • u) = ℓ x := by
      simp [map_add, map_sub, map_smul, hℓ, hℓu]
    simp only [h1]
    abel
  · intro y
    have h1 : ℓ (y + γ (ℓ y) - ℓ y • u) = ℓ y := by
      simp [map_add, map_sub, map_smul, hℓ, hℓu]
    simp only [h1]
    abel
  · intro x
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨t, by simp [hℓ]⟩
    · rintro ⟨t, ht⟩
      replace ht : x - γ (ℓ x) + ℓ x • u = t • u := ht
      refine ⟨ℓ x, ?_⟩
      have h1 : ℓ (x - γ (ℓ x) + ℓ x • u) = ℓ x := by
        simp [map_add, map_sub, map_smul, hℓ, hℓu]
      have h2 : ℓ x = t := by
        rw [← h1, ht, map_smul, hℓu, smul_eq_mul, mul_one]
      have h3 : x - γ (ℓ x) + ℓ x • u = ℓ x • u := by rw [ht, h2]
      have h4 : x - γ (ℓ x) = 0 := by simpa using h3
      exact (sub_eq_zero.1 h4).symm

/-- A submanifold of dimension `d` with `k` continuous derivatives, given by charts. `M` is a
closed set, and every point of `M` has a chart that straightens `M`: a map `φ` on an open set `U`
around the point, with an inverse `ψ`, both with `k` continuous derivatives, such that `φ` carries
`M ∩ U` onto the part of a `d`-dimensional affine subspace `A` that lies in `φ '' U`.

This is Definition 3 of Fefferman, Mitter and Narayanan, *Testing the manifold hypothesis*, with
the word "chart" spelled out as a map that has an inverse of the same smoothness. -/
def IsSubmanifold (k : WithTop ℕ∞) (d : ℕ) (M : Set E) : Prop :=
  IsClosed M ∧ ∀ p ∈ M, ∃ (U : Set E) (φ ψ : E → E) (A : AffineSubspace ℝ E),
    IsOpen U ∧ p ∈ U ∧ ContDiffOn ℝ k φ U ∧ ContDiffOn ℝ k ψ (φ '' U) ∧ (∀ x ∈ U, ψ (φ x) = x) ∧
      Module.finrank ℝ A.direction = d ∧ φ '' (M ∩ U) = (A : Set E) ∩ φ '' U

open scoped ContDiff in
/-- **The image of a graph curve is a one-dimensional submanifold**, real-analytic, in the sense
of `IsSubmanifold`. One chart serves for every point: the change of coordinates of
`IsGraphCurve.exists_straightening`, defined on the whole space. -/
theorem IsGraphCurve.isSubmanifold {γ : ℝ → E} (h : IsGraphCurve γ) :
    IsSubmanifold ω 1 (range γ) := by
  obtain ⟨u, φ, ψ, hu, hφ, hψ, hψφ, hφψ, hrange⟩ := h.exists_straightening
  refine ⟨h.isClosedEmbedding.isClosed_range, fun p _ =>
    ⟨univ, φ, ψ, (Submodule.span ℝ {u}).toAffineSubspace, isOpen_univ, mem_univ p,
      hφ.contDiffOn, hψ.contDiffOn, fun x _ => hψφ x, ?_, ?_⟩⟩
  · rw [Submodule.toAffineSubspace_direction]
    exact finrank_span_singleton hu
  · have hsurj : φ '' univ = univ :=
      image_univ_of_surjective fun y => ⟨ψ y, hφψ y⟩
    rw [inter_univ, hsurj, inter_univ]
    ext y
    simp only [mem_image, SetLike.mem_coe, Submodule.mem_toAffineSubspace,
      Submodule.mem_span_singleton]
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨t, ht⟩ := (hrange x).1 hx
      exact ⟨t, ht.symm⟩
    · rintro ⟨t, ht⟩
      exact ⟨ψ y, (hrange (ψ y)).2 ⟨t, by rw [hφψ, ht]⟩, hφψ y⟩

end Curve

end ManifoldHypothesis

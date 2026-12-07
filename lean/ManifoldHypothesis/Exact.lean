module

public import ManifoldHypothesis.Defs

/-!
# Read exactly, the hypothesis fails for every distribution with a density

A distribution "has a density" when it gives mass zero to every set of volume zero (it is
absolutely continuous with respect to volume, written `μ ≪ vol`). Gaussians, uniform distributions
on a ball, and anything observed through noise that has a density are of this kind.

1. `addHaar_image_eq_zero_of_finrank_lt`: the image of a differentiable map from a space of lower
   dimension has volume zero.
2. `measure_iUnion_image_eq_zero`: so a distribution with a density gives mass zero to any
   countable union of such images. The pieces may have different dimensions.
3. `not_onSet_iUnion_image`: so no probability distribution with a density sits on such a union.
4. `measure_eq_zero_of_locallyLowerDim` and `not_onSet_of_locallyLowerDim`: the same for a set
   that is, near each of its points, contained in such an image (`LocallyLowerDim`).
5. `IsSubmanifold.locallyLowerDim` and `not_onSet_of_isSubmanifold`: a submanifold given by
   charts (`IsSubmanifold`, the definition of Fefferman, Mitter and Narayanan) of dimension below
   that of the space is such a set, so no probability distribution with a density sits on one.
   `not_onSet_graphCurve` and `not_hypothesis_graphCurves_zero` say this for the curves of the
   unbounded class, in dimension two or more. `not_onSet_iUnion_isSubmanifold` says it for a
   countable union of submanifolds whose dimensions may differ.
6. `conv_absolutelyContinuous_vol` and `not_onSet_of_noise`: adding independent noise that has a
   density, however small, gives a distribution with a density. Data on a manifold, measured with
   such noise, are no longer on any manifold of lower dimension.

`LocallyLowerDim` asks less than a submanifold does. It also holds for a manifold with boundary
or with corners, since near each of its points such a set is still the image of a piece of a
lower-dimensional space under the inverse of a chart. That remark is not written in Lean.
-/

@[expose] public section

open Set Metric MeasureTheory
open scoped ENNReal

namespace ManifoldHypothesis

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- From a space onto one of the same or lower dimension there is a surjective linear map. -/
theorem exists_surjective_linearMap (h : Module.finrank ℝ F ≤ Module.finrank ℝ E) :
    ∃ π : E →ₗ[ℝ] F, Function.Surjective π := by
  let eE : E ≃ₗ[ℝ] (Fin (Module.finrank ℝ E) → ℝ) := LinearEquiv.ofFinrankEq _ _ (by simp)
  let eF : F ≃ₗ[ℝ] (Fin (Module.finrank ℝ F) → ℝ) := LinearEquiv.ofFinrankEq _ _ (by simp)
  let r : (Fin (Module.finrank ℝ E) → ℝ) →ₗ[ℝ] (Fin (Module.finrank ℝ F) → ℝ) :=
    LinearMap.funLeft ℝ ℝ (Fin.castLE h)
  have hr : Function.Surjective r :=
    LinearMap.funLeft_surjective_of_injective ℝ ℝ _ (Fin.castLE_injective h)
  exact ⟨eF.symm.toLinearMap ∘ₗ r ∘ₗ eE.toLinearMap,
    eF.symm.surjective.comp (hr.comp eE.surjective)⟩

variable [MeasurableSpace E] [BorelSpace E]

/-- **A differentiable image of a lower-dimensional space has volume zero.** Let `g` be
differentiable on a set `s` of a space `F` whose dimension is below that of `E`. Then `g '' s`,
the image of `s`, has volume zero in `E`. Nothing more than differentiability is asked of `g`.

The proof extends `g` to a map from `E` to `E` by first projecting `E` onto `F`. The derivative of
the extended map kills a nonzero vector, so its determinant is zero, and Mathlib's form of Sard's
theorem (`addHaar_image_eq_zero_of_det_fderivWithin_eq_zero`) gives volume zero. -/
theorem addHaar_image_eq_zero_of_finrank_lt (vol : Measure E) [vol.IsAddHaarMeasure]
    (h : Module.finrank ℝ F < Module.finrank ℝ E) {g : F → E} {s : Set F}
    (hg : DifferentiableOn ℝ g s) : vol (g '' s) = 0 := by
  obtain ⟨π, hπ⟩ := exists_surjective_linearMap (E := E) (F := F) h.le
  let πL : E →L[ℝ] F := LinearMap.toContinuousLinearMap π
  have hπL : Function.Surjective πL := hπ
  let f' : E → E →L[ℝ] E := fun x => (fderivWithin ℝ g s (πL x)).comp πL
  have him : (g ∘ πL) '' (πL ⁻¹' s) = g '' s := by
    rw [image_comp, image_preimage_eq s hπL]
  rw [← him]
  refine addHaar_image_eq_zero_of_det_fderivWithin_eq_zero vol (f' := f') ?_ ?_
  · intro x hx
    exact ((hg (πL x) hx).hasFDerivWithinAt).comp x πL.hasFDerivAt.hasFDerivWithinAt
      (mapsTo_preimage πL s)
  · intro x _
    have hker : LinearMap.ker π ≠ ⊥ := by
      intro hbot
      have h1 := LinearMap.finrank_range_add_finrank_ker π
      rw [hbot, finrank_bot, add_zero, LinearMap.range_eq_top.2 hπ, finrank_top] at h1
      omega
    obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).1 hker
    rw [ContinuousLinearMap.det, LinearMap.det_eq_zero_iff_ker_ne_bot, Submodule.ne_bot_iff]
    refine ⟨v, ?_, hv0⟩
    have hv' : πL v = 0 := LinearMap.mem_ker.1 hv
    simp [f', hv']

section Union

variable {ι : Type*} [Countable ι] {G : ι → Type*} [∀ i, NormedAddCommGroup (G i)]
  [∀ i, NormedSpace ℝ (G i)] [∀ i, FiniteDimensional ℝ (G i)]

/-- **A density gives no mass to a countable union of lower-dimensional pieces.** Let `μ` give
mass zero to every set of volume zero. Take countably many pieces; piece `i` is the image of a set
`s i` under a map `g i` that is differentiable on `s i`, from a space of dimension below that of
`E`. The dimensions may differ from piece to piece. Then the union of the pieces has `μ`-mass
zero. -/
theorem measure_iUnion_image_eq_zero (vol : Measure E) [vol.IsAddHaarMeasure] {μ : Measure E}
    (hμ : μ ≪ vol) (hdim : ∀ i, Module.finrank ℝ (G i) < Module.finrank ℝ E)
    (g : ∀ i, G i → E) (s : ∀ i, Set (G i)) (hg : ∀ i, DifferentiableOn ℝ (g i) (s i)) :
    μ (⋃ i, g i '' s i) = 0 :=
  hμ (measure_iUnion_null fun i => addHaar_image_eq_zero_of_finrank_lt vol (hdim i) (hg i))

/-- Under the same assumptions, a probability distribution with a density puts all of its mass
off the union. -/
theorem measure_compl_iUnion_image_eq_one (vol : Measure E) [vol.IsAddHaarMeasure]
    {μ : Measure E} [IsProbabilityMeasure μ] (hμ : μ ≪ vol)
    (hdim : ∀ i, Module.finrank ℝ (G i) < Module.finrank ℝ E)
    (g : ∀ i, G i → E) (s : ∀ i, Set (G i)) (hg : ∀ i, DifferentiableOn ℝ (g i) (s i)) :
    μ (⋃ i, g i '' s i)ᶜ = 1 := by
  have h0 := measure_iUnion_image_eq_zero vol hμ hdim g s hg
  refine le_antisymm prob_le_one ?_
  calc (1 : ℝ≥0∞) = μ univ := measure_univ.symm
    _ ≤ μ (⋃ i, g i '' s i) + μ (⋃ i, g i '' s i)ᶜ := measure_univ_le_add_compl _
    _ = μ (⋃ i, g i '' s i)ᶜ := by rw [h0, zero_add]

/-- **The exact reading fails for every distribution with a density.** A probability distribution
that gives mass zero to sets of volume zero does not sit on any countable union of differentiable
images of lower-dimensional spaces. -/
theorem not_onSet_iUnion_image (vol : Measure E) [vol.IsAddHaarMeasure] {μ : Measure E}
    [IsProbabilityMeasure μ] (hμ : μ ≪ vol)
    (hdim : ∀ i, Module.finrank ℝ (G i) < Module.finrank ℝ E)
    (g : ∀ i, G i → E) (s : ∀ i, Set (G i)) (hg : ∀ i, DifferentiableOn ℝ (g i) (s i)) :
    ¬ OnSet μ (⋃ i, g i '' s i) := by
  intro h
  have h1 := measure_compl_iUnion_image_eq_one vol hμ hdim g s hg
  rw [OnSet] at h
  rw [h] at h1
  exact zero_ne_one h1

end Union

section Charts

/-- `M` is locally a differentiable image of a lower-dimensional space: every point of `M` has an
open neighbourhood `U` such that the part of `M` inside `U` lies in the image of a set `s` of
`ℝ^d` under a map that is differentiable on `s`, for some `d` below the dimension of `E`.

A submanifold of dimension `d` given by charts has this property: near each of its points it is
the image of a piece of `ℝ^d` under the inverse of a chart. -/
def LocallyLowerDim (M : Set E) : Prop :=
  ∀ p ∈ M, ∃ U : Set E, IsOpen U ∧ p ∈ U ∧ ∃ d : ℕ, d < Module.finrank ℝ E ∧
    ∃ (g : (Fin d → ℝ) → E) (s : Set (Fin d → ℝ)), DifferentiableOn ℝ g s ∧ M ∩ U ⊆ g '' s

/-- **A density gives no mass to a set that is locally of lower dimension.** Countably many of
the neighbourhoods cover the set, because the space has a countable base of open sets, and each
piece has volume zero. -/
theorem measure_eq_zero_of_locallyLowerDim (vol : Measure E) [vol.IsAddHaarMeasure]
    {μ : Measure E} (hμ : μ ≪ vol) {M : Set E} (hM : LocallyLowerDim M) : μ M = 0 := by
  choose! U hUo hpU d hd g s hg hsub using hM
  have hnhds : ∀ p ∈ M, U p ∈ nhdsWithin p M := fun p hp =>
    mem_nhdsWithin_of_mem_nhds ((hUo p hp).mem_nhds (hpU p hp))
  obtain ⟨t, htM, htc, hcov⟩ := TopologicalSpace.countable_cover_nhdsWithin hnhds
  have hcov' : M ⊆ ⋃ p ∈ t, (M ∩ U p) := fun x hx => by
    obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.1 (hcov hx)
    exact mem_iUnion₂.2 ⟨p, hp, hx, hxp⟩
  refine measure_mono_null hcov' ((measure_biUnion_null_iff htc).2 fun p hp => ?_)
  have hdim : Module.finrank ℝ (Fin (d p) → ℝ) < Module.finrank ℝ E := by
    simpa using hd p (htM hp)
  exact hμ (measure_mono_null (hsub p (htM hp))
    (addHaar_image_eq_zero_of_finrank_lt vol hdim (hg p (htM hp))))

/-- **The exact reading fails for every distribution with a density, chart form.** A probability
distribution that gives mass zero to sets of volume zero does not sit on any set that is locally
a differentiable image of a lower-dimensional space. -/
theorem not_onSet_of_locallyLowerDim (vol : Measure E) [vol.IsAddHaarMeasure] {μ : Measure E}
    [IsProbabilityMeasure μ] (hμ : μ ≪ vol) {M : Set E} (hM : LocallyLowerDim M) :
    ¬ OnSet μ M := by
  intro h
  have h0 := measure_eq_zero_of_locallyLowerDim vol hμ hM
  have h1 : (1 : ℝ≥0∞) ≤ 0 := by
    calc (1 : ℝ≥0∞) = μ univ := measure_univ.symm
      _ ≤ μ M + μ Mᶜ := measure_univ_le_add_compl _
      _ = 0 := by rw [h0, h, add_zero]
  exact absurd h1 (by simp)

omit [MeasurableSpace E] [BorelSpace E] in
/-- **A submanifold of lower dimension is locally a differentiable image of a lower-dimensional
space.** Near each point, the inverse of the chart carries a piece of a `d`-dimensional affine
subspace onto the submanifold. -/
theorem IsSubmanifold.locallyLowerDim {k : WithTop ℕ∞} {d : ℕ} {M : Set E}
    (h : IsSubmanifold k d M) (hk : k ≠ 0) (hd : d < Module.finrank ℝ E) :
    LocallyLowerDim M := by
  intro p hp
  obtain ⟨U, φ, ψ, A, hU, hpU, -, hψ, hψφ, hA, hMA⟩ := h.2 p hp
  refine ⟨U, hU, hpU, d, hd, ?_⟩
  -- coordinates on the direction of `A`
  have hfin : Module.finrank ℝ (Fin d → ℝ) = Module.finrank ℝ A.direction := by simp [hA]
  let e : (Fin d → ℝ) ≃ₗ[ℝ] A.direction := LinearEquiv.ofFinrankEq _ _ hfin
  let a : (Fin d → ℝ) →L[ℝ] E :=
    LinearMap.toContinuousLinearMap (A.direction.subtype ∘ₗ e.toLinearMap)
  have ha : ∀ v, a v = (e v : E) := fun v => rfl
  have hφp : φ p ∈ A := by
    have h1 : φ p ∈ φ '' (M ∩ U) := mem_image_of_mem φ ⟨hp, hpU⟩
    rw [hMA] at h1
    exact h1.1
  refine ⟨fun v => ψ (φ p + a v), {v | φ p + a v ∈ φ '' U}, ?_, ?_⟩
  · have h1 : DifferentiableOn ℝ (fun v : Fin d → ℝ => φ p + a v) {v | φ p + a v ∈ φ '' U} :=
      ((differentiable_const _).add a.differentiable).differentiableOn
    exact (hψ.differentiableOn hk).comp h1 fun v hv => hv
  · rintro x ⟨hxM, hxU⟩
    have hφx : φ x ∈ (A : Set E) ∩ φ '' U := by
      rw [← hMA]
      exact mem_image_of_mem φ ⟨hxM, hxU⟩
    have hdir : φ x - φ p ∈ A.direction := AffineSubspace.vsub_mem_direction hφx.1 hφp
    have hval : φ p + a (e.symm ⟨φ x - φ p, hdir⟩) = φ x := by
      rw [ha, LinearEquiv.apply_symm_apply]
      simp
    exact ⟨e.symm ⟨φ x - φ p, hdir⟩, by simpa [hval] using hφx.2, by simp [hval, hψφ x hxU]⟩

/-- **The exact reading fails for every distribution with a density, for submanifolds.** A
probability distribution that gives mass zero to sets of volume zero does not sit on any
submanifold whose dimension is below that of the space. -/
theorem not_onSet_of_isSubmanifold (vol : Measure E) [vol.IsAddHaarMeasure] {μ : Measure E}
    [IsProbabilityMeasure μ] (hμ : μ ≪ vol) {k : WithTop ℕ∞} {d : ℕ} {M : Set E}
    (hM : IsSubmanifold k d M) (hk : k ≠ 0) (hd : d < Module.finrank ℝ E) : ¬ OnSet μ M :=
  not_onSet_of_locallyLowerDim vol hμ (hM.locallyLowerDim hk hd)

/-- **The exact reading fails for a union of manifolds too.** A probability distribution that
gives mass zero to sets of volume zero does not sit on any countable union of submanifolds of
dimension below that of the space. The dimensions may differ from one to the next. -/
theorem not_onSet_iUnion_isSubmanifold (vol : Measure E) [vol.IsAddHaarMeasure] {μ : Measure E}
    [IsProbabilityMeasure μ] (hμ : μ ≪ vol) {ι : Type*} [Countable ι] {k : ι → WithTop ℕ∞}
    {d : ι → ℕ} {M : ι → Set E} (hM : ∀ i, IsSubmanifold (k i) (d i) (M i)) (hk : ∀ i, k i ≠ 0)
    (hd : ∀ i, d i < Module.finrank ℝ E) : ¬ OnSet μ (⋃ i, M i) := by
  intro h
  have h0 : μ (⋃ i, M i) = 0 :=
    measure_iUnion_null fun i =>
      measure_eq_zero_of_locallyLowerDim vol hμ ((hM i).locallyLowerDim (hk i) (hd i))
  have h1 : (1 : ℝ≥0∞) ≤ 0 := by
    calc (1 : ℝ≥0∞) = μ univ := measure_univ.symm
      _ ≤ μ (⋃ i, M i) + μ (⋃ i, M i)ᶜ := measure_univ_le_add_compl _
      _ = 0 := by rw [h0, h, add_zero]
  exact absurd h1 (by simp)

/-- **In dimension two or more, no distribution with a density sits on a graph curve.** -/
theorem not_onSet_graphCurve (vol : Measure E) [vol.IsAddHaarMeasure] {μ : Measure E}
    [IsProbabilityMeasure μ] (hμ : μ ≪ vol) (hD : 2 ≤ Module.finrank ℝ E) {γ : ℝ → E}
    (hγ : IsGraphCurve γ) : ¬ OnSet μ (range γ) :=
  not_onSet_of_isSubmanifold vol hμ hγ.isSubmanifold (by simp) (by omega)

/-- **The exact reading with nothing bounded fails for every distribution with a density.** In
dimension two or more, a probability distribution that gives mass zero to sets of volume zero
does not satisfy the hypothesis for the class of graph curves at distance `0` with stray mass
`0`. -/
theorem not_hypothesis_graphCurves_zero (vol : Measure E) [vol.IsAddHaarMeasure] {μ : Measure E}
    [IsProbabilityMeasure μ] (hμ : μ ≪ vol) (hD : 2 ≤ Module.finrank ℝ E) :
    ¬ Hypothesis graphCurves μ 0 0 := by
  rintro ⟨M, ⟨γ, hγ, rfl⟩, hnear⟩
  exact not_onSet_graphCurve vol hμ hD hγ
    ((nearSet_zero_zero_iff hγ.isClosedEmbedding.isClosed_range).1 hnear)

/-- **At distance zero, allowing stray mass does not help.** In dimension two or more, a
probability distribution that gives mass zero to sets of volume zero gives mass zero to every
graph curve. So it fails the hypothesis for the class of graph curves at distance `0` with any
stray mass `δ < 1`. -/
theorem not_hypothesis_graphCurves_dist_zero (vol : Measure E) [vol.IsAddHaarMeasure]
    {μ : Measure E} [IsProbabilityMeasure μ] (hμ : μ ≪ vol) (hD : 2 ≤ Module.finrank ℝ E) {δ : ℝ}
    (hδ : δ < 1) : ¬ Hypothesis graphCurves μ 0 δ := by
  rintro ⟨M, ⟨γ, hγ, rfl⟩, hnear⟩
  have hclosed : IsClosed (range γ) := hγ.isClosedEmbedding.isClosed_range
  have h0 : μ (range γ) = 0 :=
    measure_eq_zero_of_locallyLowerDim vol hμ
      (hγ.isSubmanifold.locallyLowerDim (by simp) (by omega))
  have h1 : μ (range γ)ᶜ = 1 := by
    rw [measure_compl hclosed.measurableSet (measure_ne_top _ _), h0, measure_univ, tsub_zero]
  rw [NearSet, cthickening_zero, hclosed.closure_eq, h1] at hnear
  have hlt : ENNReal.ofReal δ < 1 := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff one_pos).2 hδ
  exact absurd hnear (not_le.2 hlt)

end Charts

section Noise

/-- **Noise with a density gives a density.** Let a point be drawn from `μ` and, independently,
a noise vector from `ν`, and suppose `ν` gives mass zero to sets of volume zero. Then the law of
their sum also gives mass zero to sets of volume zero. Nothing is assumed about `μ`: it may sit
on a manifold, or on a single point.

The law of the sum is the image of the product measure under addition, which is Mathlib's
definition of the convolution `μ ∗ ν`. -/
theorem conv_absolutelyContinuous_vol (vol : Measure E) [vol.IsAddHaarMeasure] (μ : Measure E)
    {ν : Measure E} [SFinite ν] (hν : ν ≪ vol) :
    (μ.prod ν).map (fun p : E × E => p.1 + p.2) ≪ vol :=
  Measure.conv_absolutelyContinuous (μ := μ) hν

/-- **Noisy data are on no submanifold of lower dimension.** Draw a point from a probability
distribution `μ` and add independent noise drawn from a probability distribution `ν` that has a
density. The law of the sum does not sit on any submanifold of dimension below that of the space
whose charts have a continuous derivative. -/
theorem not_onSet_isSubmanifold_of_noise (vol : Measure E) [vol.IsAddHaarMeasure] (μ : Measure E)
    [IsProbabilityMeasure μ] {ν : Measure E} [IsProbabilityMeasure ν] (hν : ν ≪ vol)
    {k : WithTop ℕ∞} {d : ℕ} {M : Set E} (hM : IsSubmanifold k d M) (hk : k ≠ 0)
    (hd : d < Module.finrank ℝ E) :
    ¬ OnSet ((μ.prod ν).map (fun p : E × E => p.1 + p.2)) M :=
  not_onSet_of_isSubmanifold vol (conv_absolutelyContinuous_vol vol μ hν) hM hk hd

variable {ι : Type*} [Countable ι] {G : ι → Type*} [∀ i, NormedAddCommGroup (G i)]
  [∀ i, NormedSpace ℝ (G i)] [∀ i, FiniteDimensional ℝ (G i)]

/-- **Noisy data are on no lower-dimensional manifold.** Draw a point from a probability
distribution `μ` and add independent noise drawn from a probability distribution `ν` that has a
density. The law of the sum does not sit on any countable union of differentiable images of
lower-dimensional spaces. -/
theorem not_onSet_of_noise (vol : Measure E) [vol.IsAddHaarMeasure] (μ : Measure E)
    [IsProbabilityMeasure μ] {ν : Measure E} [IsProbabilityMeasure ν] (hν : ν ≪ vol)
    (hdim : ∀ i, Module.finrank ℝ (G i) < Module.finrank ℝ E)
    (g : ∀ i, G i → E) (s : ∀ i, Set (G i)) (hg : ∀ i, DifferentiableOn ℝ (g i) (s i)) :
    ¬ OnSet ((μ.prod ν).map (fun p : E × E => p.1 + p.2)) (⋃ i, g i '' s i) :=
  not_onSet_iUnion_image vol (conv_absolutelyContinuous_vol vol μ hν) hdim g s hg

end Noise

end ManifoldHypothesis

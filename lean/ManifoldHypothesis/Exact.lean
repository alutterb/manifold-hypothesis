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
4. `conv_absolutelyContinuous_vol` and `not_onSet_of_noise`: adding independent noise that has a
   density, however small, gives a distribution with a density. Data on a manifold, measured with
   such noise, are no longer on any manifold of lower dimension.

Every smooth manifold of dimension below that of the surrounding space, with or without boundary,
is a countable union of images of the kind in item 2: it is covered by countably many charts, and
each chart is a differentiable map from an open subset of a lower-dimensional space. The Lean
statements are about such unions directly.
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

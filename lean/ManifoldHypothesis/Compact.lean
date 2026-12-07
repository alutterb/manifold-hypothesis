module

public import ManifoldHypothesis.Exact
public import ManifoldHypothesis.Untestable

/-!
# With nothing bounded, compact manifolds of any dimension behave the same

`Unbounded.lean` and `Untestable.lean` treat curves that are graphs over a line. Such a curve has
dimension one and is not compact. This file shows that neither feature matters. The same
statements hold for compact manifolds of any dimension `d` with `1 ≤ d < D`, where `D` is the
dimension of the space.

A compact manifold has no single chart, so it cannot be built the way the curve was. The proof
takes a manifold that is already understood, a round sphere, and moves the whole space so that
chosen points of the sphere land on the sample.

1. `IsSubmanifold.image`: a change of coordinates of the whole space carries a submanifold to a
   submanifold.
2. `isSubmanifold_sphere_inter`: a round sphere of dimension `d` is a submanifold in the sense of
   `IsSubmanifold`.
3. `exists_shear`: a change of coordinates of the whole space that carries finitely many chosen
   points to prescribed targets, when some linear function takes the same value at each point
   and its target and different values at different targets.
4. `exists_compactSubmanifold_through_finite`: every finite sample lies on a compact
   real-analytic submanifold of dimension `d`. It is a round sphere moved by the shear.
5. The consequences use one property of a class of sets: every finite set lies on a member.
   `hypothesis_of_forall_finite_subset` gives nearness to every distribution, and
   `no_refutation_of_forall_finite_subset` says that no test refutes the exact reading. For the
   compact class these are `hypothesis_compactSubmanifolds` and `no_refutation_exact_compact`.
6. `not_hypothesis_compactSubmanifolds_dist_zero`: at distance zero the compact class fails for
   every distribution with a density.
-/

@[expose] public section

open Set Metric MeasureTheory Module
open scoped ContDiff RealInnerProductSpace ENNReal

namespace ManifoldHypothesis

section Image

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **A smooth change of coordinates of the whole space carries submanifolds to submanifolds.**
Let `Φ` and `Ψ` be maps of the space to itself, inverse to each other, each with `k` continuous
derivatives. If `M` is a submanifold, so is its image under `Φ`. -/
theorem IsSubmanifold.image {k : WithTop ℕ∞} {d : ℕ} {M : Set E} (hM : IsSubmanifold k d M)
    {Φ Ψ : E → E} (hΦ : ContDiff ℝ k Φ) (hΨ : ContDiff ℝ k Ψ) (hΨΦ : ∀ x, Ψ (Φ x) = x)
    (hΦΨ : ∀ y, Φ (Ψ y) = y) : IsSubmanifold k d (Φ '' M) := by
  have himg : ∀ s : Set E, Φ '' s = Ψ ⁻¹' s := fun s => by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      simpa [hΨΦ x] using hx
    · intro hy
      exact ⟨Ψ y, hy, hΦΨ y⟩
  have hsurj : Function.Surjective Ψ := fun x => ⟨Φ x, hΨΦ x⟩
  refine ⟨?_, ?_⟩
  · rw [himg]
    exact hM.1.preimage hΨ.continuous
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨U, φ, ψ, A, hU, hpU, hφ, hψ, hψφ, hA, hMU⟩ := hM.2 p hp
    have hUimg : (φ ∘ Ψ) '' (Ψ ⁻¹' U) = φ '' U := by
      rw [image_comp, image_preimage_eq _ hsurj]
    refine ⟨Ψ ⁻¹' U, φ ∘ Ψ, Φ ∘ ψ, A, hU.preimage hΨ.continuous, ?_, ?_, ?_, ?_, hA, ?_⟩
    · simpa [hΨΦ p] using hpU
    · exact hφ.comp hΨ.contDiffOn (fun x hx => hx)
    · rw [hUimg]
      exact hΦ.comp_contDiffOn hψ
    · intro x hx
      simp only [Function.comp_apply]
      rw [hψφ (Ψ x) hx, hΦΨ]
    · rw [himg, ← preimage_inter, hUimg, image_comp, image_preimage_eq _ hsurj, hMU]

/-- **A shear that moves finitely many points where we want them.** Let `ℓ` be a linear function
that takes different values at different points of a finite set `s`, and for each `y` in `s` let
`q y` be a point with the same value of `ℓ`. There is a change of coordinates of the whole space,
real-analytic with a real-analytic inverse, that carries each `q y` to `y`. It moves every point
along the directions on which `ℓ` vanishes, by an amount that depends only on the value of `ℓ`
there. -/
theorem exists_shear (ℓ : E →L[ℝ] ℝ) (s : Finset E) (q : E → E) (hq : ∀ y ∈ s, ℓ (q y) = ℓ y)
    (hinj : InjOn ℓ (s : Set E)) :
    ∃ Φ Ψ : E → E, ContDiff ℝ ω Φ ∧ ContDiff ℝ ω Ψ ∧ (∀ x, Ψ (Φ x) = x) ∧ (∀ y, Φ (Ψ y) = y) ∧
      ∀ y ∈ s, Φ (q y) = y := by
  classical
  let h : ℝ → E := fun t => ∑ x ∈ s, (Lagrange.basis s ℓ x).eval t • (x - q x)
  have hh : ContDiff ℝ ω h := by
    refine ContDiff.sum fun x _ => ContDiff.smul ?_ contDiff_const
    simpa using (Lagrange.basis s ℓ x).contDiff_aeval (𝕜 := ℝ) ⊤
  have hℓh : ∀ t, ℓ (h t) = 0 := by
    intro t
    simp only [h, map_sum, map_smul, map_sub]
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [hq x hx, sub_self, smul_zero]
  have hhs : ∀ y ∈ s, h (ℓ y) = y - q y := by
    intro y hy
    simp only [h]
    rw [Finset.sum_eq_single y]
    · rw [Lagrange.eval_basis_self hinj hy, one_smul]
    · intro x _ hxy
      rw [Lagrange.eval_basis_of_ne hxy hy, zero_smul]
    · intro hy'
      exact absurd hy hy'
  refine ⟨fun x => x + h (ℓ x), fun y => y - h (ℓ y), ?_, ?_, ?_, ?_, ?_⟩
  · exact contDiff_id.add (hh.comp ℓ.contDiff)
  · exact contDiff_id.sub (hh.comp ℓ.contDiff)
  · intro x
    simp [map_add, hℓh]
  · intro y
    simp [map_sub, hℓh]
  · intro y hy
    simp only
    rw [hq y hy, hhs y hy]
    abel

/-- In a space of dimension at least 1 there is a continuous linear function, not zero, that
takes different values at different points of a given finite set. -/
theorem exists_clm_injOn [FiniteDimensional ℝ E] [Nontrivial E] (s : Finset E) :
    ∃ ℓ : E →L[ℝ] ℝ, ℓ ≠ 0 ∧ InjOn ℓ (s : Set E) := by
  classical
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E)
  let T : Finset E :=
    insert v₀ (((s ×ˢ s).filter fun p => p.1 ≠ p.2).image fun p => p.1 - p.2)
  have hT : ∀ w ∈ T, w ≠ 0 := by
    intro w hw
    rcases Finset.mem_insert.1 hw with rfl | hw
    · exact hv₀
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hw
      exact sub_ne_zero.2 (Finset.mem_filter.1 hp).2
  obtain ⟨φ, hφ⟩ := exists_dual_forall_ne_zero T hT
  let ℓ : E →L[ℝ] ℝ := LinearMap.toContinuousLinearMap φ
  have hℓ : ∀ x, ℓ x = φ x := fun x => rfl
  refine ⟨ℓ, fun h0 => hφ v₀ (Finset.mem_insert_self _ _) ?_, ?_⟩
  · rw [← hℓ, h0]
    rfl
  · intro x hx y hy hxy
    by_contra hne
    have hmem : x - y ∈ T := by
      refine Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨(x, y), ?_, rfl⟩)
      exact Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hx, hy⟩, hne⟩
    refine hφ _ hmem ?_
    rw [map_sub, ← hℓ, ← hℓ, hxy, sub_self]

end Image

section Sphere

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **A round sphere is a submanifold.** Let `V` be a linear subspace of dimension `d + 1`. The
sphere of radius `R > 0` in `V`, centred at the origin, is a real-analytic submanifold of
dimension `d` in the sense of `IsSubmanifold`.

Near a point `p` of the sphere, with `e = p / R`, the chart is `x ↦ x + (‖x‖² - R² - ⟪x, e⟫) • e`
on the half-space `⟪x, e⟫ > 0`. It replaces the coordinate of `x` along `e` by `‖x‖² - R²`,
which vanishes exactly on the sphere. -/
theorem isSubmanifold_sphere_inter (V : Submodule ℝ E) {d : ℕ} (hV : finrank ℝ V = d + 1) {R : ℝ}
    (hR : 0 < R) : IsSubmanifold ω d (sphere (0 : E) R ∩ V) := by
  refine ⟨isClosed_sphere.inter V.isClosed_of_finiteDimensional, fun p hp => ?_⟩
  obtain ⟨hpS, hpV⟩ := hp
  have hpn : ‖p‖ = R := by simpa using hpS
  set e : E := R⁻¹ • p with he
  have hen : ‖e‖ = 1 := by
    rw [he, norm_smul, norm_inv, Real.norm_of_nonneg hR.le, hpn, inv_mul_cancel₀ hR.ne']
  have heV : e ∈ V := V.smul_mem _ hpV
  have hee : ⟪e, e⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hen, one_pow]
  have he0 : e ≠ 0 := fun h => by simp [h] at hen
  let c : E → ℝ := fun x => ‖x‖ ^ 2 - R ^ 2 - ⟪x, e⟫
  let φ : E → E := fun x => x + c x • e
  let ρ : E → ℝ := fun y => ⟪y, e⟫ + R ^ 2 - ‖y‖ ^ 2 + ⟪y, e⟫ ^ 2
  let ψ : E → E := fun y => y + (√(ρ y) - ⟪y, e⟫) • e
  let U : Set E := {x | 0 < ⟪x, e⟫}
  have h1 : ∀ x, ⟪φ x, e⟫ = ‖x‖ ^ 2 - R ^ 2 := by
    intro x
    simp only [φ, c]
    rw [inner_add_left, real_inner_smul_left, hee]
    ring
  have h2 : ∀ x, ‖φ x‖ ^ 2 = ‖x‖ ^ 2 + 2 * (c x * ⟪x, e⟫) + c x ^ 2 := by
    intro x
    simp only [φ]
    rw [norm_add_sq_real, real_inner_smul_right, norm_smul, hen, mul_one, Real.norm_eq_abs,
      sq_abs]
  have h3 : ∀ x, ρ (φ x) = ⟪x, e⟫ ^ 2 := by
    intro x
    simp only [ρ]
    rw [h1, h2]
    simp only [c]
    ring
  have hφ : ContDiff ℝ ω φ := by
    have hc : ContDiff ℝ ω c :=
      ((contDiff_norm_sq ℝ).sub contDiff_const).sub (contDiff_id.inner ℝ contDiff_const)
    exact contDiff_id.add (hc.smul contDiff_const)
  have hρ : ContDiff ℝ ω ρ :=
    (((contDiff_id.inner ℝ contDiff_const).add contDiff_const).sub (contDiff_norm_sq ℝ)).add
      ((contDiff_id.inner ℝ contDiff_const).pow 2)
  have hUopen : IsOpen U := isOpen_lt continuous_const (continuous_id.inner continuous_const)
  have hψ : ContDiffOn ℝ ω ψ (φ '' U) := by
    have hsqrt : ContDiffOn ℝ ω (fun y => √(ρ y)) (φ '' U) := by
      refine hρ.contDiffOn.sqrt ?_
      rintro _ ⟨x, hx, rfl⟩
      rw [h3]
      exact (pow_pos hx 2).ne'
    exact contDiffOn_id.add
      ((hsqrt.sub (contDiff_id.inner ℝ contDiff_const).contDiffOn).smul contDiffOn_const)
  have hψφ : ∀ x ∈ U, ψ (φ x) = x := by
    intro x hx
    have hx' : 0 < ⟪x, e⟫ := hx
    simp only [ψ]
    rw [h3, Real.sqrt_sq hx'.le, h1]
    simp only [φ, c]
    module
  have hAdir : finrank ℝ ((ℝ ∙ e)ᗮ ⊓ V : Submodule ℝ E) = d := by
    have hle : (ℝ ∙ e) ≤ V := (Submodule.span_singleton_le_iff_mem e V).2 heV
    have h := Submodule.finrank_add_inf_finrank_orthogonal hle
    rw [finrank_span_singleton he0, hV] at h
    omega
  refine ⟨U, φ, ψ, ((ℝ ∙ e)ᗮ ⊓ V : Submodule ℝ E).toAffineSubspace, hUopen, ?_, hφ.contDiffOn,
    hψ, hψφ, ?_, ?_⟩
  · show 0 < ⟪p, e⟫
    rw [he, real_inner_smul_right, real_inner_self_eq_norm_sq, hpn]
    positivity
  · rw [Submodule.toAffineSubspace_direction]
    exact hAdir
  · ext y
    simp only [mem_image, mem_inter_iff, mem_sphere_iff_norm, sub_zero, SetLike.mem_coe,
      Submodule.mem_toAffineSubspace, Submodule.mem_inf,
      Submodule.mem_orthogonal_singleton_iff_inner_left]
    constructor
    · rintro ⟨x, ⟨⟨hxn, hxV⟩, hxU⟩, rfl⟩
      refine ⟨⟨?_, V.add_mem hxV (V.smul_mem _ heV)⟩, x, hxU, rfl⟩
      rw [h1, hxn]
      ring
    · rintro ⟨⟨hy0, hyV⟩, x, hxU, rfl⟩
      refine ⟨x, ⟨⟨?_, ?_⟩, hxU⟩, rfl⟩
      · rw [h1] at hy0
        have hsq : ‖x‖ ^ 2 = R ^ 2 := by linarith
        exact (pow_left_inj₀ (norm_nonneg x) hR.le two_ne_zero).1 hsq
      · exact (V.add_mem_iff_left (V.smul_mem _ heV)).1 hyV

/-- The compact class with nothing bounded: the compact real-analytic submanifolds of dimension
`d`. Nothing limits their volume or how sharply they bend. -/
def compactSubmanifolds (d : ℕ) : Set (Set E) :=
  {M | IsCompact M ∧ IsSubmanifold ω d M}

/-- **Every finite sample lies on a compact manifold of any chosen dimension.** Let `1 ≤ d < D`,
where `D` is the dimension of the space. Every finite set of points lies on a compact
real-analytic submanifold of dimension `d`.

The manifold is a round sphere of dimension `d`, moved by a real-analytic change of coordinates
of the whole space. The proof picks a linear function `ℓ` that takes different values at
different sample points, finds on a large sphere a point with the same value of `ℓ` as each
sample point, and applies the shear of `exists_shear`, which carries those points of the sphere
to the sample points. -/
theorem exists_compactSubmanifold_through_finite {d : ℕ} (hd : 1 ≤ d) (hdD : d < finrank ℝ E)
    {S : Set E} (hS : S.Finite) : ∃ M ∈ compactSubmanifolds (E := E) d, S ⊆ M := by
  classical
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  let s : Finset E := hS.toFinset
  obtain ⟨ℓ, hℓ0, hinj⟩ := exists_clm_injOn s
  -- the vector that represents `ℓ`
  let a : E := (InnerProductSpace.toDual ℝ E).symm ℓ
  have ha : ∀ x, ⟪a, x⟫ = ℓ x := fun x => InnerProductSpace.toDual_symm_apply
  have ha0 : a ≠ 0 := by
    intro h
    apply hℓ0
    ext x
    rw [← ha x, h, inner_zero_left]
    rfl
  have hna : 0 < ‖a‖ := norm_pos_iff.2 ha0
  -- an orthonormal basis whose first vector points along `a`
  let ι := Fin (d + 1) ⊕ Fin (finrank ℝ E - (d + 1))
  have hcard : finrank ℝ E = Fintype.card ι := by
    simp only [ι, Fintype.card_sum, Fintype.card_fin]
    omega
  obtain ⟨e₀, he₀def⟩ : ∃ e₀ : E, e₀ = ‖a‖⁻¹ • a := ⟨_, rfl⟩
  have he₀ : ‖e₀‖ = 1 := by
    rw [he₀def, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hna.ne']
  let i₀ : ι := Sum.inl 0
  have hv : Orthonormal ℝ (({i₀} : Set ι).domRestrict fun _ : ι => e₀) := by
    rw [orthonormal_iff_ite]
    intro i j
    have hij : i = j := Subsingleton.elim i j
    simp [hij, Set.domRestrict, he₀]
  obtain ⟨b, hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq hcard
  have hb₀ : b i₀ = e₀ := hb i₀ rfl
  obtain ⟨w, hwdef⟩ : ∃ w : E, w = b (Sum.inl (Fin.last d)) := ⟨_, rfl⟩
  have hw1 : ‖w‖ = 1 := by
    rw [hwdef]
    exact b.orthonormal.1 _
  have he₀w : ⟪e₀, w⟫ = 0 := by
    rw [← hb₀, hwdef]
    refine b.orthonormal.2 ?_
    intro h
    have h' : (0 : Fin (d + 1)) = Fin.last d := Sum.inl_injective h
    have h'' := congrArg Fin.val h'
    simp at h''
    omega
  let V : Submodule ℝ E := Submodule.span ℝ (range fun j : Fin (d + 1) => b (Sum.inl j))
  have hV : finrank ℝ V = d + 1 := by
    have hli : LinearIndependent ℝ (fun j : Fin (d + 1) => b (Sum.inl j)) :=
      b.orthonormal.linearIndependent.comp _ Sum.inl_injective
    rw [finrank_span_eq_card hli, Fintype.card_fin]
  have he₀V : e₀ ∈ V := by
    rw [← hb₀]
    exact Submodule.subset_span ⟨0, rfl⟩
  have hwV : w ∈ V := by
    rw [hwdef]
    exact Submodule.subset_span ⟨Fin.last d, rfl⟩
  -- the points of the sphere that the shear will carry to the sample points
  let τ : E → ℝ := fun y => ℓ y / ‖a‖
  let R : ℝ := 1 + ∑ y ∈ s, |τ y|
  have hsum : 0 ≤ ∑ y ∈ s, |τ y| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hR : 0 < R := by positivity
  have hτR : ∀ y ∈ s, τ y ^ 2 ≤ R ^ 2 := by
    intro y hy
    have h1 : |τ y| ≤ ∑ z ∈ s, |τ z| := Finset.single_le_sum (fun z _ => abs_nonneg (τ z)) hy
    have h2 : |τ y| ≤ R := by
      simp only [R]
      linarith
    rw [← sq_abs (τ y)]
    exact pow_le_pow_left₀ (abs_nonneg _) h2 2
  let q : E → E := fun y => τ y • e₀ + √(R ^ 2 - τ y ^ 2) • w
  have hqV : ∀ y, q y ∈ V := fun y => V.add_mem (V.smul_mem _ he₀V) (V.smul_mem _ hwV)
  have hae₀ : ⟪a, e₀⟫ = ‖a‖ := by
    rw [he₀def, real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
  have haw : ⟪a, w⟫ = 0 := by
    have hae : a = ‖a‖ • e₀ := by
      rw [he₀def, smul_smul, mul_inv_cancel₀ hna.ne', one_smul]
    rw [hae, real_inner_smul_left, he₀w, mul_zero]
  have hqℓ : ∀ y, ℓ (q y) = ℓ y := by
    intro y
    rw [← ha (q y)]
    simp only [q]
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hae₀, haw, mul_zero,
      add_zero]
    simp only [τ]
    field_simp
  have hqn : ∀ y ∈ s, ‖q y‖ = R := by
    intro y hy
    have h1 : ‖τ y • e₀‖ ^ 2 = τ y ^ 2 := by
      rw [norm_smul, he₀, mul_one, Real.norm_eq_abs, sq_abs]
    have h2 : ‖√(R ^ 2 - τ y ^ 2) • w‖ ^ 2 = R ^ 2 - τ y ^ 2 := by
      rw [norm_smul, hw1, mul_one, Real.norm_eq_abs, sq_abs,
        Real.sq_sqrt (sub_nonneg.2 (hτR y hy))]
    have h3 : ⟪τ y • e₀, √(R ^ 2 - τ y ^ 2) • w⟫ = 0 := by
      rw [real_inner_smul_left, real_inner_smul_right, he₀w, mul_zero, mul_zero]
    have hsq : ‖q y‖ ^ 2 = R ^ 2 := by
      simp only [q]
      rw [norm_add_sq_real, h1, h2, h3]
      ring
    exact (pow_left_inj₀ (norm_nonneg _) hR.le two_ne_zero).1 hsq
  obtain ⟨Φ, Ψ, hΦ, hΨ, hΨΦ, hΦΨ, hΦq⟩ := exists_shear ℓ s q (fun y _ => hqℓ y) hinj
  refine ⟨Φ '' (sphere (0 : E) R ∩ V), ⟨?_, ?_⟩, ?_⟩
  · exact ((isCompact_sphere (0 : E) R).inter_right V.isClosed_of_finiteDimensional).image
      hΦ.continuous
  · exact (isSubmanifold_sphere_inter V hV hR).image hΦ hΨ hΨΦ hΦΨ
  · intro y hy
    have hy' : y ∈ s := hS.mem_toFinset.2 hy
    exact ⟨q y, ⟨by simpa using hqn y hy', hqV y⟩, hΦq y hy'⟩

end Sphere

/-! ### What follows for any class that holds every finite set

The results for the class with nothing bounded use one property of the class: every finite set of
points lies on a member. -/

section Hosts

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Near every distribution.** Let every finite set lie on a member of the class `𝓜`. Then
every finite measure satisfies the hypothesis for `𝓜` at every distance `ε > 0` and every stray
mass `δ > 0`. -/
theorem hypothesis_of_forall_finite_subset {𝓜 : Set (Set E)}
    (h𝓜 : ∀ S : Set E, S.Finite → ∃ M ∈ 𝓜, S ⊆ M) (μ : Measure E) [IsFiniteMeasure μ] {ε δ : ℝ}
    (hε : 0 < ε) (hδ : 0 < δ) : Hypothesis 𝓜 μ ε δ := by
  obtain ⟨K, -, hK, hμK⟩ := MeasurableSet.univ.exists_isCompact_lt_add (μ := μ)
    (measure_ne_top μ univ) (ENNReal.ofReal_pos.2 hδ).ne'
  obtain ⟨t, -, ht, hKt⟩ := hK.finite_cover_balls hε
  obtain ⟨M, hM, htM⟩ := h𝓜 t ht
  refine ⟨M, hM, ?_⟩
  have hsub : K ⊆ cthickening ε M := by
    intro x hx
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (hKt hx)
    exact thickening_subset_cthickening ε _ (mem_thickening_iff.2 ⟨y, htM hy, hxy⟩)
  calc μ (cthickening ε M)ᶜ ≤ μ Kᶜ := measure_mono (compl_subset_compl.2 hsub)
    _ = μ univ - μ K := measure_compl hK.measurableSet (measure_ne_top μ K)
    _ ≤ ENNReal.ofReal δ := by
        rw [tsub_le_iff_left]
        exact hμK.le

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
/-- **For bounded data no stray mass is needed.** Let every finite set lie on a member of `𝓜`.
If all of the mass of `μ` sits on a compact set, then for every `ε > 0` some member of `𝓜` has
all of the mass within `ε` of it. -/
theorem hypothesis_of_forall_finite_subset_of_compact {𝓜 : Set (Set E)}
    (h𝓜 : ∀ S : Set E, S.Finite → ∃ M ∈ 𝓜, S ⊆ M) (μ : Measure E) {K : Set E} (hK : IsCompact K)
    (hμ : OnSet μ K) {ε : ℝ} (hε : 0 < ε) : Hypothesis 𝓜 μ ε 0 := by
  obtain ⟨t, -, ht, hKt⟩ := hK.finite_cover_balls hε
  obtain ⟨M, hM, htM⟩ := h𝓜 t ht
  refine ⟨M, hM, ?_⟩
  have hsub : K ⊆ cthickening ε M := by
    intro x hx
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (hKt hx)
    exact thickening_subset_cthickening ε _ (mem_thickening_iff.2 ⟨y, htM hy, hxy⟩)
  rw [NearSet, ENNReal.ofReal_zero]
  exact (measure_mono (compl_subset_compl.2 hsub)).trans hμ.le

/-- **No test can refute the exact reading for such a class.** Let every finite set lie on a
member of `𝓜`, and let `R` be the set of samples of size `n` on which a test rejects. Suppose the
test rejects with probability at most `α` whenever the distribution sits on a member of `𝓜`.
Then it rejects with probability at most `α` for every distribution. -/
theorem no_refutation_of_forall_finite_subset {𝓜 : Set (Set E)}
    (h𝓜 : ∀ S : Set E, S.Finite → ∃ M ∈ 𝓜, S ⊆ M) {n : ℕ} {R : Set (Fin n → E)}
    (hR : MeasurableSet R) {α : ℝ}
    (h : ∀ μ : Measure E, IsProbabilityMeasure μ → (∃ M ∈ 𝓜, OnSet μ M) → (iid μ n).real R ≤ α)
    (ν : Measure E) [IsProbabilityMeasure ν] : (iid ν n).real R ≤ α := by
  refine reject_le_of_empirical hR (fun m Y hm => ?_) ν
  obtain ⟨M, hM, hsub⟩ := h𝓜 _ (finite_range Y)
  exact h (empirical Y) (empirical_isProbabilityMeasure hm Y)
    ⟨M, hM, measure_mono_null (compl_subset_compl.2 hsub) (onSet_empirical Y)⟩

end Hosts

/-! ### The compact class -/

section CompactClass

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **The hypothesis for compact manifolds, with nothing bounded, holds for every
distribution.** Let `1 ≤ d < D`. Every finite measure has all but `δ` of its mass within `ε` of a
compact real-analytic submanifold of dimension `d`, for every `ε > 0` and `δ > 0`. -/
theorem hypothesis_compactSubmanifolds {d : ℕ} (hd : 1 ≤ d) (hdD : d < finrank ℝ E)
    (μ : Measure E) [IsFiniteMeasure μ] {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    Hypothesis (compactSubmanifolds d) μ ε δ :=
  hypothesis_of_forall_finite_subset
    (fun _ hS => exists_compactSubmanifold_through_finite hd hdD hS) μ hε hδ

omit [BorelSpace E] in
/-- For data in a bounded region no stray mass is needed. -/
theorem hypothesis_compactSubmanifolds_of_compact {d : ℕ} (hd : 1 ≤ d) (hdD : d < finrank ℝ E)
    (μ : Measure E) {K : Set E} (hK : IsCompact K) (hμ : OnSet μ K) {ε : ℝ} (hε : 0 < ε) :
    Hypothesis (compactSubmanifolds d) μ ε 0 :=
  hypothesis_of_forall_finite_subset_of_compact
    (fun _ hS => exists_compactSubmanifold_through_finite hd hdD hS) μ hK hμ hε

omit [BorelSpace E] in
/-- **A distribution with finitely many values sits on a compact manifold** of any dimension `d`
with `1 ≤ d < D`. -/
theorem onSet_compactSubmanifold_of_finite {d : ℕ} (hd : 1 ≤ d) (hdD : d < finrank ℝ E)
    (μ : Measure E) {S : Set E} (hS : S.Finite) (hμ : OnSet μ S) :
    ∃ M ∈ compactSubmanifolds (E := E) d, OnSet μ M := by
  obtain ⟨M, hM, hSM⟩ := exists_compactSubmanifold_through_finite hd hdD hS
  exact ⟨M, hM, measure_mono_null (compl_subset_compl.2 hSM) hμ⟩

/-- **No test can refute the exact reading for compact manifolds when nothing is bounded.** Let
`1 ≤ d < D`, and let `R` be the set of samples of size `n` on which a test rejects. Suppose the
test rejects with probability at most `α` whenever the distribution sits on a compact
real-analytic submanifold of dimension `d`. Then it rejects with probability at most `α` for
every distribution, at every sample size. -/
theorem no_refutation_exact_compact {d : ℕ} (hd : 1 ≤ d) (hdD : d < finrank ℝ E) {n : ℕ}
    {R : Set (Fin n → E)} (hR : MeasurableSet R) {α : ℝ}
    (h : ∀ μ : Measure E, IsProbabilityMeasure μ →
      (∃ M ∈ compactSubmanifolds (E := E) d, OnSet μ M) → (iid μ n).real R ≤ α)
    (ν : Measure E) [IsProbabilityMeasure ν] : (iid ν n).real R ≤ α :=
  no_refutation_of_forall_finite_subset
    (fun _ hS => exists_compactSubmanifold_through_finite hd hdD hS) hR h ν

/-- **At distance zero the compact class fails for every distribution with a density**, whatever
stray mass `δ < 1` is allowed. A probability distribution that gives mass zero to sets of volume
zero gives mass zero to every submanifold of dimension below that of the space. -/
theorem not_hypothesis_compactSubmanifolds_dist_zero (vol : Measure E) [vol.IsAddHaarMeasure]
    {μ : Measure E} [IsProbabilityMeasure μ] (hμ : μ ≪ vol) {d : ℕ} (hdD : d < finrank ℝ E)
    {δ : ℝ} (hδ : δ < 1) : ¬ Hypothesis (compactSubmanifolds d) μ 0 δ := by
  rintro ⟨M, ⟨hMc, hM⟩, hnear⟩
  have hclosed : IsClosed M := hM.1
  have h0 : μ M = 0 :=
    measure_eq_zero_of_locallyLowerDim vol hμ (hM.locallyLowerDim (by simp) hdD)
  have h1 : μ Mᶜ = 1 := by
    rw [measure_compl hclosed.measurableSet (measure_ne_top _ _), h0, measure_univ, tsub_zero]
  rw [NearSet, cthickening_zero, hclosed.closure_eq, h1] at hnear
  have hlt : ENNReal.ofReal δ < 1 := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff one_pos).2 hδ
  exact absurd hnear (not_le.2 hlt)

end CompactClass

end ManifoldHypothesis

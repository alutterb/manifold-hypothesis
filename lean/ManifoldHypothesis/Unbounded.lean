module

public import ManifoldHypothesis.Defs

/-!
# With nothing bounded, the hypothesis holds for everything

Four facts, each about a class of sets with no limit on size or bending.

1. `exists_graphCurve_through_finite`: every finite sample in a space of dimension at least 1 lies
   exactly on a smooth curve that is a graph over a line.
2. `exists_affineSubspace_through`: any `n + 1` points lie in a flat (an affine subspace) of
   dimension at most `n`. So a class of flat pieces of dimension `n` or more also contains every
   sample of `n + 1` points, with no bending at all.
3. `hypothesis_graphCurves`: every finite measure, for every distance `ε > 0` and every stray mass
   `δ > 0`, has all but `δ` of its mass within `ε` of such a curve. When the mass sits on a
   compact set no stray mass is needed (`hypothesis_graphCurves_of_compact`), and when it sits on
   a finite set the distance can be zero as well (`onSet_graphCurve_of_finite`).
4. `length_ge_of_near_separated`: what the fit costs. A stretch of curve that comes within `ε`
   of each of `m + 1` points, any two of them at least `s` apart, has length at least
   `m * (s - 2 * ε)`. So a bound on the length of the stretch is enough to make the hypothesis
   fail for some samples. A graph curve as a whole is infinitely long
   (`IsGraphCurve.eVariationOn_eq_top`).
-/

@[expose] public section

open Set Metric MeasureTheory
open scoped ENNReal

namespace ManifoldHypothesis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- For finitely many nonzero vectors there is a linear function that vanishes on none of them.
A vector space over the reals is not a finite union of proper subspaces. -/
theorem exists_dual_forall_ne_zero (T : Finset E) (hT : ∀ w ∈ T, w ≠ 0) :
    ∃ φ : Module.Dual ℝ E, ∀ w ∈ T, φ w ≠ 0 := by
  classical
  let s : Finset (Subspace ℝ (Module.Dual ℝ E)) :=
    T.image fun w => LinearMap.ker (Module.Dual.eval ℝ E w)
  have hs : ⊤ ∉ s := by
    intro h
    obtain ⟨w, hw, hker⟩ := Finset.mem_image.1 h
    apply hT w hw
    rw [← Module.forall_dual_apply_eq_zero_iff ℝ]
    intro φ
    have hφ : φ ∈ LinearMap.ker (Module.Dual.eval ℝ E w) := by rw [hker]; trivial
    simpa using hφ
  obtain ⟨φ, hφ⟩ :=
    (Set.ne_univ_iff_exists_notMem _).1 (Subspace.biUnion_ne_univ_of_top_notMem hs)
  refine ⟨φ, fun w hw h0 => hφ ?_⟩
  simp only [Set.mem_iUnion]
  exact ⟨_, Finset.mem_image_of_mem _ hw, by simpa using h0⟩

/-- **Every finite sample lies on a smooth curve.** In a space of dimension at least 1, every
finite set of points lies on the image of a smooth curve that is a graph over a line.

The proof picks a linear function `ℓ` that takes different values at different sample points,
uses those values as the times at which the curve visits the points, and joins the points by
polynomial interpolation. Adding a multiple of a fixed vector then makes `ℓ (γ t) = t`. -/
theorem exists_graphCurve_through_finite [FiniteDimensional ℝ E] [Nontrivial E] {S : Set E}
    (hS : S.Finite) : ∃ γ : ℝ → E, IsGraphCurve γ ∧ S ⊆ range γ := by
  classical
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E)
  let s : Finset E := hS.toFinset
  -- The differences of distinct sample points, and one more nonzero vector.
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
  -- `ℓ` separates the sample points.
  have hinj : Set.InjOn ℓ (s : Set E) := by
    intro x hx y hy hxy
    by_contra hne
    have hmem : x - y ∈ T := by
      refine Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨(x, y), ?_, rfl⟩)
      exact Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hx, hy⟩, hne⟩
    refine hφ _ hmem ?_
    rw [map_sub, ← hℓ, ← hℓ, hxy, sub_self]
  -- A vector on which `ℓ` is 1.
  let u : E := (φ v₀)⁻¹ • v₀
  have hu : ℓ u = 1 := by
    have h0 : φ v₀ ≠ 0 := hφ v₀ (Finset.mem_insert_self _ _)
    simp [u, hℓ, h0]
  -- The interpolating curve `c` visits the point `x` at time `ℓ x`.
  let c : ℝ → E := fun t => ∑ x ∈ s, (Lagrange.basis s ℓ x).eval t • x
  -- Correct it along `u` so that `ℓ` reads the time back.
  let γ : ℝ → E := fun t => c t + (t - ℓ (c t)) • u
  have hc : ContDiff ℝ ⊤ c := by
    refine ContDiff.sum fun x _ => ContDiff.smul ?_ contDiff_const
    simpa using (Lagrange.basis s ℓ x).contDiff_aeval (𝕜 := ℝ) ⊤
  have hcs : ∀ y ∈ s, c (ℓ y) = y := by
    intro y hy
    simp only [c]
    rw [Finset.sum_eq_single y]
    · rw [Lagrange.eval_basis_self hinj hy, one_smul]
    · intro x _ hxy
      rw [Lagrange.eval_basis_of_ne hxy hy, zero_smul]
    · intro h
      exact absurd hy h
  refine ⟨γ, ⟨?_, ℓ, ?_⟩, ?_⟩
  · exact hc.add ((contDiff_id.sub (ℓ.contDiff.comp hc)).smul contDiff_const)
  · intro t
    simp [γ, map_add, map_smul, hu]
  · intro y hy
    have hy' : y ∈ s := hS.mem_toFinset.2 hy
    exact ⟨ℓ y, by simp [γ, hcs y hy']⟩

/-- **A flat through few points.** Any `n + 1` points lie in an affine subspace of dimension at
most `n`. -/
theorem exists_affineSubspace_through {n : ℕ} (p : Fin (n + 1) → E) :
    ∃ A : AffineSubspace ℝ E, (∀ i, p i ∈ A) ∧ Module.finrank ℝ A.direction ≤ n :=
  ⟨affineSpan ℝ (range p), fun i => subset_affineSpan ℝ _ (mem_range_self i), by
    rw [direction_affineSpan]
    exact finrank_vectorSpan_range_le ℝ p (by simp)⟩

section Measure

variable [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]

/-- **Every distribution is near a smooth curve.** For every finite measure `μ` on a space of
dimension at least 1, every `ε > 0` and every `δ > 0`, there is a smooth curve that is a graph
over a line such that the points at distance `ε` or more from the curve have mass at most `δ`.
Nothing is assumed about `μ` beyond finite total mass.

The proof takes a compact set that holds all but `δ` of the mass, covers it by finitely many balls
of radius `ε`, and runs the curve of `exists_graphCurve_through_finite` through their centres. -/
theorem exists_graphCurve_near_measure (μ : Measure E) [IsFiniteMeasure μ] {ε : ℝ} (hε : 0 < ε)
    {δ : ℝ≥0∞} (hδ : δ ≠ 0) :
    ∃ γ : ℝ → E, IsGraphCurve γ ∧ μ (thickening ε (range γ))ᶜ ≤ δ := by
  obtain ⟨K, -, hK, hμK⟩ :=
    MeasurableSet.univ.exists_isCompact_lt_add (μ := μ) (measure_ne_top μ univ) hδ
  obtain ⟨t, -, ht, hKt⟩ := hK.finite_cover_balls hε
  obtain ⟨γ, hγ, htγ⟩ := exists_graphCurve_through_finite ht
  refine ⟨γ, hγ, ?_⟩
  have hsub : K ⊆ thickening ε (range γ) := by
    intro x hx
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (hKt hx)
    exact mem_thickening_iff.2 ⟨y, htγ hy, hxy⟩
  calc μ (thickening ε (range γ))ᶜ ≤ μ Kᶜ := measure_mono (compl_subset_compl.2 hsub)
    _ = μ univ - μ K := measure_compl hK.measurableSet (measure_ne_top μ K)
    _ ≤ δ := by
        rw [tsub_le_iff_left]
        exact hμK.le

/-- **The unbounded hypothesis holds for every distribution.** For the class of smooth curves that
are graphs over a line, every finite measure satisfies the manifold hypothesis at every distance
`ε > 0` and every stray mass `δ > 0`. -/
theorem hypothesis_graphCurves (μ : Measure E) [IsFiniteMeasure μ] {ε δ : ℝ} (hε : 0 < ε)
    (hδ : 0 < δ) : Hypothesis graphCurves μ ε δ := by
  obtain ⟨γ, hγ, hμ⟩ :=
    exists_graphCurve_near_measure μ hε (ENNReal.ofReal_pos.2 hδ).ne'
  refine ⟨range γ, ⟨γ, hγ, rfl⟩, ?_⟩
  exact (measure_mono (compl_subset_compl.2 (thickening_subset_cthickening ε _))).trans hμ

omit [BorelSpace E] in
/-- **For bounded data no stray mass is needed.** If all of the mass of `μ` sits on a compact set,
then for every `ε > 0` some smooth curve that is a graph over a line has all of the mass within
`ε` of it. -/
theorem hypothesis_graphCurves_of_compact (μ : Measure E) {K : Set E} (hK : IsCompact K)
    (hμ : OnSet μ K) {ε : ℝ} (hε : 0 < ε) : Hypothesis graphCurves μ ε 0 := by
  obtain ⟨t, -, ht, hKt⟩ := hK.finite_cover_balls hε
  obtain ⟨γ, hγ, htγ⟩ := exists_graphCurve_through_finite ht
  refine ⟨range γ, ⟨γ, hγ, rfl⟩, ?_⟩
  have hsub : K ⊆ cthickening ε (range γ) := by
    intro x hx
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (hKt hx)
    exact thickening_subset_cthickening ε _ (mem_thickening_iff.2 ⟨y, htγ hy, hxy⟩)
  rw [NearSet, ENNReal.ofReal_zero]
  exact (measure_mono (compl_subset_compl.2 hsub)).trans hμ.le

omit [BorelSpace E] in
/-- **A distribution with finitely many values sits on a smooth curve.** If all of the mass of `μ`
sits on a finite set, it sits on the image of a curve that is a graph over a line. -/
theorem onSet_graphCurve_of_finite (μ : Measure E) {S : Set E} (hS : S.Finite) (hμ : OnSet μ S) :
    ∃ γ : ℝ → E, IsGraphCurve γ ∧ OnSet μ (range γ) := by
  obtain ⟨γ, hγ, hSγ⟩ := exists_graphCurve_through_finite hS
  exact ⟨γ, hγ, measure_mono_null (compl_subset_compl.2 hSγ) hμ⟩

end Measure

/-- **What fitting costs.** Let `γ` be any curve, with no assumption of smoothness, and `T` a set
of times. Let `P` be finitely many points, any two of them at least `s` apart, such that the curve
comes within `ε` of each at some time in `T`. Then the part of the curve traced at the times in
`T` has length at least `(number of points - 1) * (s - 2 * ε)`.

The length is `eVariationOn γ T`: the supremum, over finite increasing lists of times in `T`, of
the summed distances between consecutive points of the curve. -/
theorem length_ge_of_near_separated {F : Type*} [PseudoMetricSpace F] (γ : ℝ → F) (T : Set ℝ)
    (P : Finset F) {ε s : ℝ} (hnear : ∀ p ∈ P, ∃ t ∈ T, dist (γ t) p ≤ ε)
    (hsep : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → s ≤ dist p q) :
    ENNReal.ofReal (((P.card - 1 : ℕ) : ℝ) * (s - 2 * ε)) ≤ eVariationOn γ T := by
  classical
  rcases le_or_gt (s - 2 * ε) 0 with h | h
  · rw [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) h)]
    exact zero_le
  -- A time at which the curve is near each point. Different points get different times.
  choose! t htT ht using hnear
  have htinj : Set.InjOn t (P : Set F) := by
    intro p hp q hq hpq
    by_contra hne
    have h1 := hsep p hp q hq hne
    have h2 : dist p q ≤ ε + ε := by
      calc dist p q ≤ dist p (γ (t p)) + dist (γ (t p)) q := dist_triangle _ _ _
        _ ≤ ε + ε := by
            gcongr
            · rw [dist_comm]; exact ht p hp
            · rw [hpq]; exact ht q hq
    linarith
  set m := P.card - 1 with hm
  rcases Nat.eq_zero_or_pos P.card with h0 | hpos
  · simp [hm, h0]
  -- List the times in increasing order.
  have hcard : (P.image t).card = m + 1 := by
    rw [Finset.card_image_of_injOn htinj]; omega
  let e := (P.image t).orderEmbOfFin hcard
  let u : ℕ → ℝ := fun i => e ⟨min i m, by omega⟩
  have hu : Monotone u := by
    intro i j hij
    refine e.monotone ?_
    simp only [Fin.mk_le_mk]
    omega
  have hmem : ∀ j, u j ∈ P.image t := fun j => Finset.orderEmbOfFin_mem _ hcard _
  have huT : ∀ j, u j ∈ T := fun j => by
    obtain ⟨p, hp, hpu⟩ := Finset.mem_image.1 (hmem j)
    rw [← hpu]
    exact htT p hp
  have hsum := eVariationOn.sum_le (f := γ) (s := T) (n := m) hu huT
  refine le_trans ?_ hsum
  -- Between consecutive times the curve travels at least `s - 2 * ε`.
  have hterm : ∀ i ∈ Finset.range m,
      ENNReal.ofReal (s - 2 * ε) ≤ edist (γ (u (i + 1))) (γ (u i)) := by
    intro i hi
    have hi' : i < m := Finset.mem_range.1 hi
    obtain ⟨p, hp, hpu⟩ := Finset.mem_image.1 (hmem i)
    obtain ⟨q, hq, hqu⟩ := Finset.mem_image.1 (hmem (i + 1))
    have hne : p ≠ q := by
      rintro rfl
      have h1 : u i = u (i + 1) := by rw [← hpu, ← hqu]
      have h2 := e.injective h1
      simp only [Fin.mk.injEq] at h2
      omega
    rw [edist_dist]
    apply ENNReal.ofReal_le_ofReal
    have h1 := hsep q hq p hp (Ne.symm hne)
    have h2 := ht p hp
    have h3 := ht q hq
    rw [← hpu, ← hqu]
    have h4 := dist_triangle4 q (γ (t q)) (γ (t p)) p
    rw [dist_comm q (γ (t q))] at h4
    linarith
  calc ENNReal.ofReal ((m : ℝ) * (s - 2 * ε)) = m • ENNReal.ofReal (s - 2 * ε) := by
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, nsmul_eq_mul]
    _ = (Finset.range m).card • ENNReal.ofReal (s - 2 * ε) := by rw [Finset.card_range]
    _ ≤ ∑ i ∈ Finset.range m, edist (γ (u (i + 1))) (γ (u i)) :=
        Finset.card_nsmul_le_sum _ _ _ hterm

/-- **A length bound can be contradicted by a sample.** If the part of a curve traced at the times
in `T` has length at most `L` and comes within `ε` of each point of `P`, and any two points of `P`
are at least `s` apart, then `(number of points - 1) * (s - 2 * ε) ≤ L`. -/
theorem card_sub_one_mul_le_of_length_le {F : Type*} [PseudoMetricSpace F] (γ : ℝ → F)
    (T : Set ℝ) (P : Finset F) {ε s L : ℝ} (hL : 0 ≤ L)
    (hlen : eVariationOn γ T ≤ ENNReal.ofReal L) (hnear : ∀ p ∈ P, ∃ t ∈ T, dist (γ t) p ≤ ε)
    (hsep : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → s ≤ dist p q) :
    ((P.card - 1 : ℕ) : ℝ) * (s - 2 * ε) ≤ L :=
  (ENNReal.ofReal_le_ofReal_iff hL).1 ((length_ge_of_near_separated γ T P hnear hsep).trans hlen)

/-- **A graph curve is infinitely long.** So a bound on length has to be a bound on the part of
the curve traced over a set of times, as in `card_sub_one_mul_le_of_length_le`. -/
theorem IsGraphCurve.eVariationOn_eq_top {γ : ℝ → E} (h : IsGraphCurve γ) :
    eVariationOn γ univ = ⊤ := by
  obtain ⟨c, hc, hdist⟩ := h.exists_mul_abs_le_dist
  by_contra htop
  obtain ⟨m, hm⟩ := ENNReal.exists_nat_mul_gt (ENNReal.ofReal_pos.2 hc).ne' htop
  have hsum := eVariationOn.sum_le (f := γ) (s := univ) (n := m) (u := fun i => (i : ℝ))
    (fun i j hij => Nat.cast_le.2 hij) (fun _ => mem_univ _)
  have hterm : ∀ i ∈ Finset.range m,
      ENNReal.ofReal c ≤ edist (γ ((i + 1 : ℕ) : ℝ)) (γ (i : ℝ)) := by
    intro i _
    rw [edist_dist]
    refine ENNReal.ofReal_le_ofReal ?_
    simpa using hdist ((i + 1 : ℕ) : ℝ) (i : ℝ)
  have hle : (m : ℝ≥0∞) * ENNReal.ofReal c ≤ eVariationOn γ univ := by
    calc (m : ℝ≥0∞) * ENNReal.ofReal c = (Finset.range m).card • ENNReal.ofReal c := by
          rw [Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ i ∈ Finset.range m, edist (γ ((i + 1 : ℕ) : ℝ)) (γ (i : ℝ)) :=
          Finset.card_nsmul_le_sum _ _ _ hterm
      _ ≤ eVariationOn γ univ := hsum
  exact absurd hm (not_lt.2 hle)

end ManifoldHypothesis

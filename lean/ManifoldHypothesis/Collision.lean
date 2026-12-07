module

public import ManifoldHypothesis.ClassSize

/-!
# About `√N` samples are enough for the two conditions of `ClassSize.lean`

`sq_ge_of_covered` shows that a test needs `n ^ 2 ≥ (1 - α - β) * N` samples if it rejects with
probability at most `α` every distribution that sits on a set covered by `N` balls of radius
`r`, and rejects some one distribution with probability at least `1 - β`. This file shows that
the bound is of the right order for those two conditions. The test rejects a sample when no two
of its points are within `2 * r` of each other (`collisionReject`).

1. `esymm_le_choose_mul_pow`: take `N` numbers, none negative, with sum `S`. The sum, over the
   ways of choosing `n` of them, of the product of the chosen ones is at most
   `(N choose n) * (S / N) ^ n`. This is a classical inequality, known as Maclaurin's, and
   Mathlib does not have it, so it is proved here.
2. `iid_collisionReject_le`: if all of the mass lies in `N` closed balls of radius `r`, a sample
   of `n` points has no two points within `2 * r` of each other with probability at most
   `N * (N - 1) * ⋯ * (N - n + 1) / N ^ n`. Such a sample has its points in `n` different balls,
   and by item 1 that is most likely when the balls are equally likely.
3. `descFactorial_div_pow_le_exp`: that number is at most `exp (-(n * (n - 1) / (2 * N)))`.
4. `iid_empirical_collisionReject_ge`: the test rejects, with probability at least
   `1 - n ^ 2 / K`, a pick from `K` points that are more than `2 * r` from one another.
5. `collision_test_of_sample_size`: so once `n * (n - 1) ≥ 2 * N * log (1 / α)`, the test meets
   both conditions of `sq_ge_of_covered`, for every `β > 0`.
6. `measurableSet_collisionReject_of_finiteDimensional`: in a space of finite dimension the set
   of samples on which the test rejects is measurable, as `sq_ge_of_covered` asks.

The two conditions ask less than the job of `Testing.lean`, in which a test must reject every
distribution that fails by a margin. This file says nothing about that job.
-/

@[expose] public section

open Set Metric MeasureTheory
open scoped ENNReal NNReal

namespace ManifoldHypothesis

/-! ### Sums of products are largest when the terms are equal -/

section Symmetric

/-- For `x, u ≥ 0`, the tangent line of `t ↦ t ^ (n + 1)` at `u` lies below the curve at `x`. -/
theorem tangent_le_pow_succ {x u : ℝ} (hx : 0 ≤ x) (hu : 0 ≤ u) (n : ℕ) :
    u ^ (n + 1) + ((n : ℝ) + 1) * u ^ n * (x - u) ≤ x ^ (n + 1) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have h1 := mul_le_mul_of_nonneg_left ih hx
    have h2 : 0 ≤ ((n : ℝ) + 1) * u ^ n * (x - u) ^ 2 := by positivity
    have key : x * (u ^ (n + 1) + ((n : ℝ) + 1) * u ^ n * (x - u)) =
        u ^ (n + 1 + 1) + ((n : ℝ) + 1 + 1) * u ^ (n + 1) * (x - u) +
          ((n : ℝ) + 1) * u ^ n * (x - u) ^ 2 := by ring
    have e1 : x * x ^ (n + 1) = x ^ (n + 1 + 1) := by ring
    push_cast
    linarith

/-- **Sums of products are largest when the terms are equal.** Take `N` numbers, none negative,
with sum `S`. The sum, over all ways of choosing `n` of them, of the product of the chosen ones is
at most `(N choose n) * (S / N) ^ n`, its value when all `N` numbers are equal. -/
theorem esymm_le_choose_mul_pow (s : Multiset ℝ) :
    (∀ x ∈ s, 0 ≤ x) → ∀ n : ℕ, s.esymm n ≤ (s.card.choose n : ℝ) * (s.sum / s.card) ^ n := by
  induction s using Multiset.induction_on with
  | empty =>
    intro _ n
    cases n with
    | zero => simp
    | succ n =>
      rw [Multiset.esymm_of_card_lt (by simp)]
      simp
  | cons a s ih =>
    intro hs n
    have ha : 0 ≤ a := hs a (Multiset.mem_cons_self a s)
    have hs' : ∀ x ∈ s, 0 ≤ x := fun x hx => hs x (Multiset.mem_cons_of_mem hx)
    cases n with
    | zero => simp
    | succ n =>
      have hrec : (a ::ₘ s).esymm (n + 1) = s.esymm (n + 1) + a * s.esymm n := by
        simp only [Multiset.esymm, Multiset.powersetCard_cons, Multiset.map_add, Multiset.sum_add,
          Multiset.map_map, Function.comp_def, Multiset.prod_cons, Multiset.sum_map_mul_left]
      rw [hrec, Multiset.card_cons, Multiset.sum_cons]
      have hS : 0 ≤ s.sum := Multiset.sum_nonneg hs'
      rcases Nat.eq_zero_or_pos (Multiset.card s) with h0 | hpos
      · have hs0 : s = 0 := Multiset.card_eq_zero.1 h0
        subst hs0
        cases n with
        | zero =>
          have e2 : Multiset.esymm (0 : Multiset ℝ) (0 + 1) = 0 :=
            Multiset.esymm_of_card_lt (by simp)
          rw [e2]
          simp
        | succ n =>
          have e1 : Multiset.esymm (0 : Multiset ℝ) (n + 1 + 1) = 0 :=
            Multiset.esymm_of_card_lt (by simp)
          have e2 : Multiset.esymm (0 : Multiset ℝ) (n + 1) = 0 :=
            Multiset.esymm_of_card_lt (by simp)
          rw [e1, e2, mul_zero, add_zero]
          simp only [Multiset.sum_zero, Multiset.card_zero, add_zero]
          positivity
      · have hNR : (0 : ℝ) < Multiset.card s := by exact_mod_cast hpos
        have hN0 : ((Multiset.card s : ℕ) : ℝ) ≠ 0 := hNR.ne'
        have hu0 : 0 ≤ s.sum / Multiset.card s := div_nonneg hS hNR.le
        have hx0 : 0 ≤ (a + s.sum) / ((Multiset.card s + 1 : ℕ) : ℝ) :=
          div_nonneg (add_nonneg ha hS) (Nat.cast_nonneg _)
        have hxu : (a + s.sum) / ((Multiset.card s + 1 : ℕ) : ℝ) - s.sum / Multiset.card s =
            (a - s.sum / Multiset.card s) / ((Multiset.card s : ℝ) + 1) := by
          push_cast
          field_simp
          ring
        have habs : (((Multiset.card s + 1).choose (n + 1) : ℕ) : ℝ) * ((n : ℝ) + 1) =
            ((Multiset.card s : ℝ) + 1) * ((Multiset.card s).choose n : ℕ) := by
          have := Nat.add_one_mul_choose_eq (Multiset.card s) n
          exact_mod_cast this.symm
        have hpas : (((Multiset.card s + 1).choose (n + 1) : ℕ) : ℝ) =
            ((Multiset.card s).choose n : ℕ) + ((Multiset.card s).choose (n + 1) : ℕ) := by
          exact_mod_cast Nat.choose_succ_succ (Multiset.card s) n
        have htan := tangent_le_pow_succ hx0 hu0 n
        have E1 := ih hs' (n + 1)
        have E0 := ih hs' n
        have h3 : (((Multiset.card s + 1).choose (n + 1) : ℕ) : ℝ) *
            (((n : ℝ) + 1) * (s.sum / Multiset.card s) ^ n *
              ((a + s.sum) / ((Multiset.card s + 1 : ℕ) : ℝ) - s.sum / Multiset.card s)) =
            (((Multiset.card s).choose n : ℕ) : ℝ) * (s.sum / Multiset.card s) ^ n *
              (a - s.sum / Multiset.card s) := by
          rw [hxu]
          have hN1 : ((Multiset.card s : ℝ) + 1) ≠ 0 := by positivity
          rw [eq_comm, ← mul_div_assoc, ← mul_div_assoc, eq_div_iff hN1]
          linear_combination
            (-((s.sum / Multiset.card s) ^ n * (a - s.sum / Multiset.card s))) * habs
        calc s.esymm (n + 1) + a * s.esymm n
            ≤ (((Multiset.card s).choose (n + 1) : ℕ) : ℝ) * (s.sum / Multiset.card s) ^ (n + 1) +
                a * ((((Multiset.card s).choose n : ℕ) : ℝ) * (s.sum / Multiset.card s) ^ n) :=
              add_le_add E1 (mul_le_mul_of_nonneg_left E0 ha)
          _ = (((Multiset.card s + 1).choose (n + 1) : ℕ) : ℝ) *
                ((s.sum / Multiset.card s) ^ (n + 1) +
                  ((n : ℝ) + 1) * (s.sum / Multiset.card s) ^ n *
                    ((a + s.sum) / ((Multiset.card s + 1 : ℕ) : ℝ) - s.sum / Multiset.card s)) := by
              linear_combination (-1 : ℝ) * h3 - (s.sum / Multiset.card s) ^ (n + 1) * hpas
          _ ≤ (((Multiset.card s + 1).choose (n + 1) : ℕ) : ℝ) *
                ((a + s.sum) / ((Multiset.card s + 1 : ℕ) : ℝ)) ^ (n + 1) :=
              mul_le_mul_of_nonneg_left htan (Nat.cast_nonneg _)

/-- The same for a finite family. Let `p k ≥ 0` for `k < N` add up to at most 1. The sum, over
the sets `t` of `n` indices, of the product of `p` over `t` is at most `(N choose n) / N ^ n`. -/
theorem sum_powersetCard_prod_le {N : ℕ} (p : Fin N → ℝ) (hp : ∀ k, 0 ≤ p k)
    (hsum : ∑ k, p k ≤ 1) (n : ℕ) :
    ∑ t ∈ (Finset.univ : Finset (Fin N)).powersetCard n, ∏ k ∈ t, p k ≤
      (N.choose n : ℝ) / (N : ℝ) ^ n := by
  have h := esymm_le_choose_mul_pow ((Finset.univ : Finset (Fin N)).val.map p)
    (fun x hx => by
      obtain ⟨k, -, rfl⟩ := Multiset.mem_map.1 hx
      exact hp k) n
  have hcard : Multiset.card ((Finset.univ : Finset (Fin N)).val.map p) = N := by simp
  have hsum' : ((Finset.univ : Finset (Fin N)).val.map p).sum = ∑ k, p k := rfl
  rw [Finset.esymm_map_val, hcard, hsum'] at h
  refine h.trans ?_
  have hS0 : 0 ≤ ∑ k, p k := Finset.sum_nonneg fun k _ => hp k
  have h1 : ((∑ k, p k) / (N : ℝ)) ^ n ≤ ((1 : ℝ) / N) ^ n :=
    pow_le_pow_left₀ (div_nonneg hS0 (Nat.cast_nonneg N))
      (div_le_div_of_nonneg_right hsum (Nat.cast_nonneg N)) n
  calc (N.choose n : ℝ) * ((∑ k, p k) / (N : ℝ)) ^ n
      ≤ (N.choose n : ℝ) * ((1 : ℝ) / N) ^ n := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
    _ = (N.choose n : ℝ) / (N : ℝ) ^ n := by rw [one_div, inv_pow, div_eq_mul_inv]

/-- `N * (N - 1) * ⋯ * (N - n + 1) / N ^ n` is the chance that `n` picks out of `N` equally
likely values are all different. It is at most `exp (-(n * (n - 1) / (2 * N)))`. -/
theorem descFactorial_div_pow_le_exp {N : ℕ} (hN : 0 < N) (n : ℕ) :
    (N.descFactorial n : ℝ) / (N : ℝ) ^ n ≤ Real.exp (-((n : ℝ) * (n - 1) / (2 * N))) := by
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hN0 : (N : ℝ) ≠ 0 := hNR.ne'
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep : ((N - n : ℕ) : ℝ) / N ≤ Real.exp (-((n : ℝ) / N)) := by
      rcases le_or_gt n N with h | h
      · rw [Nat.cast_sub h]
        have e : ((N : ℝ) - n) / N = -((n : ℝ) / N) + 1 := by
          field_simp
          ring
        rw [e]
        exact Real.add_one_le_exp _
      · rw [Nat.sub_eq_zero_of_le h.le, Nat.cast_zero, zero_div]
        exact Real.exp_nonneg _
    have h0 : 0 ≤ (N.descFactorial n : ℝ) / (N : ℝ) ^ n := by positivity
    calc (N.descFactorial (n + 1) : ℝ) / (N : ℝ) ^ (n + 1)
        = ((N - n : ℕ) : ℝ) / N * ((N.descFactorial n : ℝ) / (N : ℝ) ^ n) := by
          rw [Nat.descFactorial_succ, Nat.cast_mul, pow_succ]
          field_simp
      _ ≤ Real.exp (-((n : ℝ) / N)) * Real.exp (-((n : ℝ) * (n - 1) / (2 * N))) :=
          mul_le_mul hstep ih h0 (Real.exp_nonneg _)
      _ = Real.exp (-(((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) - 1) / (2 * N))) := by
          rw [← Real.exp_add]
          congr 1
          push_cast
          field_simp
          ring

end Symmetric

/-! ### The test that looks for two nearby points -/

section Collision

variable {E : Type*} [PseudoMetricSpace E]

/-- The samples of size `n` in which no two points are within `2 * r` of each other. The test of
this file rejects exactly on these samples. -/
def collisionReject (r : ℝ) (n : ℕ) : Set (Fin n → E) :=
  {x | ∀ i j, i ≠ j → 2 * r < dist (x i) (x j)}

variable [MeasurableSpace E] [OpensMeasurableSpace E]

/-- The set of samples on which the test rejects is measurable. -/
theorem measurableSet_collisionReject [SecondCountableTopology E] (r : ℝ) (n : ℕ) :
    MeasurableSet (collisionReject r n : Set (Fin n → E)) := by
  have h : (collisionReject r n : Set (Fin n → E)) =
      ⋂ i, ⋂ j, ⋂ (_ : i ≠ j), {x | 2 * r < dist (x i) (x j)} := by
    ext x
    simp [collisionReject]
  rw [h]
  refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => ?_
  exact measurableSet_lt measurable_const ((measurable_pi_apply i).dist (measurable_pi_apply j))

/-- **Mass on `N` balls rarely gives a sample with no two points close.** Let all of the mass of
`μ` lie in `N` closed balls of radius `r`. Two points of the same ball are within `2 * r` of each
other. So a sample with no two points that close has its `n` points in `n` different balls, and
the chance of that is at most `N * (N - 1) * ⋯ * (N - n + 1) / N ^ n`, the chance that `n` picks
out of `N` equally likely values are all different. -/
theorem iid_collisionReject_le (μ : Measure E) [IsProbabilityMeasure μ] {N : ℕ} {r : ℝ}
    (c : Fin N → E) (hμ : μ (⋃ k, closedBall (c k) r)ᶜ = 0) (n : ℕ) :
    (iid μ n).real (collisionReject r n) ≤ (N.descFactorial n : ℝ) / (N : ℝ) ^ n := by
  classical
  -- the cells: each point of the union goes to the first ball that holds it
  set C : Fin N → Set E :=
    fun k => closedBall (c k) r \ ⋃ j, ⋃ (_ : j < k), closedBall (c j) r with hC
  have hCmeas : ∀ k, MeasurableSet (C k) := fun k =>
    measurableSet_closedBall.diff
      (MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ => measurableSet_closedBall)
  have hCsub : ∀ k, C k ⊆ closedBall (c k) r := fun k => sdiff_subset
  have hCdisj : Pairwise (Function.onFun Disjoint C) := by
    intro j k hjk
    rw [Function.onFun, Set.disjoint_left]
    intro x hxj hxk
    rcases lt_or_gt_of_ne hjk with h | h
    · exact hxk.2 (mem_iUnion₂.2 ⟨j, h, hxj.1⟩)
    · exact hxj.2 (mem_iUnion₂.2 ⟨k, h, hxk.1⟩)
  have hCcover : (⋃ k, closedBall (c k) r) ⊆ ⋃ k, C k := by
    intro x hx
    obtain ⟨k, hk⟩ := mem_iUnion.1 hx
    have hne : (Finset.univ.filter fun k => x ∈ closedBall (c k) r).Nonempty :=
      ⟨k, Finset.mem_filter.2 ⟨Finset.mem_univ k, hk⟩⟩
    have hk₀mem : x ∈ closedBall (c ((Finset.univ.filter fun k => x ∈ closedBall (c k) r).min' hne)) r :=
      (Finset.mem_filter.1 (Finset.min'_mem _ hne)).2
    refine mem_iUnion.2 ⟨(Finset.univ.filter fun k => x ∈ closedBall (c k) r).min' hne,
      hk₀mem, ?_⟩
    intro hx'
    obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.1 hx'
    have hle := Finset.min'_le (Finset.univ.filter fun k => x ∈ closedBall (c k) r) j
      (Finset.mem_filter.2 ⟨Finset.mem_univ j, hxj⟩)
    exact absurd hj (not_lt.2 hle)
  -- the masses of the cells add up to at most 1
  set p : Fin N → ℝ := fun k => μ.real (C k) with hp
  have hp0 : ∀ k, 0 ≤ p k := fun k => measureReal_nonneg
  have hpsum : ∑ k, p k ≤ 1 := by
    rw [← measureReal_iUnion_fintype hCdisj hCmeas]
    exact measureReal_le_one
  -- almost every sample has all its points in the cells
  have hTmeas : MeasurableSet (⋃ k, C k) := MeasurableSet.iUnion hCmeas
  have hU : μ (⋃ k, C k)ᶜ = 0 := measure_mono_null (compl_subset_compl.2 hCcover) hμ
  have hT1 : μ (⋃ k, C k) = 1 := (prob_compl_eq_zero_iff hTmeas).1 hU
  have hGset : {x : Fin n → E | ∀ i, x i ∈ ⋃ k, C k} = Set.pi univ fun _ => ⋃ k, C k := by
    ext x
    simp
  have hGmeas : MeasurableSet {x : Fin n → E | ∀ i, x i ∈ ⋃ k, C k} := by
    rw [hGset]
    exact MeasurableSet.univ_pi fun _ => hTmeas
  have hG1 : iid μ n {x | ∀ i, x i ∈ ⋃ k, C k} = 1 := by
    rw [iid_forall_mem, hT1, one_pow]
  have hgood : iid μ n {x : Fin n → E | ∀ i, x i ∈ ⋃ k, C k}ᶜ = 0 :=
    (prob_compl_eq_zero_iff hGmeas).2 hG1
  -- such a sample, with no two points within `2 * r`, has its points in `n` different cells
  have hincl : collisionReject r n ∩ {x : Fin n → E | ∀ i, x i ∈ ⋃ k, C k} ⊆
      ⋃ t ∈ (Finset.univ : Finset (Fin N)).powersetCard n,
        ⋃ σ : Fin n ≃ t, Set.pi univ fun i => C (σ i) := by
    rintro x ⟨hxR, hxG⟩
    choose f hf using fun i => mem_iUnion.1 (hxG i)
    have hinj : Function.Injective f := by
      intro i j hij
      by_contra hne
      have h1 := hCsub _ (hf i)
      have h2 := hCsub _ (hf j)
      rw [hij] at h1
      have hd : dist (x i) (x j) ≤ 2 * r := by
        calc dist (x i) (x j) ≤ dist (x i) (c (f j)) + dist (x j) (c (f j)) :=
              dist_triangle_right _ _ _
          _ ≤ r + r := add_le_add (mem_closedBall.1 h1) (mem_closedBall.1 h2)
          _ = 2 * r := by ring
      exact absurd (hxR i j hne) (not_lt.2 hd)
    refine mem_iUnion₂.2 ⟨Finset.univ.image f, ?_, ?_⟩
    · rw [Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, by
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]⟩
    · refine mem_iUnion.2 ⟨Equiv.ofBijective
        (fun i => (⟨f i, Finset.mem_image_of_mem f (Finset.mem_univ i)⟩ :
          (Finset.univ.image f : Finset (Fin N)))) ⟨?_, ?_⟩, ?_⟩
      · intro i j hij
        exact hinj (Subtype.ext_iff.1 hij)
      · rintro ⟨k, hk⟩
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hk
        exact ⟨i, rfl⟩
      · intro i _
        exact hf i
  -- the chance of each way of putting the points in the cells of `t`
  have hbox : ∀ (t : Finset (Fin N)) (σ : Fin n ≃ t),
      iid μ n (Set.pi univ fun i => C (σ i)) = ∏ k ∈ t, μ (C k) := by
    intro t σ
    rw [Measure.pi_pi, ← Finset.prod_coe_sort t fun k => μ (C k)]
    exact Equiv.prod_comp σ fun k : t => μ (C k)
  have hcount : ∀ t ∈ (Finset.univ : Finset (Fin N)).powersetCard n,
      Fintype.card (Fin n ≃ t) = n.factorial := by
    intro t ht
    have hcard : Fintype.card t = n := by
      rw [Fintype.card_coe]
      exact (Finset.mem_powersetCard.1 ht).2
    rw [Fintype.card_equiv (Fintype.equivFinOfCardEq hcard).symm, Fintype.card_fin]
  have hE : iid μ n (collisionReject r n) ≤
      ∑ t ∈ (Finset.univ : Finset (Fin N)).powersetCard n,
        (n.factorial : ℝ≥0∞) * ∏ k ∈ t, μ (C k) := by
    calc iid μ n (collisionReject r n)
        ≤ iid μ n (collisionReject r n ∩ {x : Fin n → E | ∀ i, x i ∈ ⋃ k, C k}) +
            iid μ n {x : Fin n → E | ∀ i, x i ∈ ⋃ k, C k}ᶜ := by
          refine (measure_mono fun x hx => ?_).trans (measure_union_le _ _)
          by_cases hG : x ∈ {x : Fin n → E | ∀ i, x i ∈ ⋃ k, C k}
          · exact Or.inl ⟨hx, hG⟩
          · exact Or.inr hG
      _ = iid μ n (collisionReject r n ∩ {x : Fin n → E | ∀ i, x i ∈ ⋃ k, C k}) := by
          rw [hgood, add_zero]
      _ ≤ iid μ n (⋃ t ∈ (Finset.univ : Finset (Fin N)).powersetCard n,
            ⋃ σ : Fin n ≃ t, Set.pi univ fun i => C (σ i)) := measure_mono hincl
      _ ≤ ∑ t ∈ (Finset.univ : Finset (Fin N)).powersetCard n,
            iid μ n (⋃ σ : Fin n ≃ t, Set.pi univ fun i => C (σ i)) :=
          measure_biUnion_finset_le _ _
      _ ≤ ∑ t ∈ (Finset.univ : Finset (Fin N)).powersetCard n,
            (n.factorial : ℝ≥0∞) * ∏ k ∈ t, μ (C k) := by
          refine Finset.sum_le_sum fun t ht => ?_
          calc iid μ n (⋃ σ : Fin n ≃ t, Set.pi univ fun i => C (σ i))
              ≤ ∑ σ : Fin n ≃ t, iid μ n (Set.pi univ fun i => C (σ i)) :=
                measure_iUnion_fintype_le _ _
            _ = ∑ _σ : Fin n ≃ t, ∏ k ∈ t, μ (C k) :=
                Finset.sum_congr rfl fun σ _ => hbox t σ
            _ = (n.factorial : ℝ≥0∞) * ∏ k ∈ t, μ (C k) := by
                rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcount t ht]
  -- the same in real numbers
  have hne : ∀ t ∈ (Finset.univ : Finset (Fin N)).powersetCard n,
      (n.factorial : ℝ≥0∞) * ∏ k ∈ t, μ (C k) ≠ ∞ := fun t _ =>
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
      (ENNReal.prod_ne_top fun k _ => measure_ne_top μ _)
  have hreal : (iid μ n).real (collisionReject r n) ≤
      (n.factorial : ℝ) * ∑ t ∈ (Finset.univ : Finset (Fin N)).powersetCard n, ∏ k ∈ t, p k := by
    have h := ENNReal.toReal_mono (ENNReal.sum_ne_top.2 hne) hE
    rw [ENNReal.toReal_sum hne] at h
    simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_prod] at h
    rw [Finset.mul_sum]
    exact h
  calc (iid μ n).real (collisionReject r n)
      ≤ (n.factorial : ℝ) *
          ∑ t ∈ (Finset.univ : Finset (Fin N)).powersetCard n, ∏ k ∈ t, p k := hreal
    _ ≤ (n.factorial : ℝ) * ((N.choose n : ℝ) / (N : ℝ) ^ n) :=
        mul_le_mul_of_nonneg_left (sum_powersetCard_prod_le p hp0 hpsum n) (Nat.cast_nonneg _)
    _ = (N.descFactorial n : ℝ) / (N : ℝ) ^ n := by
        rw [Nat.descFactorial_eq_factorial_mul_choose]
        push_cast
        ring

/-- A distribution that satisfies the hypothesis with no tolerance, for the class of sets covered
by `N` balls of radius `r`, has all of its mass in `N` closed balls of radius `r`. So the bound
of `iid_collisionReject_le` applies to it. -/
theorem collision_reject_le {μ : Measure E} [IsProbabilityMeasure μ] {N : ℕ} {r : ℝ}
    (hμ : Hypothesis (coveredSets N r) μ 0 0) (n : ℕ) :
    (iid μ n).real (collisionReject r n) ≤ (N.descFactorial n : ℝ) / (N : ℝ) ^ n := by
  obtain ⟨M, ⟨c, hc⟩, hM⟩ := hμ
  refine iid_collisionReject_le μ c ?_ n
  have hclosed : IsClosed (⋃ k, closedBall (c k) r) :=
    isClosed_iUnion_of_finite fun k => isClosed_closedBall
  have hsub : cthickening 0 M ⊆ ⋃ k, closedBall (c k) r := by
    rw [cthickening_zero]
    exact closure_minimal hc hclosed
  have h0 : μ (cthickening 0 M)ᶜ = 0 := by
    have h := hM
    rw [NearSet, ENNReal.ofReal_zero] at h
    exact nonpos_iff_eq_zero.1 h
  exact measure_mono_null (compl_subset_compl.2 hsub) h0

/-- The chance that `n` picks out of `K` equally likely values are all different is at least
`1 - n ^ 2 / K`. -/
theorem iid_uniform_injective_ge {n K : ℕ} (hK : 0 < K) (hnK : n ≤ K) :
    1 - (n : ℝ) ^ 2 / K ≤
      (iid ((K : ℝ≥0∞)⁻¹ • (Measure.count : Measure (Fin K))) n).real
        {f | Function.Injective f} := by
  classical
  have hKR : (0 : ℝ) < K := by exact_mod_cast hK
  have := uniform_isProbabilityMeasure hK
  have hSset : {f : Fin n → Fin K | Function.Injective f} =
      ↑(Finset.univ.filter fun f : Fin n → Fin K => Function.Injective f) := by
    ext f
    simp
  have hcard : (Finset.univ.filter fun f : Fin n → Fin K => Function.Injective f).card =
      K.descFactorial n := by
    rw [← Fintype.card_subtype,
      Fintype.card_congr (Equiv.subtypeInjectiveEquivEmbedding (Fin n) (Fin K)),
      Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
  have hmeas : (iid ((K : ℝ≥0∞)⁻¹ • (Measure.count : Measure (Fin K))) n).real
      {f | Function.Injective f} = (K.descFactorial n : ℝ) * ((K : ℝ)⁻¹) ^ n := by
    rw [measureReal_def, hSset, ← sum_measure_singleton]
    simp_rw [iid_uniform_singleton hK]
    rw [Finset.sum_const, nsmul_eq_mul, hcard, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
  rw [hmeas]
  have hpow : ((K + 1 - n : ℕ) : ℝ) ^ n ≤ (K.descFactorial n : ℝ) := by
    exact_mod_cast Nat.pow_sub_le_descFactorial K n
  have hcast : ((K + 1 - n : ℕ) : ℝ) = (K : ℝ) + 1 - n := by
    rw [Nat.cast_sub (hnK.trans (Nat.le_succ K))]
    push_cast
    ring
  have hge : 1 - (n : ℝ) / K ≤ ((K + 1 - n : ℕ) : ℝ) * (K : ℝ)⁻¹ := by
    rw [hcast]
    field_simp
    linarith
  have hnK' : (n : ℝ) / K ≤ 1 := by
    rw [div_le_one hKR]
    exact_mod_cast hnK
  have h0 : 0 ≤ 1 - (n : ℝ) / K := by linarith
  calc 1 - (n : ℝ) ^ 2 / K = 1 + (n : ℝ) * (-((n : ℝ) / K)) := by ring
    _ ≤ (1 + -((n : ℝ) / K)) ^ n := one_add_mul_le_pow (by linarith) n
    _ = (1 - (n : ℝ) / K) ^ n := by ring_nf
    _ ≤ (((K + 1 - n : ℕ) : ℝ) * (K : ℝ)⁻¹) ^ n := pow_le_pow_left₀ h0 hge n
    _ = ((K + 1 - n : ℕ) : ℝ) ^ n * ((K : ℝ)⁻¹) ^ n := mul_pow _ _ _
    _ ≤ (K.descFactorial n : ℝ) * ((K : ℝ)⁻¹) ^ n := by gcongr

omit [OpensMeasurableSpace E] in
/-- **The test rejects a pick from many points that are far apart.** Let `K` points be more than
`2 * r` from one another. A sample of `n ≤ K` picks from them has no two points within `2 * r`
of each other unless the same point is picked twice, so the test rejects it with probability at
least `1 - n ^ 2 / K`. -/
theorem iid_empirical_collisionReject_ge {K : ℕ} (hK : 0 < K) {r : ℝ} (b : Fin K → E)
    (hb : ∀ i j, i ≠ j → 2 * r < dist (b i) (b j)) {n : ℕ} (hnK : n ≤ K) :
    1 - (n : ℝ) ^ 2 / K ≤ (iid (empirical b) n).real (collisionReject r n) := by
  have := uniform_isProbabilityMeasure hK
  have := empirical_isProbabilityMeasure hK b
  have hb' : Measurable b := measurable_of_finite b
  have hpi : iid (empirical b) n =
      (iid ((K : ℝ≥0∞)⁻¹ • (Measure.count : Measure (Fin K))) n).map
        fun f : Fin n → Fin K => b ∘ f := by
    have := Measure.pi_map_pi
      (μ := fun _ : Fin n => (K : ℝ≥0∞)⁻¹ • (Measure.count : Measure (Fin K)))
      (f := fun _ : Fin n => b) fun _ => hb'.aemeasurable
    exact this.symm
  have hsub : {f : Fin n → Fin K | Function.Injective f} ⊆
      (fun f : Fin n → Fin K => b ∘ f) ⁻¹' collisionReject r n := by
    intro f hf i j hij
    exact hb _ _ fun h => hij (hf h)
  have h1 : iid ((K : ℝ≥0∞)⁻¹ • (Measure.count : Measure (Fin K))) n
      {f | Function.Injective f} ≤ iid (empirical b) n (collisionReject r n) := by
    rw [hpi]
    exact (measure_mono hsub).trans
      (Measure.le_map_apply (measurable_of_finite _).aemeasurable _)
  exact (iid_uniform_injective_ge hK hnK).trans (ENNReal.toReal_mono (measure_ne_top _ _) h1)

end Collision

section CollisionNormed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [BorelSpace E] in
/-- In a space of dimension at least one, the test rejects some distribution with probability as
close to 1 as we like: a pick from enough points of a line, spaced `2 * r + 1` apart. -/
theorem exists_iid_collisionReject_ge [Nontrivial E] {r β : ℝ} (hr : 0 ≤ r) (hβ : 0 < β)
    (n : ℕ) :
    ∃ ν : Measure E, IsProbabilityMeasure ν ∧
      1 - β ≤ (iid ν n).real (collisionReject r n) := by
  obtain ⟨v, hv⟩ := exists_norm_eq E zero_le_one
  obtain ⟨K, hK⟩ := exists_nat_gt (max (n : ℝ) ((n : ℝ) ^ 2 / β))
  have hKn : (n : ℝ) < K := (le_max_left _ _).trans_lt hK
  have hKβ : (n : ℝ) ^ 2 / β < K := (le_max_right _ _).trans_lt hK
  have hKR : (0 : ℝ) < K := (Nat.cast_nonneg n).trans_lt hKn
  have hKpos : 0 < K := by exact_mod_cast hKR
  have hh0 : (0 : ℝ) < 2 * r + 1 := by linarith
  let b : Fin K → E := fun k => (((k : ℕ) : ℝ) * (2 * r + 1)) • v
  have hsep : ∀ i j : Fin K, i ≠ j → 2 * r < dist (b i) (b j) := by
    intro i j hij
    have h1 : dist (b i) (b j) = |((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)| * (2 * r + 1) := by
      simp only [b]
      rw [dist_eq_norm, ← sub_smul, norm_smul, hv, mul_one, Real.norm_eq_abs, ← sub_mul, abs_mul,
        abs_of_pos hh0]
    have h2 : (1 : ℝ) ≤ |((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)| := by
      have hne : ((i : ℕ) : ℤ) ≠ ((j : ℕ) : ℤ) := by
        intro h
        exact hij (Fin.ext (by exact_mod_cast h))
      have h3 : (1 : ℤ) ≤ |((i : ℕ) : ℤ) - ((j : ℕ) : ℤ)| := Int.one_le_abs (sub_ne_zero.2 hne)
      have h4 : ((|((i : ℕ) : ℤ) - ((j : ℕ) : ℤ)| : ℤ) : ℝ) =
          |((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)| := by
        push_cast
        rfl
      rw [← h4]
      exact_mod_cast h3
    rw [h1]
    nlinarith
  refine ⟨empirical b, empirical_isProbabilityMeasure hKpos b, ?_⟩
  have h := iid_empirical_collisionReject_ge hKpos b hsep (by exact_mod_cast hKn.le)
  have hle : (n : ℝ) ^ 2 / K ≤ β := by
    rw [div_le_iff₀ hKR]
    have := (div_lt_iff₀ hβ).1 hKβ
    linarith
  linarith

/-- In a space of finite dimension the set of samples on which the test rejects is measurable.
So the test is one of those that `sq_ge_of_covered` is about. -/
theorem measurableSet_collisionReject_of_finiteDimensional [FiniteDimensional ℝ E] (r : ℝ)
    (n : ℕ) : MeasurableSet (collisionReject r n : Set (Fin n → E)) :=
  measurableSet_collisionReject r n

/-- **About `√N` samples are enough for the two conditions of `sq_ge_of_covered`.** Take the
test that rejects a sample when no two of its points are within `2 * r` of each other. Let
`n * (n - 1) ≥ 2 * N * log (1 / α)`. Then the test rejects with probability at most `α` every
distribution that sits on a set covered by `N` balls of radius `r`, and for every `β > 0` it
rejects some distribution with probability at least `1 - β`. -/
theorem collision_test_of_sample_size [Nontrivial E] {N n : ℕ} (hN : 0 < N) {r α β : ℝ}
    (hr : 0 ≤ r) (hα : 0 < α) (hβ : 0 < β)
    (hn : 2 * N * Real.log (1 / α) ≤ (n : ℝ) * (n - 1)) :
    (∀ μ : Measure E, IsProbabilityMeasure μ → Hypothesis (coveredSets N r) μ 0 0 →
        (iid μ n).real (collisionReject r n) ≤ α) ∧
      ∃ ν : Measure E, IsProbabilityMeasure ν ∧
        1 - β ≤ (iid ν n).real (collisionReject r n) := by
  refine ⟨fun μ hμP hμ => ?_, exists_iid_collisionReject_ge hr hβ n⟩
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 := collision_reject_le hμ n
  have h2 := descFactorial_div_pow_le_exp hN n
  have h3 : Real.exp (-((n : ℝ) * (n - 1) / (2 * N))) ≤ α := by
    have h4 : Real.log (1 / α) ≤ (n : ℝ) * (n - 1) / (2 * N) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    calc Real.exp (-((n : ℝ) * (n - 1) / (2 * N))) ≤ Real.exp (-Real.log (1 / α)) :=
          Real.exp_le_exp.2 (neg_le_neg h4)
      _ = α := by rw [one_div, Real.log_inv, neg_neg, Real.exp_log hα]
  exact h1.trans (h2.trans h3)

end CollisionNormed

end ManifoldHypothesis

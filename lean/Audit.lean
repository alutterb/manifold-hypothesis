import ManifoldHypothesis
import Lean.Elab.Command
import Lean.Util.CollectAxioms

/-!
# Axiom audit

Lean checks every proof when the project is built. This file adds one more check: that no proof
was left unfinished and no axiom was added. Building it fails unless every declaration in
`ManifoldHypothesis` depends only on Lean's three standard axioms, `propext`, `Classical.choice`
and `Quot.sound`. An unfinished proof (`sorry`) would show up here as the axiom `sorryAx`.

The file contains no mathematics. Part 1 runs the check over every declaration. Part 2 prints the
axioms of each theorem the write-up names, so they appear in the build log.
-/

open Lean Elab Command

/-- `#assert_standard_axioms` fails unless every declaration in a module named
`ManifoldHypothesis.*` depends only on `propext`, `Classical.choice` and `Quot.sound`. -/
elab "#assert_standard_axioms" : command => do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  -- Collect every declaration that comes from a module of this project.
  let names := env.constants.fold (init := (#[] : Array Name)) fun acc name _ =>
    match env.getModuleIdxFor? name with
    | some idx =>
      if (`ManifoldHypothesis).isPrefixOf env.header.moduleNames[idx.toNat]! then acc.push name
      else acc
    | none => acc
  -- Ask Lean which axioms each one depends on, and keep any that are not allowed.
  let mut bad : Array MessageData := #[]
  for name in names do
    let axioms ← liftCoreM <| collectAxioms name
    let extra := axioms.filter fun a => !allowed.contains a
    unless extra.isEmpty do
      bad := bad.push m!"{name} depends on {extra.toList}"
  if names.isEmpty then
    throwError "axiom audit: found no declaration to check"
  unless bad.isEmpty do
    throwError "axiom audit failed:\n{MessageData.joinSep bad.toList "\n"}"
  logInfo m!"axiom audit: {names.size} declarations checked, all depend only on {allowed}"

/-! ### Part 1: every declaration of the project -/

#assert_standard_axioms

/-! ### Part 2: the theorems the write-up names -/

open ManifoldHypothesis

-- The terms.
#print axioms OnSet.nearSet
#print axioms Hypothesis.mono
#print axioms nearSet_zero_zero_iff
#print axioms nearSet_of_meanSq_le
#print axioms CoveredBy.mono_right
#print axioms CoveredBy.union
#print axioms CoveredBy.cthickening
#print axioms coveredBy_finset
#print axioms IsGraphCurve.contDiff
#print axioms IsGraphCurve.injective
#print axioms IsGraphCurve.isClosedEmbedding
#print axioms IsGraphCurve.exists_mul_abs_le_dist
#print axioms IsGraphCurve.not_isCompact_range
#print axioms IsGraphCurve.deriv_ne_zero
#print axioms IsGraphCurve.exists_straightening
#print axioms IsGraphCurve.isSubmanifold

-- With nothing bounded, the hypothesis holds for everything.
#print axioms exists_graphCurve_through_finite
#print axioms exists_affineSubspace_through
#print axioms exists_graphCurve_near_measure
#print axioms hypothesis_graphCurves
#print axioms hypothesis_graphCurves_of_compact
#print axioms onSet_graphCurve_of_finite
#print axioms length_ge_of_near_separated
#print axioms card_sub_one_mul_le_of_length_le
#print axioms IsGraphCurve.eVariationOn_eq_top

-- With nothing bounded, compact manifolds of any dimension behave the same.
#print axioms IsSubmanifold.image
#print axioms exists_shear
#print axioms exists_clm_injOn
#print axioms isSubmanifold_sphere_inter
#print axioms exists_compactSubmanifold_through_finite
#print axioms hypothesis_of_forall_finite_subset
#print axioms hypothesis_of_forall_finite_subset_of_compact
#print axioms no_refutation_of_forall_finite_subset
#print axioms hypothesis_compactSubmanifolds
#print axioms hypothesis_compactSubmanifolds_of_compact
#print axioms onSet_compactSubmanifold_of_finite
#print axioms no_refutation_exact_compact
#print axioms not_hypothesis_compactSubmanifolds_dist_zero

-- Read exactly, it fails for every distribution with a density.
#print axioms addHaar_image_eq_zero_of_finrank_lt
#print axioms measure_iUnion_image_eq_zero
#print axioms measure_compl_iUnion_image_eq_one
#print axioms not_onSet_iUnion_image
#print axioms measure_eq_zero_of_locallyLowerDim
#print axioms not_onSet_of_locallyLowerDim
#print axioms IsSubmanifold.locallyLowerDim
#print axioms not_onSet_of_isSubmanifold
#print axioms not_onSet_iUnion_isSubmanifold
#print axioms not_onSet_graphCurve
#print axioms not_hypothesis_graphCurves_zero
#print axioms not_hypothesis_graphCurves_dist_zero
#print axioms conv_absolutelyContinuous_vol
#print axioms not_onSet_isSubmanifold_of_noise
#print axioms not_onSet_of_noise

-- A bounded class with a tolerance.
#print axioms hypothesis_coveredSets_iff
#print axioms card_le_of_coveredBy
#print axioms card_sub_le_card_far
#print axioms exists_far_of_card_gt
#print axioms coveredBy_of_card_le
#print axioms measure_cthickening_le_of_ball_le
#print axioms not_hypothesis_of_ball_le
#print axioms measure_cthickening_le_of_density
#print axioms measure_cthickening_le_of_density'
#print axioms not_hypothesis_of_density

-- Two distributions that fail it.
#print axioms uniformBall_isProbabilityMeasure
#print axioms uniformBall_cthickening_le
#print axioms uniformBall_closedBall_le
#print axioms stdGaussian_le
#print axioms stdGaussian_cthickening_le
#print axioms stdGaussian_cthickening_le_even
#print axioms stdGaussian_sixteen

-- Testing from a sample.
#print axioms iid_forall_mem
#print axioms iid_exists_forall_mem_le
#print axioms card_mul_one_sub_pow_le
#print axioms covering_test_accepts
#print axioms iid_coverAccept_ge
#print axioms iid_coverAccept_le
#print axioms covering_test_rejects
#print axioms covering_test_rejects_of_sample_size
#print axioms pow_mul_iid_le
#print axioms pow_mul_lintegral_iid_le
#print axioms iid_real_ge
#print axioms sample_size_ge
#print axioms mix_far
#print axioms mix_far_of_density
#print axioms exists_alternative
#print axioms no_confirmation
#print axioms no_confirmation_of_subset
#print axioms exists_empirical_iid_ge
#print axioms exists_empirical_iid_real_ge
#print axioms reject_le_of_empirical
#print axioms no_refutation_exact
#print axioms no_confirmation_exact
#print axioms farFromAll_of_not_hypothesis
#print axioms FarFromAll.not_hypothesis
#print axioms coverAccept_eq_univ_of_le
#print axioms stdGaussian_sixteen_not_hypothesis
#print axioms covering_test_example
#print axioms no_confirmation_example

-- Testing when some of the mass may stray.
#print axioms pi_count_ge_le
#print axioms tolerantAccept_zero
#print axioms exists_hypothesis_coverAccept_le
#print axioms iid_tolerantAccept_le
#print axioms iid_tolerantAccept_compl_le
#print axioms tolerant_test_accepts
#print axioms tolerant_test_rejects
#print axioms tolerant_test_accepts_of_sample_size
#print axioms tolerant_test_rejects_of_sample_size
#print axioms exists_spread
#print axioms no_confirmation_stray
#print axioms no_confirmation_stray_covered
#print axioms tolerant_test_example
#print axioms tolerant_test_example_close
#print axioms no_confirmation_stray_example_wide
#print axioms no_confirmation_stray_example
#print axioms uniformBall_covered_not_submanifold

-- The size of the class.
#print axioms hypothesis_coveredSets_empirical
#print axioms reject_le_of_covered
#print axioms sq_ge_of_covered
#print axioms sq_ge_of_covered_example

-- With stray mass allowed, the cost grows with the square of the closeness.
#print axioms sq_integral_le
#print axioms integral_mix
#print axioms sqDominated_mix
#print axioms SqDominated.iid
#print axioms SqDominated.sq_iid_real_le
#print axioms sample_size_ge_of_sqDominated
#print axioms no_confirmation_stray_sq
#print axioms no_confirmation_stray_sq_covered
#print axioms no_confirmation_stray_sq_example

-- The bounds from the margin, for data confined to a ball.
#print axioms OnSet.mix
#print axioms onSet_dirac
#print axioms no_confirmation_stray_on
#print axioms no_confirmation_stray_sq_on
#print axioms onSet_uniformBall
#print axioms uniformBall_far
#print axioms no_confirmation_ball
#print axioms no_confirmation_stray_ball
#print axioms no_confirmation_stray_sq_ball
#print axioms hypothesis_coveredSets_of_onSet
#print axioms not_farFromAll_of_onSet
#print axioms no_confirmation_ball_example
#print axioms no_confirmation_stray_sq_ball_example
#print axioms mix_le_mix
#print axioms sample_size_ge_of_mix
#print axioms empirical_apply_eq_zero
#print axioms empirical_apply_le_inv
#print axioms mix_empirical_closedBall_le
#print axioms no_confirmation_stray_separated
#print axioms no_confirmation_stray_wide_ball
#print axioms no_confirmation_stray_wide_ball_example
#print axioms no_confirmation_stray_orthonormal
#print axioms six_thousand_fifteen_le
#print axioms no_confirmation_stray_orthonormal_example
#print axioms no_confirmation_stray_whole_space
#print axioms no_confirmation_whole_space_example
#print axioms no_confirmation_stray_whole_space_example_wide
#print axioms no_confirmation_stray_whole_space_example

-- About `√N` samples are enough for the two conditions on the size of the class.
#print axioms esymm_le_choose_mul_pow
#print axioms sum_powersetCard_prod_le
#print axioms descFactorial_div_pow_le_exp
#print axioms measurableSet_collisionReject
#print axioms measurableSet_collisionReject_of_finiteDimensional
#print axioms iid_collisionReject_le
#print axioms collision_reject_le
#print axioms iid_uniform_injective_ge
#print axioms iid_empirical_collisionReject_ge
#print axioms exists_iid_collisionReject_ge
#print axioms collision_test_of_sample_size
#print axioms collision_test_example
#print axioms collision_test_example_large

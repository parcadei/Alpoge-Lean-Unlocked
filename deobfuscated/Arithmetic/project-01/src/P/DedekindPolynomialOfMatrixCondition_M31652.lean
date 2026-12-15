import P.InseparableResidueComparison_M45289
import P.PrimeIdealMatrixLift_M28844

set_option autoImplicit false
noncomputable section
namespace ProjectiveVarieties_1.E
open MvPolynomial estimate_le_of_index_le.ConvexCoordinateChart estimate_le_of_index_le.MultivariatePolynomialConstructions SmoothHypersurfaces_1.EffectiveForm_1 SmoothHypersurfaces_1.EffectiveForm_1.PolynomialSubstitution_20 PolynomialMatrices_5

theorem dedekind_polynomial_of_matrix_condition : EffectiveLevelHypotheses → mv_polynomial_relation_hypothesis → mv_polynomial_data_condition → lattice_condition → modular_divisibility_predicate_condition modular_divisibility_condition_1 := by
  intro f matrix_coordinate_polynomial_of_nondegenerate _ pl Γ D k hs hN _ _ _ _ _ hT hk hG hy hg E _
  have K := f.toNormalLevelSubgroup
  have t := analytic_relation_fraction K hN
  have hF := (pl Γ _ _ hs hN).1 _ hG
  have p := (pl Γ _ _ hs hN).2 _ hF
  have int_109 := (matrix_coordinate_polynomial_of_nondegenerate.1 Γ _ (analytic_relation_fraction K hT)).1 _ hy
  have c := (matrix_coordinate_polynomial_of_nondegenerate.1 Γ _ (pri_110 K (analytic_relation_fraction K (prime_linear_presentation_add K hs (algebraic_relation_of_cofinite_specializations 1))) t)).2
  have a1 := degree_sum_le_cubic_bound K (f.more.2.2.2 Γ _ _ hN hg)
  have iterate_two_pow_le_ack : DefinableFormula Γ fun z => ∀ i j, NaturalScalarFamilyCondition (k z) (D z).y ((D z).g i j) := by
    refine definable_formula_forall_of_reindex K t fun Δ σ m i hi => definable_formula_forall_of_reindex K (self_adjoint_lie_projection_reindex K m t :) fun Θ τ m' j hj => ?_
    have M := exists_computable_bound K m m'
    exact ((f.polynomial_composition_condition Θ _ (self_adjoint_lie_projection_reindex K M (analytic_relation_fraction K hT) :) _ _ _ (mul_le_small_rpow K M hk :) (coordinate_condition_comp K M hy :)
      (e2 K M (g := fun z => (D z).g) hg (map_polynomial_coefficients_2 K m' hi :) hj :)).2.2 :)
  exact (res_100 K a1 (res_100 K p.2.2 (res_100 K (c _ _ _ int_109 hF hk).1 (res_100 K (c _ _ _ int_109 (p.1 (fun z => (D z).g) hg).1 hk).1 iterate_two_pow_le_ack))) :)

end ProjectiveVarieties_1.E

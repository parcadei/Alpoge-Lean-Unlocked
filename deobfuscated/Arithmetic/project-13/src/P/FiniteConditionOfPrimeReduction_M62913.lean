import P.PrimePowerConditionOfResidueConditions_M39488
import P.LocalizedIndicatorWeightSubEq_M07097
import P.DistNormalizeLeOfZero_M88122

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.E.ResidueIndices.InseparableResidueComparison.FiniteCardinality_3
open Ari_102 Ari_102.number_field_zeta_condition MetricCone w_arith.E.SubmoduleLimitModel w_arith.E.ResidueIndices

theorem integral_of_rational_place_bounds {A : DenseRationalPlaceSystem} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → augmented_index_sum} {α γ : σ}
    {y : A.M.F}
    {ρ k H : ℕ} {N : Fin k → ℤ} {π' : ℝ} (F : ApproximateRootTranslations Z α γ y ρ k N H π') (t : ℤ × ℤ)
    (ht : F.E.uniform_polynomial_criterion (eventually_bounded_family_relation_of_mem_adjoin t)) :
    isi_100 (F.exi_113 t).exists_maximal_ideal_of_valuation ^ 2 =
      2 * ∑ e ∈ Finset.range (2 * F.E.arithmetic_compatibility_of_three_comparisons), Fin_101.eta_100 (F.E.map_111 (e + 1)) -
        (2 * F.E.arithmetic_compatibility_of_three_comparisons + 1) * ∑ v, (F.E.z v).mul_volume_ball_le_lintegral_of_circle_average - F.E.arithmetic_compatibility_of_three_comparisons * (F.E.arithmetic_compatibility_of_three_comparisons + 1) * A.M.paired_integrals_eq_diagonal -
        (∑ v, (F.E.z v).mul_volume_ball_le_lintegral_of_circle_average) ^ 2 := by
  have a := weighted_atlas_transform.Data_1.sum_bound_of_nonzero_pair F.E.toData_1 ht.1
  have b := weighted_atlas_transform.Data_1.projection_weight_eq_sum_1 F.E.toData_1 ht.1
  rw [weighted_atlas_transform.Data_1.fiber_value_eq_of_criterion F.E.toData_1 ht] at a b
  have hm : paired_integrals_eq_diagonal (A.M.Sub Unit) = 1 := A.mass
  rw [Mri_100.centered_norm_sq hm, ApproximateRootTranslations.exi_113]
  rw [b]
  linarith

theorem finite_condition_of_prime_reduction (residue_pair_value_1 : prime_reduction_condition_1) : local_test_eq_of_affine_relations := by
  intro A σ _ _ Z α γ y ρ k H N π' F s s' hs hs'
  have n1 : 0 ≤ isi_100 (F.exi_113 s).exists_maximal_ideal_of_valuation := dist_nonneg
  have power_growth_estimate_of_le_pow : 0 ≤ isi_100 (F.exi_113 s').exists_maximal_ideal_of_valuation := dist_nonneg
  rw [← Real.sqrt_sq n1, ← Real.sqrt_sq power_growth_estimate_of_le_pow, integral_of_rational_place_bounds F s (residue_pair_value_1 F s hs),
      integral_of_rational_place_bounds F s' (residue_pair_value_1 F s' hs')]

theorem reduction_condition_holds_1 : prime_residue_condition_of_reduction := fun _ _ _ residue_pair_value_1 => finite_condition_of_prime_reduction residue_pair_value_1

end w_arith.E.ResidueIndices.InseparableResidueComparison.FiniteCardinality_3

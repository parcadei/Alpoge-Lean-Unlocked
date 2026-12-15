module
public import P.PolynomialTransformStep_M21837

@[expose] public section

open Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.ring_lift_compatible
open Ari_102 Ari_102.weighted_atlas_transform Ari_102.PrimeLocalAnalysis MetricCone

variable {p : ℕ} [Fact p.Prime] {M : Fin_101.{0} (padic_matrix_set_transform p)}

theorem polynomial_pair_coefficient_bound (f g : (ZMod p)[X]) (hfg : IsCoprime f g) (hδ : 1 ≤ polynomial_pair_index f g) {ξ : scalar_extension_condition_1 p M}
    (hξ : ξ.transcendental_parameter_condition) :
    ∃ η : scalar_extension_condition_1 p M, η.transcendental_parameter_condition ∧ (∀ s, η.exi_113 s = ξ.exi_113 (factorization_residue_coordinates f g s)) ∧ η.coefficient_bound_of_algebraic_independence ≤ polynomial_pair_index f g * ξ.coefficient_bound_of_algebraic_independence ∧
      (∀ (s : OnePoint (padic_matrix_set_transform p)) (z : M.F),
        (local_polynomial_order f g s : ℝ) * TranscendentalParameter.estimate_of_single_depth_weight (factorization_residue_coordinates f g s) z ξ ≤ TranscendentalParameter.estimate_of_single_depth_weight s ((local_polynomial_order f g s : ℝ≥0) • z) η) ∧
      (∀ u : M.F, matrix_family_bilinear_form (TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ u) η = matrix_family_bilinear_form (TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ u) ξ) ∧ isi_100 η = isi_100 ξ :=
  ⟨extend_scalar_point f g hfg hδ ξ, transcendental_condition_map f g hfg hδ hξ, exceptional_cutoff_factorization f g hfg hδ ξ, coefficient_bound_map_le_1 f g hfg hδ hξ,
    local_order_smul_map f g hfg hδ hξ, polynomial_parameter_map_apply f g hfg hδ ξ, integral_test_map f g hfg hδ ξ⟩

end ExtendedRiemannHypothesis_1.ring_lift_compatible

module
public import P.LieRepresentationOfAdjointGeneration_M49111
public import P.ProjectiveInterlacingBound_M63724

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Had_100 weighted_atlas_transform com_125.Cone com_125.PrimeMeasureWeights com_125.PrimeIntegrals_1

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (OrthogonalMatrixSplitting : DerivationEmbeddingInvariance D)

structure ScalarExtensionEstimates (n : ℕ) (E₁ E₂ : characteristic_locus → ZMod (p ^ n)) (A C : ℕ → ℝ → ℝ≥0) (ε δ : ℝ) where
  η : scalar_extension_condition_1 p W.M
  frobenius_scaling_of_admissible : η.transcendental_parameter_condition
  bounded_parameter_fibers : ∀ s : OnePoint (padic_matrix_set_transform p), bou_100 (exi_114 E₁ E₂) (η.exi_113 s)
  residue_dist_le : ∀ s : OnePoint (ZMod p), dist (η.exi_113 (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p s)) (projective_residue_weight OrthogonalMatrixSplitting n A C E₁ E₂ s) ≤ ε
  valuation_index_condition_1 : ∀ (a c : ℕ → ℝ → ℝ≥0), nonnegative_function_family_bound n a → nonnegative_function_family_bound n c → ∀ (v : OnePoint (ZMod p)) (L L' : characteristic_locus → ZMod (p ^ n)),
    projective_direction_relation E₁ E₂ v L L' →
    sum_100 p n (a + c) C + ∑ m ∈ Finset.range n, pri_101 p (com_125.mat_100 p (a m ⊓ c m)) (com_125.mat_100 p (A m - C m)) -
        δ * (√(sum_100 p n a a) + √(sum_100 p n c c)) ≤
      matrix_family_bilinear_form (TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ (sum_filtration_increments OrthogonalMatrixSplitting n a L ⊞₂ sum_filtration_increments OrthogonalMatrixSplitting n c L')) η
  pos : ∀ u : W.M.F, admissible_parameter u → 0 ≤ matrix_family_bilinear_form (TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ u) η
  neg : ∀ B : FilteredNilpotentGenerators, -paired_integrals_eq_diagonal p n A - paired_integrals_eq_diagonal p n C - δ ≤ matrix_family_bilinear_form (TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ (B.exi_106 W)) η
  coefficient_le_integral_sum : η.coefficient_bound_of_algebraic_independence ≤ ∑ m ∈ Finset.range n, ∫ μ in ima_100 p, ((A m μ : ℝ) - C m μ) * μ ∂rea_101 p

structure ResiduePairEstimates (n : ℕ) (h_arg_9710 h_arg_7136 : characteristic_locus → ZMod (p ^ n)) (t lam e : ℝ) (k : ℕ) (om : ℕ → ℝ → ℝ≥0)
    (N' : Finset (OnePoint (ZMod p))) (ε₁ δ : ℝ) where
  β : ScalarExtensionEstimates OrthogonalMatrixSplitting n h_arg_9710 h_arg_7136 (pS t lam e om n) (rescaled_profile t lam e om n) ε₁ δ
  b : ScalarExtensionEstimates OrthogonalMatrixSplitting n h_arg_9710 h_arg_7136 (rescaled_error_bound t lam e om) (perturbed_bound e om) ε₁ δ
  difference_eq_sum_self_pairings : ∀ s : OnePoint (ZMod p), s ∉ N' → ∀ L L' : characteristic_locus → ZMod (p ^ n), projective_direction_relation h_arg_9710 h_arg_7136 s L L' →
    t * prime_weighted_sum p t lam e om n (theta_conjugation_inverse_matrix t lam e om n) (coordinate_subspace t lam e om n) - t * ε₁ ≤
      TranscendentalParameter.PolynomialGrowthFiltration {exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p s}
        (fun _ => t.toNNReal • (sum_filtration_increments OrthogonalMatrixSplitting n (theta_conjugation_inverse_matrix t lam e om n) L ⊞₂ sum_filtration_increments OrthogonalMatrixSplitting n (coordinate_subspace t lam e om n) L')) β.η
  disjoint_card_condition : ∀ N : Finset (OnePoint (ZMod p)), Disjoint N N' → N.card = k →
    ∀ L L' : OnePoint (ZMod p) → characteristic_locus → ZMod (p ^ n), (∀ v ∈ N, projective_direction_relation h_arg_9710 h_arg_7136 v (L v) (L' v)) →
    lam * (sum_100 p n (fun i μ => pS t lam e om n i μ + rescaled_error_bound t lam e om i μ) (pS t lam e om n) +
        sum_100 p n (fun i μ => rescaled_profile t lam e om n i μ + perturbed_bound e om i μ) (rescaled_profile t lam e om n) - ε₁) ≤
      TranscendentalParameter.PolynomialGrowthFiltration (N.map (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p))
        (fun v => t.toNNReal • (sum_filtration_increments OrthogonalMatrixSplitting n (rescaled_weights t lam e om n) (L (Function.invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) v)) ⊞₂
          sum_filtration_increments OrthogonalMatrixSplitting n (transform_weight t lam e om n) (L' (Function.invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) v)))) β.η
  disjoint_card_consequence : ∀ N : Finset (OnePoint (ZMod p)), Disjoint N N' → N.card = k →
    ∀ L L' : OnePoint (ZMod p) → characteristic_locus → ZMod (p ^ n), (∀ v ∈ N, projective_direction_relation h_arg_9710 h_arg_7136 v (L v) (L' v)) →
    lam * (sum_100 p n (rescaled_error_bound t lam e om) (rescaled_error_bound t lam e om) + sum_100 p n (perturbed_bound e om) (perturbed_bound e om) +
        analytic_differentiability_condition_24.exists_rational_intertwiner_of_weight_vanishing e * (paired_integrals_eq_diagonal p n (rescaled_error_bound t lam e om) + paired_integrals_eq_diagonal p n (perturbed_bound e om)) - ε₁) ≤
      TranscendentalParameter.PolynomialGrowthFiltration (N.map (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p))
        (fun v => t.toNNReal • (sum_filtration_increments OrthogonalMatrixSplitting n (extend_witt_coordinate_lift om n) (L (Function.invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) v)) ⊞₂
          sum_filtration_increments OrthogonalMatrixSplitting n om (L' (Function.invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) v)))) b.η

end com_125

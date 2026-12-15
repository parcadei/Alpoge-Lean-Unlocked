module
public import P.UniformizationOfBasisImages_M73033
public import P.ProjectiveLineMapCondition_M33943
public import P.DisjointFamilyEstimate_M10878
public import P.ProjectiveResidueFormBound_M04298
public import P.ThetaIntervalEstimate_M67300
public import P.InterlacedProfileEstimate_M26377
public import P.HomogeneousFormBound_M62594
public import P.ExistsEventuallyZeroProfileMass_M12837
public import P.ResiduePairCombinationBound_M39821
public import P.IntegrableProfileMulBounded_M93621
public import P.CombineResidueTraceBound_M01321

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125.Cone
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Had_100 weighted_atlas_transform

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : characteristic_locus → ZMod (p ^ n)}

variable {A C : ℕ → ℝ → ℝ≥0} {J : Type} [Fintype J]

theorem projective_interlacing_bound (hW : pri_102) {N' : Finset (OnePoint (ZMod p))} (hN' : 3 ≤ N'.card) (hA : nonnegative_function_family_bound n A)
    (hC : nonnegative_function_family_bound n C) (hAC : ∀ m, ∀ μ ∈ ima_100 p, C m μ ≤ A m μ ∧ A (m + 1) μ ≤ C m μ) (hE : siegel_uniformization_1 (exi_114 E₁ E₂))
    {δ : ℝ} (hδ : 0 < δ) (combine_residue_coordinates_with_add_hom relation_idempotent_presentation ρ : J → ℕ → ℝ → ℝ≥0) (haJ : ∀ j, nonnegative_function_family_bound n (combine_residue_coordinates_with_add_hom j)) (h_loc_7048 : ∀ j, nonnegative_function_family_bound n (relation_idempotent_presentation j))
    (hρ : ∀ j m, Measurable (ρ j m) ∧ ∀ μ ∈ ima_100 p, (ρ j m μ : ℝ) ≤ μ)
    (h_loc_19504 : ∀ j m, ∀ μ ∈ ima_100 p, C m μ < A m μ → relation_idempotent_presentation j m μ + ρ j m μ ≤ combine_residue_coordinates_with_add_hom j m μ)
    (h_mem_2241 : ∀ j, (∃ t : ℝ≥0, ∀ m, ∀ μ ∈ ima_100 p, ρ j m μ ≤ t ∧ t ≤ combine_residue_coordinates_with_add_hom j (n - 1) μ) ∨
      ∀ m, ∀ μ ∈ ima_100 p, relation_idempotent_presentation j m μ ≤ combine_residue_coordinates_with_add_hom j m μ ∧ combine_residue_coordinates_with_add_hom j (m + 1) μ ≤ relation_idempotent_presentation j m μ) :
    ∃ η : scalar_extension_condition_1 p W.M, η.transcendental_parameter_condition ∧
      (∀ s : OnePoint (padic_matrix_set_transform p), bou_100 (exi_114 E₁ E₂) (η.exi_113 s)) ∧
      (∀ s : OnePoint (ZMod p), dist (η.exi_113 (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p s)) (projective_residue_weight S n A C E₁ E₂ s) ≤
        (N'.card : ℝ)⁻¹ * √(2 * sum_100 p n (A - C) (A - C)) + δ) ∧
      (∀ (a c : ℕ → ℝ → ℝ≥0), nonnegative_function_family_bound n a → nonnegative_function_family_bound n c → ∀ (v : OnePoint (ZMod p)) (L L' : characteristic_locus → ZMod (p ^ n)),
        projective_direction_relation E₁ E₂ v L L' →
        sum_100 p n (a + c) C + ∑ m ∈ Finset.range n, pri_101 p (com_125.mat_100 p (a m ⊓ c m)) (com_125.mat_100 p (A m - C m)) -
            δ * (√(sum_100 p n a a) + √(sum_100 p n c c)) ≤
          matrix_family_bilinear_form (TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ (sum_filtration_increments S n a L ⊞₂ sum_filtration_increments S n c L')) η) ∧
      (∀ u : W.M.F, admissible_parameter u → 0 ≤ matrix_family_bilinear_form (TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ u) η) ∧
      (∀ B : FilteredNilpotentGenerators, -paired_integrals_eq_diagonal p n A - paired_integrals_eq_diagonal p n C - δ ≤ matrix_family_bilinear_form (TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ (B.exi_106 W)) η) ∧
      η.coefficient_bound_of_algebraic_independence ≤ ∑ m ∈ Finset.range n, ∫ μ in ima_100 p, ((A m μ : ℝ) - C m μ) * μ ∂rea_101 p ∧
      ∀ (N : Finset (OnePoint (ZMod p))), Disjoint N N' → ∀ (transform_germ_unique : OnePoint (ZMod p) → J)
        (L L' : OnePoint (ZMod p) → characteristic_locus → ZMod (p ^ n)), (∀ v ∈ N, projective_direction_relation E₁ E₂ v (L v) (L' v)) →
        ∑ v ∈ N, (sum_100 p n (combine_residue_coordinates_with_add_hom (transform_germ_unique v) + relation_idempotent_presentation (transform_germ_unique v)) C +
            ∑ m ∈ Finset.range n, pri_101 p (com_125.mat_100 p (relation_idempotent_presentation (transform_germ_unique v) m + ρ (transform_germ_unique v) m)) (com_125.mat_100 p (A m - C m)) -
            4 * n * (N'.card : ℝ)⁻¹ *
              ∑ m ∈ Finset.range n, pri_101 p (com_125.mat_100 p (ρ (transform_germ_unique v) m)) (com_125.mat_100 p (A m - C m))) -
          ∑ m ∈ Finset.range n, ∫ μ in ima_100 p, ((A m μ : ℝ) - C m μ) * μ ∂rea_101 p - N.card * δ ≤
        TranscendentalParameter.PolynomialGrowthFiltration (N.map (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p))
          (fun v => sum_filtration_increments S n (combine_residue_coordinates_with_add_hom (transform_germ_unique (Function.invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) v))) (L (Function.invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) v)) ⊞₂
            sum_filtration_increments S n (relation_idempotent_presentation (transform_germ_unique (Function.invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) v))) (L' (Function.invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) v))) η := by
  classical
  obtain ⟨δ₁, hδ₁, H₁⟩ := PrimeIntegrals_2.residue_pair_combination_bound S hW hN' hA hC hAC hE combine_residue_coordinates_with_add_hom relation_idempotent_presentation ρ haJ h_loc_7048 hρ h_loc_19504 h_mem_2241 hδ
  obtain ⟨δ₂, hδ₂, H₂⟩ := PrimeIntegrals_2.combined_residue_relation S hW hN' hA hC hAC hE combine_residue_coordinates_with_add_hom relation_idempotent_presentation ρ haJ h_loc_7048 hρ h_loc_19504 h_mem_2241 hδ
  obtain ⟨δ₃, h_le_5740, H₃⟩ := PrimeIntegrals_2.residue_pair_combination_comparison S hW hN' hA hC hAC hE combine_residue_coordinates_with_add_hom relation_idempotent_presentation ρ haJ h_loc_7048 hρ h_loc_19504 h_mem_2241 hδ
  obtain ⟨h_arg_786, h_arg_12027, H₄⟩ := PrimeIntegrals_2.combine_residue_trace_bound S hW hN' hA hC hAC hE combine_residue_coordinates_with_add_hom relation_idempotent_presentation ρ haJ h_loc_7048 hρ h_loc_19504 h_mem_2241 hδ
  have prime_measure_eq_3 : 0 < min (min δ₁ δ₂) (min δ₃ h_arg_786) := lt_min (lt_min hδ₁ hδ₂) (lt_min h_le_5740 h_arg_12027)
  obtain ⟨ι, hι, U, hU⟩ := PrimeIntegrals_2.exists_local_family (p := p) hW prime_measure_eq_3 (PrimeIntegrals_2.combined_weight_family p n A C ρ) (PrimeIntegrals_2.combined_weight_bounded hW hA hC ρ hρ)
  have h1 : min (min δ₁ δ₂) (min δ₃ h_arg_786) ≤ δ₁ := (min_le_left _ _).trans (min_le_left _ _)
  have h2 : min (min δ₁ δ₂) (min δ₃ h_arg_786) ≤ δ₂ := (min_le_left _ _).trans (min_le_right _ _)
  have h3 : min (min δ₁ δ₂) (min δ₃ h_arg_786) ≤ δ₃ := (min_le_right _ _).trans (min_le_left _ _)
  have h4 : min (min δ₁ δ₂) (min δ₃ h_arg_786) ≤ h_arg_786 := (min_le_right _ _).trans (min_le_right _ _)
  exact ⟨PrimeIntegrals_2.modular_event_scalar S n N' U A C E₁ E₂,
    PrimeIntegrals_2.combined_residue_profile_bound S hW hN' hA hC hAC hE combine_residue_coordinates_with_add_hom relation_idempotent_presentation ρ haJ h_loc_7048 hρ h_loc_19504 h_mem_2241 hU,
    PrimeIntegrals_2.combined_residue_integral_bound S hW hN' hA hC hAC hE combine_residue_coordinates_with_add_hom relation_idempotent_presentation ρ haJ h_loc_7048 hρ h_loc_19504 h_mem_2241 hU,
    H₁ _ prime_measure_eq_3 h1 ι U hU, H₂ _ prime_measure_eq_3 h2 ι U hU,
    PrimeIntegrals_2.combined_residue_pairing_bound S hW hN' hA hC hAC hE combine_residue_coordinates_with_add_hom relation_idempotent_presentation ρ haJ h_loc_7048 hρ h_loc_19504 h_mem_2241 hU,
    H₃ _ prime_measure_eq_3 h3 ι U hU,
    PrimeIntegrals_2.combined_residue_error_bound S hW hN' hA hC hAC hE combine_residue_coordinates_with_add_hom relation_idempotent_presentation ρ haJ h_loc_7048 hρ h_loc_19504 h_mem_2241 hU,
    H₄ _ prime_measure_eq_3 h4 ι U hU⟩

end com_125.Cone

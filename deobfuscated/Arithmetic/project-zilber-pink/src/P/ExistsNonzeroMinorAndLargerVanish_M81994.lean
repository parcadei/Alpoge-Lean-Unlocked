import P.TaggedMatrixPreservation_M38515
import P.ValuationComparisonOfLinearForms_M96277

set_option autoImplicit false
noncomputable section
namespace ArithmeticMatrix.matrix_analytic_at
open Matrix Complex finite_scale_index
open SiegelGeometry (upper_half_plane_relation WittCoordinateLift GermExpressionBound exists_derivation_over_algebraic_extension derivation_to_triples stacked_period_matrix)
open is_admissible_matrix (theta_coordinate_value_pow_four_transform is_semisimple_ad_of_commuting local_component_lifting low)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def simultaneous_projective_realization : Prop := is_admissible_matrix.IntegralMatrixHypotheses fun g r M 𝔲 𝒟 => ∃ (n : ℕ) (D : ApproximateRootTranslations n) (μ₀ : complex_coordinate_condition n ℂ) (Γ : Subgroup (matrix_transformation_group n)) (ε : WittCoordinateLift (g + r) → complex_coordinate_condition n ℂ),
  μ₀ ∈ homogeneous_system_of_integral_extension D ∧ is_arithmetic_subgroup D μ₀ Γ ∧ Set.BijOn ε (theta_coordinate_value_pow_four_transform g r) (prime_quotient_substitution_relations D μ₀) ∧ mollify_support_and_fderiv D μ₀ = (g + r) * (g + r + 1) / 2 ∧
  (∀ T ∈ theta_coordinate_value_pow_four_transform g r, ∀ T' ∈ theta_coordinate_value_pow_four_transform g r, Eqv D Γ (ε T) (ε T') ↔ T' ∈ SiegelGeometry.mem_of_iterate_smul_relation (is_admissible_matrix.iterated_ratio_analytic_criterion g r M) (is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses (is_admissible_matrix.bounded_doubled_coordinates g 𝔲) T)) ∧
  (∀ W ⊆ theta_coordinate_value_pow_four_transform g r, is_admissible_matrix.Closed_1 (theta_coordinate_value_pow_four_transform g r) 𝒟.exists_valuation_comparison_family W ↔ is_admissible_matrix.Closed_1 (prime_quotient_substitution_relations D μ₀) (filtered_piece_le_homogeneous_image D μ₀ Γ) (ε '' W)) ∧
  (∀ S, 𝒟.is_subalgebra_orbit_image S → S ⊆ theta_coordinate_value_pow_four_transform g r ∧ dyadic_derivation_condition D μ₀ Γ (ε '' S)) ∧ ∀ S', dyadic_derivation_condition D μ₀ Γ S' → ∃ S, 𝒟.is_subalgebra_orbit_image S ∧ ε '' S = S'

section
variable {n g r : ℕ} (𝔲 : is_admissible_matrix.Sub r) (D : ApproximateRootTranslations n) (ρ : complex_coordinate_condition n ℚ →ₗ[ℚ] upper_half_plane_relation (g + r) ℚ)
structure Int_100 : Prop where
  inj : Function.Injective ρ
  mem_adjoin_iff_exists_preimage : ∀ A, is_admissible_matrix.rational_block_condition A ↔ ∃ x, ρ x = A
  int : ∀ x, (∃ b, x = prime_dvd_of_deriv_eq_zero_of_residue_eq_zero b) ↔ ∃ B, ρ x = exists_derivation_over_algebraic_extension B
  exists_integral_commutator_expansion : ∀ x y, ρ (ad D.L ℚ x *ᵥ y) = ρ x * ρ y - ρ y * ρ x
  w : ρ D.w = -is_admissible_matrix.quotient_curve_label g r
  u : (∀ S ∈ 𝔲, S.IsSymm) ∧ ∀ x, x ∈ D.u ↔ ρ x ∈ is_admissible_matrix.bounded_doubled_coordinates g 𝔲
def exi_111 (K : Type) [Field K] : complex_coordinate_condition n K →ₗ[K] upper_half_plane_relation (g + r) K :=
  Fintype.linearCombination K fun i => (ρ (Pi.single i 1)).map Rat.cast
def EtaleSolution (T : WittCoordinateLift (g + r)) (μ : complex_coordinate_condition n ℂ) : Prop := T ∈ theta_coordinate_value_pow_four_transform g r ∧ is_admissible_matrix.transfer_invariant_valuation_predicate T = (2 * I) • exi_111 ρ ℂ μ
def period_map_absolute_value_bound (K : Type) [Field K] (p : upper_half_plane_relation (g + r) K) (a : transform_compatible n K) : Prop := p ∈ symplecticGroup (Fin (g + r)) K ∧
  (∀ j, p *ᵥ low K g j = low K g j) ∧ ∀ x, exi_111 ρ K (a *ᵥ x) * p = p * exi_111 ρ K x
def labelled_configuration_relation (Λ : Subgroup (GermExpressionBound (g + r))) (Γ : Subgroup (matrix_transformation_group n)) : Prop :=
  (∀ γ ∈ Γ, ∃ β ∈ Λ, period_map_absolute_value_bound ρ ℚ (exists_derivation_over_algebraic_extension β.1) (γ.1.map Int.cast)) ∧ ∀ β ∈ Λ, ∃ γ ∈ Γ, period_map_absolute_value_bound ρ ℚ (exists_derivation_over_algebraic_extension β.1) (γ.1.map Int.cast)
end
def derivation_bound_principle (Q : ∀ {n g r : ℕ}, is_admissible_matrix.Sub r → ApproximateRootTranslations n → (complex_coordinate_condition n ℚ →ₗ[ℚ] upper_half_plane_relation (g + r) ℚ) → WittCoordinateLift (g + r) → complex_coordinate_condition n ℂ → Prop) : Prop :=
  ∀ n g r 𝔲 D ρ T₀ μ₀, Int_100 𝔲 D ρ → EtaleSolution ρ T₀ μ₀ → @Q n g r 𝔲 D ρ T₀ μ₀

def bounded_rational_parameter_existence : Prop := ∀ g r (𝔲 : is_admissible_matrix.Sub r), (∀ S ∈ 𝔲, S.IsSymm) → ∃ (n : ℕ) (D : ApproximateRootTranslations n) (ρ : complex_coordinate_condition n ℚ →ₗ[ℚ] upper_half_plane_relation (g + r) ℚ), Int_100 𝔲 D ρ
def bounded_presentation_embedding : Prop := ∀ n g r (𝔲 : is_admissible_matrix.Sub r) (D : ApproximateRootTranslations n) (ρ : complex_coordinate_condition n ℚ →ₗ[ℚ] upper_half_plane_relation (g + r) ℚ), Int_100 𝔲 D ρ →
  ∀ (K : Type) [Field K] [CharZero K], Function.Injective (exi_111 ρ K) ∧
    (∀ A, (∃ x, exi_111 ρ K x = A) ↔ ∃ c a v S, SiegelGeometry.PlaceSpecialization a ∧ S.IsSymm ∧ A = is_admissible_matrix.bounded_aeval_of_common_denominator c a v S) ∧
    (∀ x y, exi_111 ρ K (ad D.L K x *ᵥ y) = exi_111 ρ K x * exi_111 ρ K y - exi_111 ρ K y * exi_111 ρ K x) ∧
    (∀ x, x ∈ transfer_invariant_valuation_predicate D.L D.w K 0 ↔ ∃ c a, exi_111 ρ K x = is_admissible_matrix.bounded_aeval_of_common_denominator c a 0 0) ∧ (∀ x, x ∈ transfer_invariant_valuation_predicate D.L D.w K 1 ↔ ∃ v, exi_111 ρ K x = is_admissible_matrix.bounded_aeval_of_common_denominator 0 0 v 0) ∧
    ∀ x, x ∈ transfer_invariant_valuation_predicate D.L D.w K 2 ↔ ∃ S, exi_111 ρ K x = is_admissible_matrix.bounded_aeval_of_common_denominator 0 0 0 S
def etale_solution_specialization_lift : Prop := derivation_bound_principle fun _ D ρ _ μ₀ => μ₀ ∈ homogeneous_system_of_integral_extension D ∧ ∀ μ, μ ∈ prime_quotient_substitution_relations D μ₀ ↔ ∃ T, EtaleSolution ρ T μ
def even_theta_relations_condition_3 : Prop := derivation_bound_principle fun _ D ρ T₀ μ₀ => (∀ p a, period_map_absolute_value_bound ρ ℝ p a → real_matrix_condition D μ₀ a) ∧
  (∀ T μ, EtaleSolution ρ T μ → (is_semisimple_ad_of_commuting T).map im = (is_semisimple_ad_of_commuting T₀).map im → ∃ p a, period_map_absolute_value_bound ρ ℝ p a ∧ a.map ofReal *ᵥ μ = μ₀) ∧
  ∀ a, real_matrix_condition D μ₀ a → ∀ T μ T', EtaleSolution ρ T μ → EtaleSolution ρ T' (a.map ofReal *ᵥ μ) → (is_semisimple_ad_of_commuting T').map im = (is_semisimple_ad_of_commuting T).map im
def radius_degree_condition : Prop := derivation_bound_principle fun {_ g r} _ D ρ _ μ₀ => ∀ Λ : Subgroup (GermExpressionBound (g + r)), (∀ β ∈ Λ, is_admissible_matrix.laurent_series_compatible β) →
  (∃ G : Finset (GermExpressionBound (g + r)), ∀ β, is_admissible_matrix.laurent_series_compatible β → ∃ β' ∈ G, is_admissible_matrix.laurent_series_compatible β' ∧ β'⁻¹ * β ∈ Λ) → ∃ Γ, is_arithmetic_subgroup D μ₀ Γ ∧ labelled_configuration_relation ρ Λ Γ
def analytic_curve_condition : Prop := ∀ (G N : ℕ) (l : WittCoordinateLift G →ₗ[ℂ] complex_coordinate_condition N ℂ) (l' : complex_coordinate_condition N ℂ →ₗ[ℂ] WittCoordinateLift G), (∀ w, l (l' w) = w ∧ (l' w).IsSymm) →
  (∀ S : WittCoordinateLift G, S.IsSymm → l' (l S) = S) → N = G * (G + 1) / 2 ∧ ∀ d : WittCoordinateLift G,
    (Matrix.of fun i => l (dᵀ * l' (Pi.single i 1) * d)).det ^ 2 = d.det ^ (2 * (G + 1))
def eval_zero_set_volume_zero : Prop := ∀ g M, ∃ (C : ℝ) (N : ℕ), ∀ τ ∈ SiegelGeometry.exi_130 g, ‖SiegelGeometry.number_field_evaluation_estimate M τ‖ ≤ C * (1 + ∑ i, ∑ j, |SiegelGeometry.complex_of_rooted_direction_system τ i j|) ^ N
def dehomogenization_coeff_spec_1 : Prop := derivation_bound_principle fun {n g r} _ D ρ _ μ₀ => mollify_support_and_fderiv D μ₀ = (g + r) * (g + r + 1) / 2 ∧
  ∃ (B : WittCoordinateLift (g + r) → DifferentialGeneratingSystem D μ₀) (t : DifferentialGeneratingSystem D μ₀ → Fin (g + r) → Fin (g + r) → ℂ),
    Differentiable ℂ (fun T : Fin (g + r) → Fin (g + r) → ℂ => B (Matrix.of T)) ∧ (∀ F, (Matrix.of (t F)).IsSymm) ∧
    ∀ T μ, EtaleSolution ρ T μ → IntegralDifferentialBasis D μ₀ μ (B T) ∧ (∀ F, IntegralDifferentialBasis D μ₀ μ F → Matrix.of (t F) = T ∧ AnalyticAt ℂ t F) ∧
      ∀ p (a : transform_compatible n ℂ) T', period_map_absolute_value_bound ρ ℂ p a → EtaleSolution ρ T' (a *ᵥ μ) → ∃ (d : WittCoordinateLift (g + r)) (y : transform_compatible (mollify_support_and_fderiv D μ₀) ℂ), p * stacked_period_matrix T = stacked_period_matrix T' * d ∧
        d.det ≠ 0 ∧ (d = 1 → y = 1) ∧ y.det ^ 2 = d.det ^ (2 * (g + r + 1)) ∧ aᵀ * Matrix.of (B T') * y = Matrix.of (B T)
def bounded_product_principle (Q : ∀ {n g r : ℕ} (_M : ℕ) (𝔲 : is_admissible_matrix.Sub r), ApproximateRootTranslations n → (complex_coordinate_condition n ℚ →ₗ[ℚ] upper_half_plane_relation (g + r) ℚ) → complex_coordinate_condition n ℂ → Subgroup (matrix_transformation_group n) → Prop) : Prop :=
  derivation_bound_principle fun {n g r} 𝔲 D ρ _ μ₀ => ∀ M c 𝒯 Γ, is_admissible_matrix.Num_100 g M c 𝒯 → labelled_configuration_relation ρ (is_admissible_matrix.iterated_ratio_analytic_criterion g r M) Γ → @Q n g r M 𝔲 D ρ μ₀ Γ
def exists_dvd_of_box_dimension : Prop := bounded_product_principle fun {_ g r} M _ D ρ μ₀ Γ => ∀ F ∈ filtered_piece_le_homogeneous_image D μ₀ Γ,
  is_admissible_matrix.Closed_1 (theta_coordinate_value_pow_four_transform g r) (SiegelGeometry.F.exists_valuation_comparison_family (is_admissible_matrix.co M)) {T | ∃ μ, EtaleSolution ρ T μ ∧ F μ = 0}
def card_common_zeros_le_of_not_dvd : Prop := bounded_product_principle fun {_ g r} M 𝔲 D ρ μ₀ _ => ∀ 𝒟 : is_admissible_matrix.dist_le_of_observable_family_close g r M 𝔲, ∀ f ∈ 𝒟.exists_valuation_comparison_family, ∃ F ∈ affine_pullback_mem D μ₀, ∀ T μ, EtaleSolution ρ T μ → F μ = f T
def valuation_restriction_neighborhood_condition : Prop := bounded_product_principle fun {_ g r} M 𝔲 D ρ μ₀ Γ =>
  (∀ T μ μ', EtaleSolution ρ T μ → (Eqv D Γ μ μ' ↔ ∃ T' ∈ SiegelGeometry.mem_of_iterate_smul_relation (is_admissible_matrix.iterated_ratio_analytic_criterion g r M) (is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses (is_admissible_matrix.bounded_doubled_coordinates g 𝔲) T), EtaleSolution ρ T' μ')) ∧
  ∀ S', dyadic_derivation_condition D μ₀ Γ S' ↔ ∃ 𝔥 T, is_admissible_matrix.SmallRangeSequence 𝔥 T ∧ is_admissible_matrix.bounded_doubled_coordinates g 𝔲 ≤ 𝔥 ∧
    S' = {μ | ∃ T' ∈ SiegelGeometry.mem_of_iterate_smul_relation (is_admissible_matrix.iterated_ratio_analytic_criterion g r M) (is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses 𝔥 T), EtaleSolution ρ T' μ}

end ArithmeticMatrix.matrix_analytic_at

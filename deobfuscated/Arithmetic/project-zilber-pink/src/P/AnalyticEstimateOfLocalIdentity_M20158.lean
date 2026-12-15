import P.ArithmeticCompatibility_M13139
import P.HomogeneousVanishingBound_M94583

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.all false
noncomputable section
namespace ArithmeticMatrix.matrix_index_condition
open Matrix Complex finite_scale_index finite_scale_index.L ArithmeticMatrix.S ArithmeticMatrix.exponential_coordinate_list
open SiegelGeometry (power_series_order_ideal upper_half_plane_relation WittCoordinateLift PlaceSpecialization exi_130 complex_of_rooted_direction_system coefficientNorm_1 derivation_to_triples stacked_period_matrix)
open SiegelGeometry.holds_for_admissible_forms (scalar_tower_polynomial_comparison sym)
open is_admissible_matrix (bounded_aeval_of_common_denominator bilinear_operation_bound block_coordinate_linearity_and_recovery exists_action_period_matrix_bound upper_half_plane_action_laws exists_nonzero_twisted_power_sum local_component_lifting elliptic_quotient_parameter is_semisimple_ad_of_commuting theta_coordinate_value_pow_four_transform is_projective_tensor_power IteratedIdealBounds spe_100)
variable {n : ℕ} {D : ApproximateRootTranslations n} {μ₀ : complex_coordinate_condition n ℂ} {χ χ' : complex_coordinate_condition n ℚ} {φ φ' : complex_coordinate_condition n ℂ → ℂ}
variable (weighted_projectors_mul_inverse : zilber_pink_height_bound_13) (h₀ : μ₀ ∈ homogeneous_system_of_integral_extension D)
include weighted_projectors_mul_inverse h₀
variable {g r : ℕ} {B : PeriodDomainRepresentation g} {𝔲 : is_admissible_matrix.Sub r} (e : TaggedMatrixPreservation D μ₀ r B 𝔲) (a : EmbeddingWeightHypotheses) (x : LieHeightHypotheses)
include a x
omit h₀ in
theorem _root_.AlgebraicPolynomials.analytic_estimate_of_local_identity {infinite_place_bounds_1 : ℕ} : AlgebraicPolynomials.infinite_place_condition infinite_place_bounds_1 := fun g M _ r 𝔲 𝒟 _ B κ _ θ 𝒯 b n D μ₀ e Γ h₀ _ W ⟨T, s, hlo_145⟩ => ⟨T, fun F m => by
  classical
  obtain ⟨k, P, hP, -, rfl⟩ := s m
  obtain ⟨χ, G, t⟩ : ∃ χ : Fin 𝒟.n × κ → complex_coordinate_condition n ℚ, (∀ i, PairedRepresentationBounds D μ₀ (χ i) fun μ => PeriodDomainRepresentation.exists_generators_with_coordinate_ratios 𝒟.θ θ (e.σ μ) i) ∧
      ∀ y ∈ D.u, ∀ i j, χ i ⬝ᵥ y = χ j ⬝ᵥ y := by
    refine ⟨_, fun i => (PairedRepresentationBounds.compare_compatible_matrix_images (root_action_weight_condition weighted_projectors_mul_inverse h₀ e a x M) (𝒟.α i.1) _).mul (paired_bounds_of_pullback weighted_projectors_mul_inverse h₀ e a x (b.integral_of_derivation_valuation_bounds i.2)), fun y m i j => ?_⟩
    obtain ⟨S, hS, q⟩ := ((a.l.scalar_field_condition g r).2.2.1 𝔲 _).1 ((e.auxiliary_polynomial_substitution_1.2 _).2 ⟨y, m, rfl⟩)
    have := fun v => chart_derivative_formula e v y
    simp only [rational_vector_map_id, transformed_chart_value_eq_representation, q, lower_block_projection] at this
    simp only [add_zero, sum_dotProduct, smul_dotProduct, this]
    simp only [nsmul_eq_mul, ← mul_div_assoc, mul_neg, ← Finset.sum_div, Finset.sum_neg_distrib]
    exact congrArg (-· / 2) ((𝒟.hom _ _).2 S hS)
  let ι := fun β : Fin 𝒟.n × κ →₀ ℕ => 0 + ∑ i ∈ β.support, β i • χ i
  choose f p q using fun c => (PairedRepresentationBounds.pol_100 (χ := c) (P.support.filter (ι · = c))
    (φ := fun β μ => P.coeff β * ∏ i ∈ β.support, PeriodDomainRepresentation.exists_generators_with_coordinate_ratios 𝒟.θ θ (e.σ μ) i ^ β i) fun β m => by
      rw [← (Finset.mem_filter.1 m).2]; exact (PairedRepresentationBounds.c _).mul (PairedRepresentationBounds.compare_compatible_matrix_images G β β.support)).is_integral_quotient_of_prime_tests weighted_projectors_mul_inverse h₀
  refine ⟨0, P.support.image ι, f, fun c m => ⟨p c, fun c' m' y u => ?_⟩, fun μ F h => ?_⟩
  · obtain ⟨τ, z⟩ : ∃ τ, ∀ i, χ i ⬝ᵥ y = τ := (isEmpty_or_nonempty _).elim (fun _ => ⟨0, isEmptyElim⟩) fun ⟨j⟩ => ⟨_, fun i => t y u i j⟩
    suffices ∀ c ∈ P.support.image ι, c ⬝ᵥ y = k • τ from (this c m).trans (this c' m').symm
    refine Finset.forall_mem_image.2 fun β m => ?_
    simp only [ι, zero_add, sum_dotProduct, smul_dotProduct, z, ← Finset.sum_smul, ← hP.degree_eq_sum_deg_support m]
  · simp only [fun c => q c μ F h]
    rw [Finset.sum_fiberwise_of_maps_to fun β m => Finset.mem_image_of_mem ι m, MvPolynomial.eval_eq], hlo_145⟩
end ArithmeticMatrix.matrix_index_condition
end
